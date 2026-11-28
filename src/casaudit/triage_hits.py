"""Account for the five archived sweeps and compare a new generator dump by complete row.

Run with the CAS Python: python -m casaudit.triage_hits DUMP_DIR --current FILE [--rows].
The historical decisions apply only to these source artifacts. Changed rows need review.
"""

import argparse
import ast
import hashlib
import json
import operator
import re
from collections import Counter
from pathlib import Path

from . import ir
from .gen_branch_cuts import build_witness_envs, generate_branch_cut_corpus
from .oracle import eval_expr_acb
from .runners import _format_witness, _prepare_envs

DIGESTS = {
    "sympy": "e43e4e74a13e5bf72d3805a09a954d8f103fabedf645b6d86aa1a669fbbe4240",
    "maxima": "342cb497bec97b0586243cb34b9feaed7e7e8877e8d5bf77f5bbb0fb09f09fb6",
    "fricas": "3bd3f25d5ded7509fdc0f175158979f1ccc54f864ec637c74a5f9c1de8d5ad0e",
    "giac": "4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945",
    "giac_sage": "38a8abf330d964365953b652d3afee4eff1e6c91a7ef120d5afb502281d64a28",
}

# Successful vv assignments at the actual archived witness, from a verbatim interpreter
# replay. Failed assignments leave the preceding Complex(Float) bound. See TRIAGE.md.
LOG_LAWS = {"log_inv_neg", "log_sq_c", "log_cube_c", "log_prod_zw", "log_prod_xy_neg", "log_quot_zw"}
ACOSH_LOG = {"acosh_log_form_c", "acosh_log_form_neg"}
SINH_ACOSH = {"cosh_acosh_sinh", "sinh_acosh_neg"}


def fresh_fricas_value(case, op):
    if case in SINH_ACOSH or (case in ACOSH_LOG and op in {"normalize", "complexElementary"}):
        return True
    if case in LOG_LAWS:
        return op == "normalize"
    if case in {"sqrt_lorentz_neg", "sqrt_sq_one_minus_z"}:
        return op in {"rootSimp", "normalize"}
    return case == "sqrt_inv_x_neg" and op == "rootSimp"


def input_form(node):
    """Read just the arithmetic and elementary InputForm heads in the archived FriCAS output."""
    if isinstance(node, ast.Name) and node.id in {"x", "y", "z", "w"}:
        return ir.Expr.var(node.id)
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return ir.Expr.lit(node.value)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return -input_form(node.operand)
    if isinstance(node, ast.BinOp):
        a, b = input_form(node.left), input_form(node.right)
        if isinstance(node.op, ast.Pow):
            return ir.pow_int(a, b.args[0]) if b.op == "int" else ir.cpow(a, b)
        operations = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul, ast.Div: operator.truediv}
        return operations[type(node.op)](a, b)
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and not node.keywords:
        head = node.func.id
        args = [input_form(arg) for arg in node.args]
        if head == "complex" and len(args) == 2:
            return args[0] + ir.Expr.i() * args[1]
        if head == "pi" and not args:
            return ir.Expr.pi()
        if head in {"log", "exp", "sin", "cos", "tan", "sinh", "cosh", "tanh",
                    "asin", "acos", "atan", "asinh", "acosh", "atanh"} and len(args) == 1:
            return ir.Expr(head, tuple(args))
    raise ValueError(f"unreviewed FriCAS output: {ast.dump(node)}")


def fricas_decision(row, case):
    env, = [e for e in build_witness_envs(case) if _format_witness(e) == row["witness"]]
    if row["input_code"] != ir.to_fricas_str(case.expr):
        raise ValueError(f"corpus changed: {case.case_id}")
    rhs = input_form(ast.parse(row["output_code"].replace("^", "**"), mode="eval").body)
    lhs_ball, rhs_ball = (eval_expr_acb(e, env, 256) for e in (case.expr, rhs))
    if not all(r.defined and r.val.is_finite() for r in (lhs_ball, rhs_ball)):
        raise ValueError(f"cannot evaluate {case.case_id}")
    cid, op = case.case_id, row["operation"]
    evidence = "fresh" if fresh_fricas_value(cid, op) else "stale"
    if lhs_ball.val.overlaps(rhs_ball.val):
        if evidence == "fresh":
            raise ValueError(f"unexpected numeric agreement in {cid}")
        return "runner", "stale point value only", evidence
    if cid in {"asin_sin_r", "asin_sin_c"}:
        return "bug", "inverse sine fails forward composition", evidence
    if cid in LOG_LAWS or cid == "log_exp_2pi_i":
        return "formal", "logarithmic normalization constant", evidence
    if cid in SINH_ACOSH or cid in ACOSH_LOG:
        return "sheet", "inverse hyperbolic cosine radical", evidence
    if cid.startswith(("acos_cos", "atan_tan", "acosh_cosh")):
        return "sheet", "inverse outside its principal range", evidence
    if cid.startswith("sqrt_"):
        return "formal", "algebraic radical extraction", evidence
    raise ValueError(f"unreviewed separation: {cid} {op}")


def decision(row, cases):
    system, cid, op = key(row)
    if system == "FriCAS":
        return fricas_decision(row, cases[cid])
    if system == "SymPy":
        return "bug", "radsimp sign (F01)", "ground"
    if system == "SageMath":
        if cid == "atanh_log_quot_r":
            return "closure", "inverse hyperbolic tangent boundary", "ground"
        if cid == "sqrt_inv_x_neg":
            return "bug", "Pynac reciprocal radical (F04)", "ground"
        if cid in {"log_prod_xy_neg", "conj_log_neg"}:
            return "qualified", "simplify_real log contraction", "ground"
    if cid == "arg_prod_zw":
        return "bug", "Maxima product argument (F11)", "ground" if system == "SageMath" else "replay"
    if cid == "log_inv_neg":
        return "option/bug", "Maxima reciprocal logarithm (F12)", "ground" if system == "SageMath" else "replay"
    if system == "Maxima":
        if cid == "pow_int_rat_-1_2_3_r":
            return "bug", "rectform of reciprocal fractional power", "replay"
        if cid.startswith("pow_int_rat_") or cid == "sqrt_inv_x_neg":
            return "option", "real-domain radical denesting (F04 family)", "replay"
        if op in {"logcontract", "rootscontract"}:
            return "formal", op, "symbolic"
        if op == "rectform":
            return "bug", "Maxima product argument (F11)", "symbolic"
    raise ValueError(f"no historical disposition for {key(row)}")


def key(row):
    return row["system"], row["case_id"], row["operation"]


def index(rows):
    result = {}
    for row in rows:
        k = key(row)
        if k in result:
            raise ValueError(f"duplicate candidate {k}")
        result[k] = row
    return result


def verify_fricas_stdout(path, archived, cases):
    """Check freshness against the interpreter response immediately before each tagged print."""
    rows = {(r["case_id"], r["operation"]): r for r in archived if r["system"] == "FriCAS"}
    points = {}
    for cid, _ in rows:
        if cid not in points:
            case = cases[cid]
            envs = _prepare_envs(case.expr, build_witness_envs(case))
            points[cid] = [_format_witness(p["env_obj"]) for p in envs]
    blocks = re.split(r"\(\d+\) -> ?", path.read_text())
    checked = {}
    wrapped = 0
    for previous, block in zip(blocks, blocks[1:]):
        match = re.search(r'"FR_ROW\|([^"]+)"', block)
        if not match:
            continue
        cid, op, idx, output, _, _ = "".join(match[1].split()).split("|")
        k = (cid, op)
        if k not in rows or points[cid][int(idx)] != rows[k]["witness"]:
            continue
        row = rows[k]
        # The archive-producing parser consumes only the first physical print line.
        lines = match[1].splitlines()
        real, imag = lines[0].replace(" ", "").split("|")[4:]
        value = f"{real} + ({imag})*i"
        if k in checked or output != row["output_code"] or value != row["cas_sym_out_at_witness"]:
            raise ValueError(f"transcript did not reproduce archived row {k}")
        fresh = "Type: Complex(Float)" in previous
        if fresh != fresh_fricas_value(cid, op):
            raise ValueError(f"point assignment status changed for {k}")
        checked[k] = fresh
        wrapped += len(lines) > 1
    if checked.keys() != rows.keys():
        raise ValueError(f"missing {len(rows.keys() - checked.keys())} archived FriCAS rows in transcript")
    print(f"FriCAS transcript: {sum(checked.values())} fresh, {len(checked) - sum(checked.values())} stale, "
          f"rows with wrapped fields: {wrapped}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory", type=Path)
    ap.add_argument("--current", type=Path)
    ap.add_argument("--fricas-stdout", type=Path, help="verify the point assignments in a full interpreter transcript")
    ap.add_argument("--rows", action="store_true", help="emit one JSON decision per historical candidate")
    args = ap.parse_args()
    cases = {c.case_id: c for c in generate_branch_cut_corpus()}
    archived = []
    totals = Counter()
    for stem, digest in DIGESTS.items():
        path = args.directory / f"hits_{stem}.json"
        data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            ap.error(f"{path.name} differs from the reviewed archive")
        rows = json.loads(data)
        print(f"{path.name}\t{len(rows)}")
        for row in rows:
            group, cause, evidence = decision(row, cases)
            totals[(row["system"], group, cause, evidence)] += 1
            if args.rows:
                print(json.dumps(dict(system=row["system"], case=row["case_id"], operation=row["operation"],
                                      witness=row["witness"], disposition=group, cause=cause, evidence=evidence)))
        archived.extend(rows)
    old = index(archived)
    if args.fricas_stdout:
        verify_fricas_stdout(args.fricas_stdout, archived, cases)
    for fields, n in sorted(totals.items()):
        print("\t".join((*fields, str(n))))
    if args.current:
        new = index(json.loads(args.current.read_bytes()))
        delta = Counter()
        for k in sorted(old.keys() | new.keys()):
            if k not in new:
                status = "removed"
            elif k not in old:
                status = "added"
            else:
                status = "identical" if new[k] == old[k] else "changed"
            delta[status] += 1
            if status != "identical":
                print("\t".join((status, *k)))
        print(json.dumps(dict(sorted(delta.items()))))


if __name__ == "__main__":
    main()
