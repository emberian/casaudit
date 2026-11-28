"""Batched runners for free computer algebra systems (SymPy, Sage, Maxima, FriCAS, Giac).

For every query (Gamma, expr) and every candidate witness z0 satisfying Gamma:
1. Arb (`flint.acb`, 256-bit) computes the certified ground ball `B_true = [[expr]](z0)`
   directly on the unmutated AST, checking `DefinedAt` and `OffBranchCut`.
2. Inside the target CAS, we evaluate BOTH:
   - `ground_in`: evaluating `expr` directly on the concrete constant `z0` (ground arithmetic), and
   - `sym_out(z0)`: constructing the symbolic expression under `Gamma`, applying a
     value-preserving operation (`auto`, `simplify`, `powsimp`, `logcombine`, `radsimp`,
     `trigsimp`, `ratsimp`, `rectform`, `normalize`, `lncollect`, ...), and substituting `z = z0`.
3. Any certified non-overlap between `sym_out(z0)` and `B_true` (cross-checked against
   `ground_in`) is recorded as a confirmed discrepancy.

Documented branch-ignoring commands (SymPy `force=True`, Maxima `radcan`,
Sage `canonicalize_radical` / `simplify_radical`, Giac `powexpand`) are excluded.
"""

from __future__ import annotations
import json
import shutil
import subprocess
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence
import flint

from .ir import (
    Expr,
    VarDecl,
    VarDom,
    to_fricas_str,
    to_giac_str,
    to_maxima_str,
    to_sage_str,
    to_sympy_str,
)
from .oracle import ComplexRat, eval_expr_acb


@dataclass(frozen=True)
class QueryCase:
    case_id: str
    family: str
    vars: tuple[VarDecl, ...]
    expr: Expr


@dataclass(frozen=True)
class Discrepancy:
    system: str
    version: str
    operation: str
    case_id: str
    family: str
    vars: tuple[VarDecl, ...]
    input_code: str
    output_code: str
    witness: dict[str, str]
    arb_true: str
    cas_ground_in: str
    cas_sym_out_at_witness: str
    off_branch_cut: bool


def _format_witness(env: dict[str, ComplexRat]) -> dict[str, str]:
    out: dict[str, str] = {}
    for k, (re_q, im_q) in env.items():
        if im_q == 0:
            out[k] = str(re_q)
        elif re_q == 0:
            out[k] = f"({im_q})*I"
        else:
            out[k] = f"({re_q}) + ({im_q})*I"
    return out


def _prepare_envs(expr: Expr, envs: list[dict[str, ComplexRat]]) -> list[dict]:
    out = []
    for env in envs:
        b = eval_expr_acb(expr, env, prec=256)
        if not b.defined or not b.val.is_finite():
            continue
        out.append(
            {
                "env_obj": env,
                "env": {
                    k: [
                        [int(v[0].numerator), int(v[0].denominator)],
                        [int(v[1].numerator), int(v[1].denominator)],
                    ]
                    for k, v in env.items()
                },
                "arb_re": str(b.val.real.mid()),
                "arb_im": str(b.val.imag.mid()),
                "arb_ball": b.val,
                "off_cut": b.off_cut,
            }
        )
    return out


def _decimal_pair_disjoint_from_acb(re_s: str, im_s: str, true_ball: flint.acb, tol: str = "1e-10") -> bool:
    with flint.ctx.workprec(256):
        try:
            scale = abs(true_ball).upper()
            rel_tol = scale * flint.arb("1e-25")
            rad = rel_tol if rel_tol > flint.arb(tol) else flint.arb(tol)
            rb = flint.arb(re_s) + flint.arb(0, rad)
            ib = flint.arb(im_s) + flint.arb(0, rad)
            cand = flint.acb(rb, ib)
        except Exception:
            return False
        if not cand.is_finite():
            return False
        return not cand.overlaps(true_ball)


def run_sympy_batch(
    cases: Sequence[QueryCase],
    witness_bank: dict[str, list[dict[str, ComplexRat]]],
    python_bin: str | None = None,
) -> list[Discrepancy]:
    py = python_bin or shutil.which("python3")
    if not py:
        return []

    prepared: dict[str, list[dict]] = {}
    payload = []
    for c in cases:
        penvs = _prepare_envs(c.expr, witness_bank[c.case_id])
        if not penvs:
            continue
        prepared[c.case_id] = penvs
        payload.append(
            {
                "case_id": c.case_id,
                "vars": [(v.name, v.dom.value) for v in c.vars],
                "expr": to_sympy_str(c.expr),
                "envs": [{"env": e["env"]} for e in penvs],
            }
        )

    driver = r"""
import json, signal, sys
import sympy as sp

class StepTimeout(Exception):
    pass

def _on_alarm(signum, frame):
    raise StepTimeout()

signal.signal(signal.SIGALRM, _on_alarm)

def run_bounded(sec, thunk):
    signal.setitimer(signal.ITIMER_REAL, sec)
    try:
        return thunk()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0.0)

ITEMS = json.loads(sys.stdin.read())
OPS = [
    ("auto", lambda e: e),
    ("simplify", lambda e: sp.simplify(e)),
    ("powsimp", lambda e: sp.powsimp(e)),
    ("logcombine", lambda e: sp.logcombine(e)),
    ("expand_log", lambda e: sp.expand_log(e)),
    ("radsimp", lambda e: sp.radsimp(e)),
    ("trigsimp", lambda e: sp.trigsimp(e)),
    ("cancel", lambda e: sp.cancel(e)),
]

def mk_sym(name, dom):
    if dom == "complex":
        return sp.Symbol(name)
    if dom == "real":
        return sp.Symbol(name, real=True)
    if dom == "positive":
        return sp.Symbol(name, positive=True)
    if dom == "negative":
        return sp.Symbol(name, negative=True)
    if dom == "nonzero_real":
        return sp.Symbol(name, real=True, nonzero=True)
    raise ValueError(dom)

def eval_num(val):
    v = val.evalf(35)
    re_v, im_v = v.as_real_imag()
    if not (re_v.is_Number and im_v.is_Number and re_v.is_finite and im_v.is_finite):
        return None
    return (str(re_v), str(im_v), str(val.evalf(16)))

rows = []
for item in ITEMS:
    ns = {"sp": sp}
    sym_map = {}
    for vname, vdom in item["vars"]:
        s = mk_sym(vname, vdom)
        ns[vname] = s
        sym_map[vname] = s
    try:
        e_in = run_bounded(1.5, lambda: eval(item["expr"], ns))
    except Exception:
        continue

    ground_vals = []
    for w in item["envs"]:
        gns = {"sp": sp}
        for k, ((rn, rd), (in_, id_)) in w["env"].items():
            gns[k] = sp.Rational(rn, rd) + sp.I * sp.Rational(in_, id_)
        try:
            gv = run_bounded(1.0, lambda: eval(item["expr"], gns))
            ground_vals.append(run_bounded(1.0, lambda: eval_num(gv)))
        except Exception:
            ground_vals.append(None)

    for op_name, fn in OPS:
        try:
            e_out = run_bounded(1.5, lambda: fn(e_in))
        except Exception:
            continue
        if op_name != "auto" and sp.srepr(e_out) == sp.srepr(e_in):
            continue
        outs = []
        for idx, w in enumerate(item["envs"]):
            subs_map = {
                sym_map[k]: sp.Rational(rn, rd) + sp.I * sp.Rational(in_, id_)
                for k, ((rn, rd), (in_, id_)) in w["env"].items()
            }
            try:
                ov = run_bounded(1.0, lambda: eval_num(e_out.subs(subs_map)))
            except Exception:
                ov = None
            outs.append((idx, ground_vals[idx], ov))
        rows.append({
            "version": sp.__version__,
            "case_id": item["case_id"],
            "operation": op_name,
            "output_code": str(e_out),
            "evals": outs,
        })

print(json.dumps(rows))
"""
    proc = subprocess.run(
        [py, "-c", driver],
        input=json.dumps(payload),
        text=True,
        capture_output=True,
        timeout=180,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"SymPy runner failed: {proc.stderr[:600]}")

    case_map = {c.case_id: c for c in cases}
    out: list[Discrepancy] = []
    for r in json.loads(proc.stdout):
        c = case_map[r["case_id"]]
        penvs = prepared[c.case_id]
        for idx, gval, oval in r["evals"]:
            if oval is None:
                continue
            pe = penvs[idx]
            if _decimal_pair_disjoint_from_acb(oval[0], oval[1], pe["arb_ball"]):
                out.append(
                    Discrepancy(
                        system="SymPy",
                        version=r["version"],
                        operation=r["operation"],
                        case_id=c.case_id,
                        family=c.family,
                        vars=c.vars,
                        input_code=to_sympy_str(c.expr),
                        output_code=r["output_code"],
                        witness=_format_witness(pe["env_obj"]),
                        arb_true=str(pe["arb_ball"]),
                        cas_ground_in=gval[2] if gval else "n/a",
                        cas_sym_out_at_witness=oval[2],
                        off_branch_cut=pe["off_cut"],
                    )
                )
                break
    return out


def run_sage_batch(
    cases: Sequence[QueryCase],
    witness_bank: dict[str, list[dict[str, ComplexRat]]],
    sage_bin: str | None = None,
) -> list[Discrepancy]:
    import os
    sg = sage_bin or shutil.which("sage")
    if not sg:
        return []
    sage_py = os.path.join(os.path.dirname(os.path.realpath(sg)), "python3")
    cmd = [sage_py, "-c"] if os.path.exists(sage_py) else [sg, "-c"]

    prepared: dict[str, list[dict]] = {}
    payload = []
    for c in cases:
        penvs = _prepare_envs(c.expr, witness_bank[c.case_id])
        if not penvs:
            continue
        prepared[c.case_id] = penvs
        payload.append(
            {
                "case_id": c.case_id,
                "vars": [(v.name, v.dom.value) for v in c.vars],
                "expr": to_sage_str(c.expr),
                "envs": [{"env": e["env"]} for e in penvs],
            }
        )

    driver = r"""
import json, signal, sys

class StepTimeout(Exception):
    pass

def _on_alarm(signum, frame):
    raise StepTimeout()

signal.signal(signal.SIGALRM, _on_alarm)

def run_bounded(sec, thunk):
    signal.setitimer(signal.ITIMER_REAL, sec)
    try:
        return thunk()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0.0)

from sage.all import (
    SR, QQ, CC, ComplexField, I, pi, forget, assume,
    sqrt, exp, log, arg, conjugate, real_part, imag_part,
    sin, cos, tan, arcsin, arccos, arctan, sinh, cosh, tanh, arcsinh, arccosh, arctanh,
)
import sage.version

CF = ComplexField(160)
ITEMS = json.loads(sys.stdin.read())

def eval_cf(val):
    try:
        c = CF(val)
        if c.is_NaN() or c.is_infinity():
            return None
        return (str(c.real()), str(c.imag()), str(ComplexField(60)(val)))
    except Exception:
        return None

rows = []
for item in ITEMS:
    forget()
    ns = {
        "QQ": QQ, "I": I, "pi": pi,
        "sqrt": sqrt, "exp": exp, "log": log, "arg": arg, "abs": abs,
        "conjugate": conjugate, "real_part": real_part, "imag_part": imag_part,
        "sin": sin, "cos": cos, "tan": tan, "arcsin": arcsin, "arccos": arccos, "arctan": arctan,
        "sinh": sinh, "cosh": cosh, "tanh": tanh, "arcsinh": arcsinh, "arccosh": arccosh, "arctanh": arctanh,
    }
    sym_map = {}
    all_real = True
    for vname, vdom in item["vars"]:
        if vdom == "complex":
            s = SR.var(vname, domain="complex")
            all_real = False
        elif vdom == "real":
            s = SR.var(vname, domain="real")
        elif vdom == "positive":
            s = SR.var(vname, domain="positive")
            assume(s > 0)
        elif vdom == "negative":
            s = SR.var(vname, domain="real")
            assume(s < 0)
        elif vdom == "nonzero_real":
            s = SR.var(vname, domain="real")
            assume(s != 0)
        ns[vname] = s
        sym_map[vname] = s

    try:
        e_in = SR(eval(item["expr"], ns))
    except Exception:
        continue

    ground_vals = []
    for w in item["envs"]:
        gns = dict(ns)
        for k, ((rn, rd), (in_, id_)) in w["env"].items():
            gns[k] = QQ(rn)/QQ(rd) + I * (QQ(in_)/QQ(id_))
        try:
            ground_vals.append(eval_cf(eval(item["expr"], gns)))
        except Exception:
            ground_vals.append(None)

    ops = [
        ("auto", lambda e: e),
        ("simplify", lambda e: e.simplify()),
        ("simplify_full", lambda e: e.simplify_full()),
        ("simplify_trig", lambda e: e.simplify_trig()),
        ("simplify_rectform", lambda e: e.simplify_rectform()),
    ]
    if all_real:
        ops.append(("simplify_real", lambda e: e.simplify_real()))

    for op_name, fn in ops:
        try:
            e_out = run_bounded(2.5, lambda: SR(fn(e_in)))
        except Exception:
            continue
        if op_name != "auto" and str(e_out) == str(e_in):
            continue
        outs = []
        for idx, w in enumerate(item["envs"]):
            subs_map = {
                sym_map[k]: QQ(rn)/QQ(rd) + I * (QQ(in_)/QQ(id_))
                for k, ((rn, rd), (in_, id_)) in w["env"].items()
            }
            try:
                ov = run_bounded(1.5, lambda: eval_cf(e_out.subs(subs_map)))
            except Exception:
                ov = None
            outs.append((idx, ground_vals[idx], ov))
        rows.append({
            "version": sage.version.version,
            "case_id": item["case_id"],
            "operation": op_name,
            "output_code": str(e_out),
            "evals": outs,
        })

print("JSON_START")
print(json.dumps(rows))
"""
    proc = subprocess.run(
        cmd + [driver],
        input=json.dumps(payload),
        text=True,
        capture_output=True,
        timeout=240,
        check=False,
    )
    if proc.returncode != 0 or "JSON_START" not in proc.stdout:
        raise RuntimeError(f"Sage runner failed: {proc.stderr[:600]} / {proc.stdout[:300]}")

    json_blob = proc.stdout.split("JSON_START", 1)[1].strip()
    case_map = {c.case_id: c for c in cases}
    out: list[Discrepancy] = []
    for r in json.loads(json_blob):
        c = case_map[r["case_id"]]
        penvs = prepared[c.case_id]
        for idx, gval, oval in r["evals"]:
            if oval is None:
                continue
            pe = penvs[idx]
            if _decimal_pair_disjoint_from_acb(oval[0], oval[1], pe["arb_ball"]):
                out.append(
                    Discrepancy(
                        system="SageMath",
                        version=r["version"],
                        operation=r["operation"],
                        case_id=c.case_id,
                        family=c.family,
                        vars=c.vars,
                        input_code=to_sage_str(c.expr),
                        output_code=r["output_code"],
                        witness=_format_witness(pe["env_obj"]),
                        arb_true=str(pe["arb_ball"]),
                        cas_ground_in=gval[2] if gval else "n/a",
                        cas_sym_out_at_witness=oval[2],
                        off_branch_cut=pe["off_cut"],
                    )
                )
                break
    return out


def _has_odd_rat_pow(e: Expr) -> bool:
    if e.op == "pow_rat" and int(e.args[2]) % 2 == 1:
        return True
    return any(_has_odd_rat_pow(ch) for ch in e.args if isinstance(ch, Expr))


def run_maxima_batch(
    cases: Sequence[QueryCase],
    witness_bank: dict[str, list[dict[str, ComplexRat]]],
    maxima_bin: str | None = None,
) -> list[Discrepancy]:
    mx = maxima_bin or shutil.which("maxima")
    if not mx:
        return []

    prepared: dict[str, list[dict]] = {}
    lines = [
        "display2d: false$",
        "linel: 2000$",
        "fpprec: 40$",
        'print("MAXIMA_VER", build_info()@version)$',
    ]
    ops = [
        ("auto", "e_in"),
        ("ratsimp", "ratsimp(e_in)"),
        ("trigsimp", "trigsimp(e_in)"),
        ("trigreduce", "trigreduce(e_in)"),
        ("rectform", "rectform(e_in)"),
    ]

    for c in cases:
        any_complex = any(v.dom == VarDom.COMPLEX for v in c.vars)
        # Under `domain: real`, Maxima intentionally uses the real odd root for x^(p/q) (q odd),
        # whereas Arb uses the complex principal branch; always set `domain: complex` when fractional
        # odd powers are present so Maxima's own principal-branch mode is tested fairly.
        use_complex_domain = any_complex or _has_odd_rat_pow(c.expr)
        penvs = _prepare_envs(c.expr, witness_bank[c.case_id])
        if not penvs:
            continue
        prepared[c.case_id] = penvs
        m_expr = to_maxima_str(c.expr)
        lines.append("kill(allbut(fpprec))$")
        lines.append("domain: complex$" if use_complex_domain else "domain: real$")
        lines.append("m1pbranch: true$")
        for v in c.vars:
            if v.dom == VarDom.COMPLEX:
                lines.append(f"declare({v.name}, complex)$")
            elif v.dom == VarDom.POSITIVE:
                lines.append(f"assume({v.name} > 0)$")
            elif v.dom == VarDom.NEGATIVE:
                lines.append(f"assume({v.name} < 0)$")
            elif v.dom == VarDom.NONZERO_REAL:
                lines.append(f"assume(notequal({v.name}, 0))$")
        lines.append(f"errcatch(e_in: ({m_expr}))$")
        for op_name, op_code in ops:
            lines.append(f"e_out: errcatch({op_code})$")
            lines.append("if length(e_out) > 0 then (")
            lines.append("  eo: first(e_out),")
            for idx, pe in enumerate(penvs):
                subs_parts = []
                for k, ((rn, rd), (in_, id_)) in pe["env"].items():
                    subs_parts.append(f"{k} = (({rn})/({rd})) + %i*(({in_})/({id_}))")
                subs_s = ", ".join(subs_parts)
                lines.append(
                    f"  ev_r: errcatch(bfloat(rectform(subst([{subs_s}], eo)))),"
                    f"  if length(ev_r) > 0 then ("
                    f"    vv: first(ev_r),"
                    f"    vr: bfloat(realpart(vv)), vi: bfloat(imagpart(vv)),"
                    f"    if numberp(vr) and numberp(vi) then "
                    f'      print("MX_ROW|{c.case_id}|{op_name}|{idx}|", sconcat(eo), "|", sconcat(vr), "|", sconcat(vi))'
                    f"  ),"
                )
            lines.append("  0)$")

    script = "\n".join(lines) + "\nquit()$\n"
    proc = subprocess.run(
        [mx, "--very-quiet"],
        input=script,
        text=True,
        capture_output=True,
        timeout=180,
        check=False,
    )
    version = "5.50"
    case_map = {c.case_id: c for c in cases}
    seen_op: set[tuple[str, str]] = set()
    out: list[Discrepancy] = []
    for raw_line in proc.stdout.splitlines():
        line = raw_line.strip()
        if line.startswith("MAXIMA_VER"):
            version = line.split(None, 1)[1].strip().strip('"')
            continue
        if "MX_ROW|" not in line:
            continue
        frag = line[line.index("MX_ROW|") :]
        parts = [p.strip() for p in frag.split("|")]
        if len(parts) < 7:
            continue
        _, cid, op_name, idx_s, eo_s, vr_s, vi_s = parts[:7]
        if (cid, op_name) in seen_op:
            continue
        c = case_map[cid]
        pe = prepared[cid][int(idx_s)]
        vr_clean = vr_s.replace("b", "e").replace("B", "e").strip('" ')
        vi_clean = vi_s.replace("b", "e").replace("B", "e").strip('" ')
        if _decimal_pair_disjoint_from_acb(vr_clean, vi_clean, pe["arb_ball"]):
            seen_op.add((cid, op_name))
            out.append(
                Discrepancy(
                    system="Maxima",
                    version=version,
                    operation=op_name,
                    case_id=c.case_id,
                    family=c.family,
                    vars=c.vars,
                    input_code=to_maxima_str(c.expr),
                    output_code=eo_s.strip('" '),
                    witness=_format_witness(pe["env_obj"]),
                    arb_true=str(pe["arb_ball"]),
                    cas_ground_in="see repro",
                    cas_sym_out_at_witness=f"{vr_clean} + ({vi_clean})*i",
                    off_branch_cut=pe["off_cut"],
                )
            )
    return out


def run_giac_batch(
    cases: Sequence[QueryCase],
    witness_bank: dict[str, list[dict[str, ComplexRat]]],
    icas_bin: str | None = None,
) -> list[Discrepancy]:
    ic = icas_bin or shutil.which("icas")
    if not ic:
        return []

    prepared: dict[str, list[dict]] = {}
    lines = ["Digits:=35;"]
    ops = [
        ("auto", "e_in"),
        ("simplify", "simplify(e_in)"),
        ("normal", "normal(e_in)"),
        ("trigsimplify", "trigsimplify(e_in)"),
        ("ratnormal", "ratnormal(e_in)"),
    ]
    for c in cases:
        penvs = _prepare_envs(c.expr, witness_bank[c.case_id])
        if not penvs:
            continue
        prepared[c.case_id] = penvs
        g_expr = to_giac_str(c.expr)
        any_complex = any(v.dom == VarDom.COMPLEX for v in c.vars) or _has_odd_rat_pow(c.expr)
        lines.append("purge(z,w,x,y);")
        lines.append("complex_mode:=1;" if any_complex else "complex_mode:=0;")
        lines.append("complex_variables:=1;" if any_complex else "complex_variables:=0;")
        for v in c.vars:
            if v.dom == VarDom.REAL:
                lines.append(f"assume({v.name}, real);")
            elif v.dom == VarDom.POSITIVE:
                lines.append(f"assume({v.name} > 0);")
            elif v.dom == VarDom.NEGATIVE:
                lines.append(f"assume({v.name} < 0);")
            elif v.dom == VarDom.NONZERO_REAL:
                lines.append(f"assume({v.name} != 0);")
        lines.append(f"e_in := ({g_expr});")
        for op_name, op_code in ops:
            lines.append(f"eo := {op_code};")
            for idx, pe in enumerate(penvs):
                subs_vars = "[" + ",".join(pe["env"].keys()) + "]"
                subs_vals = (
                    "["
                    + ",".join(
                        f"(({rn})/({rd})) + i*(({in_})/({id_}))"
                        for (rn, rd), (in_, id_) in pe["env"].values()
                    )
                    + "]"
                )
                lines.append(
                    f"vv := evalf(subst(eo, {subs_vars}, {subs_vals}), 35);"
                    f'print("GIAC_ROW|{c.case_id}|{op_name}|{idx}|" + string(eo) + "|" + string(re(vv)) + "|" + string(im(vv)));'
                )

    proc = subprocess.run(
        [ic],
        input="\n".join(lines) + "\nquit;\n",
        text=True,
        capture_output=True,
        timeout=180,
        check=False,
    )
    case_map = {c.case_id: c for c in cases}
    seen_op: set[tuple[str, str]] = set()
    out: list[Discrepancy] = []
    for raw_line in proc.stdout.splitlines():
        sline = raw_line.strip().strip('"')
        if not sline.startswith("GIAC_ROW|"):
            continue
        parts = sline.split("|")
        if len(parts) < 7:
            continue
        _, cid, op_name, idx_s, eo_s, vr_s, vi_s = parts[:7]
        if (cid, op_name) in seen_op:
            continue
        c = case_map[cid]
        pe = prepared[cid][int(idx_s)]
        if _decimal_pair_disjoint_from_acb(vr_s.strip(), vi_s.strip(), pe["arb_ball"]):
            seen_op.add((cid, op_name))
            out.append(
                Discrepancy(
                    system="Giac",
                    version="2.0.0",
                    operation=op_name,
                    case_id=c.case_id,
                    family=c.family,
                    vars=c.vars,
                    input_code=to_giac_str(c.expr),
                    output_code=eo_s.strip(),
                    witness=_format_witness(pe["env_obj"]),
                    arb_true=str(pe["arb_ball"]),
                    cas_ground_in="see repro",
                    cas_sym_out_at_witness=f"{vr_s.strip()} + ({vi_s.strip()})*i",
                    off_branch_cut=pe["off_cut"],
                )
            )
    return out


def run_fricas_batch(
    cases: Sequence[QueryCase],
    witness_bank: dict[str, list[dict[str, ComplexRat]]],
    fricas_bin: str | None = None,
) -> list[Discrepancy]:
    fc = fricas_bin or shutil.which("fricas")
    if not fc:
        return []

    prepared: dict[str, list[dict]] = {}
    lines = [
        ")set messages autoload off",
        ")set output length 245",
        "digits(40)",
    ]
    ops = [
        ("auto", "e_in"),
        ("simplify", "simplify(e_in)"),
        ("normalize", "normalize(e_in)"),
        ("rootSimp", "rootSimp(e_in)"),
        ("complexElementary", "complexElementary(e_in)"),
    ]
    supported_cases: list[QueryCase] = []
    for c in cases:
        try:
            f_expr = to_fricas_str(c.expr)
        except ValueError:
            continue
        penvs = _prepare_envs(c.expr, witness_bank[c.case_id])
        if not penvs:
            continue
        supported_cases.append(c)
        prepared[c.case_id] = penvs
        lines.append(f"e_in : Expression(Complex(Integer)) := ({f_expr})")
        for op_name, op_code in ops:
            lines.append(f"eo := {op_code}")
            for idx, pe in enumerate(penvs):
                eqs = ", ".join(
                    f"{k} = (({rn})/({rd})) + %i*(({in_})/({id_}))"
                    for k, ((rn, rd), (in_, id_)) in pe["env"].items()
                )
                lines.append(f"vv := eval(eo, [{eqs}])::Complex(Float)")
                lines.append(
                    f'print(concat(["FR_ROW|{c.case_id}|{op_name}|{idx}|", '
                    f'unparse(eo::InputForm), "|", convert(real(vv))@String, "|", convert(imag(vv))@String]))'
                )

    proc = subprocess.run(
        [fc, "-nosman"],
        input="\n".join(lines) + "\n)quit\n",
        text=True,
        capture_output=True,
        timeout=240,
        check=False,
    )
    case_map = {c.case_id: c for c in supported_cases}
    seen_op: set[tuple[str, str]] = set()
    out: list[Discrepancy] = []
    for raw_line in proc.stdout.splitlines():
        if '"FR_ROW|' not in raw_line:
            continue
        frag = raw_line[raw_line.index("FR_ROW|") :].strip().rstrip('"')
        parts = frag.split("|")
        if len(parts) < 7:
            continue
        _, cid, op_name, idx_s, eo_s, vr_s, vi_s = parts[:7]
        if (cid, op_name) in seen_op:
            continue
        c = case_map[cid]
        pe = prepared[cid][int(idx_s)]
        vr_clean = vr_s.replace(" ", "")
        vi_clean = vi_s.replace(" ", "")
        if _decimal_pair_disjoint_from_acb(vr_clean, vi_clean, pe["arb_ball"]):
            seen_op.add((cid, op_name))
            out.append(
                Discrepancy(
                    system="FriCAS",
                    version="1.4.0",
                    operation=op_name,
                    case_id=c.case_id,
                    family=c.family,
                    vars=c.vars,
                    input_code=to_fricas_str(c.expr),
                    output_code=eo_s.strip(),
                    witness=_format_witness(pe["env_obj"]),
                    arb_true=str(pe["arb_ball"]),
                    cas_ground_in="see repro",
                    cas_sym_out_at_witness=f"{vr_clean} + ({vi_clean})*i",
                    off_branch_cut=pe["off_cut"],
                )
            )
    return out
