"""Collect candidate discrepancies from batched CAS commands at rational witnesses.

Decoded outputs are checked independently with Arb. Cut witnesses and undecoded
outputs also need disagreement between direct and post-rewrite target evaluations.
"""

from __future__ import annotations
import json
import re
import shutil
import subprocess
from dataclasses import dataclass
from functools import lru_cache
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
from .oracle import ComplexRat, eval_disjoint_acb, eval_expr_acb
from .parser import parse_elementary, sympy_to_ir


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
    comparison: str = "legacy-decimal"
    precision: int | None = None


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


def _ground_expr(expr, env):
    """Replace leaves before a target simplifier can see an open expression."""
    if expr.op == "var":
        real, imag = env[expr.args[0]]
        point = Expr.lit(real)
        return point + Expr.i() * Expr.lit(imag) if imag else point
    return Expr(expr.op, tuple(_ground_expr(a, env) if isinstance(a, Expr) else a for a in expr.args))


@lru_cache(maxsize=2048)
def _decode_output(code, names):
    import sympy as sp

    try:
        return sympy_to_ir(parse_elementary(code, {n: sp.Symbol(n) for n in names}))
    except (SyntaxError, ValueError, TypeError):
        return None


def _native_ball(pair):
    """Noise allowance on a printed observation, not a certified error bound."""
    if pair is None:
        return None
    try:
        z = flint.acb(flint.arb(pair[0]), flint.arb(pair[1]))
        if not z.is_finite():
            return None
        pad = flint.arb(0, max(flint.arb(1), abs(z).upper()) * flint.arb("1e-10"))
        return z + flint.acb(pad, pad)
    except (ValueError, TypeError):
        return None


class _Candidates:
    def __init__(self, system, version, cases, prepared, emit):
        self.system, self.version = system, version
        self.cases = {c.case_id: c for c in cases}
        self.prepared, self.emit = prepared, emit
        self.rows = []
        self.seen = set()

    def observe(self, cid, op, idx, code, ground, observed):
        key = (cid, op)
        if key in self.seen or observed is None:
            return
        c = self.cases[cid]
        point = self.prepared[cid][idx]
        rhs = _decode_output(code, tuple(v.name for v in c.vars))
        with flint.ctx.workprec(256):
            output_ball = _native_ball(observed)
            if output_ball is None:
                return
            native_input = _native_ball(ground)
            disagree = native_input is not None and not native_input.overlaps(output_ball)
            input_ball = point["arb_ball"]
            off_cut, precision = False, None
            if rhs is None:
                if not disagree or input_ball.overlaps(output_ball):
                    return
                comparison = "native-decimal"
            else:
                witness = eval_disjoint_acb(c.expr, rhs, point["env_obj"])
                if witness is None:
                    return
                off_cut = witness.ball_in.off_cut and witness.ball_out.off_cut
                if not off_cut and not disagree:
                    return
                comparison, precision = "parsed-arb", witness.prec
                input_ball = witness.ball_in.val
            self.rows.append(Discrepancy(
                system=self.system, version=self.version, operation=op, case_id=cid,
                family=c.family, vars=c.vars, input_code=self.emit(c.expr), output_code=code,
                witness=_format_witness(point["env_obj"]), arb_true=str(input_ball),
                cas_ground_in=f"{ground[0]} + ({ground[1]})*i" if native_input is not None else "unavailable",
                cas_sym_out_at_witness=f"{observed[0]} + ({observed[1]})*i",
                off_branch_cut=off_cut, comparison=comparison, precision=precision,
            ))
            self.seen.add(key)


def _python_rows(system, cases, prepared, emit, rows):
    collector = _Candidates(system, "unknown", cases, prepared, emit)
    for r in rows:
        collector.version = r["version"]
        for idx, ground, observed in r["evals"]:
            collector.observe(r["case_id"], r["operation"], idx, r["output_code"], ground, observed)
    return collector.rows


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
        timeout=max(180, 20 * len(cases)),
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"SymPy runner failed: {proc.stderr[:600]}")

    return _python_rows("SymPy", cases, prepared, to_sympy_str, json.loads(proc.stdout))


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
import json, sys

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
            e_out = SR(fn(e_in))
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
                ov = eval_cf(e_out.subs(subs_map))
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
        timeout=max(240, 20 * len(cases)),
        check=False,
    )
    if proc.returncode != 0 or "JSON_START" not in proc.stdout:
        raise RuntimeError(f"Sage runner failed: {proc.stderr[:600]} / {proc.stdout[:300]}")

    json_blob = proc.stdout.split("JSON_START", 1)[1].strip()
    return _python_rows("SageMath", cases, prepared, to_sage_str, json.loads(json_blob))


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
        for idx, pe in enumerate(penvs):
            ground = to_maxima_str(_ground_expr(c.expr, pe["env_obj"]))
            lines.append(f"gr[{idx}]: errcatch(bfloat(rectform({ground})))$")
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
                    f"  if length(ev_r) > 0 and length(gr[{idx}]) > 0 then ("
                    f"    vv: first(ev_r), gv: first(gr[{idx}]),"
                    f"    vr: bfloat(realpart(vv)), vi: bfloat(imagpart(vv)),"
                    f"    if numberp(vr) and numberp(vi) then "
                    f'      print("MX_ROW|{c.case_id}|{op_name}|{idx}|", sconcat(eo), "|", sconcat(vr), "|", sconcat(vi), "|", sconcat(bfloat(realpart(gv))), "|", sconcat(bfloat(imagpart(gv))))'
                    f"  ),"
                )
            lines.append("  0)$")

    script = "\n".join(lines) + "\nquit()$\n"
    proc = subprocess.run(
        [mx, "--very-quiet"],
        input=script,
        text=True,
        capture_output=True,
        timeout=max(180, 20 * len(cases)),
        check=False,
    )
    if proc.returncode:
        raise RuntimeError(f"Maxima runner failed: {proc.stderr[:600]}")
    collector = _Candidates("Maxima", "unknown", cases, prepared, to_maxima_str)
    for raw in proc.stdout.splitlines():
        line = raw.strip()
        if line.startswith("MAXIMA_VER "):
            collector.version = line.split(None, 1)[1].strip('" ')
        if line.startswith("MX_ROW|"):
            _, cid, op, idx, code, *nums = [p.strip('" ') for p in line.split("|")]
            if len(nums) == 4:
                vr, vi, gr, gi = (n.lower().replace("b", "e") for n in nums)
                collector.observe(cid, op, int(idx), code, (gr, gi), (vr, vi))
    return collector.rows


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
    for case_idx, c in enumerate(cases):
        penvs = _prepare_envs(c.expr, witness_bank[c.case_id])
        if not penvs:
            continue
        prepared[c.case_id] = penvs
        any_complex = any(v.dom == VarDom.COMPLEX for v in c.vars) or _has_odd_rat_pow(c.expr)
        lines.extend(f"purge({v.name});" for v in c.vars)
        lines.append(f"complex_mode:={int(any_complex)};")
        lines.append(f"complex_variables:={int(any_complex)};")
        for v in c.vars:
            assumption = {
                VarDom.COMPLEX: f"{v.name},complex", VarDom.REAL: f"{v.name},real",
                VarDom.POSITIVE: f"{v.name}>0", VarDom.NEGATIVE: f"{v.name}<0",
                VarDom.NONZERO_REAL: f"{v.name}!=0",
            }[v.dom]
            lines.append(f"assume({assumption});")
        src = f"casinput{case_idx}"
        lines.append(f"{src}:={to_giac_str(c.expr)};")
        points = []
        for idx, pe in enumerate(penvs):
            ground = to_giac_str(_ground_expr(c.expr, pe["env_obj"]))
            lines.append(f"ground{case_idx}p{idx}:=evalf({ground},35);")
            points.append(",".join(
                f"(({rn})/({rd})+i*({im})/({den}))"
                for (rn, rd), (im, den) in pe["env"].values()
            ))
        variables = ",".join(v.name for v in c.vars)
        for op_idx, (op, op_code) in enumerate(ops):
            eo = f"casout{case_idx}o{op_idx}"
            lines.append(f"{eo}:={op_code.replace('e_in', src)};")
            for idx, point in enumerate(points):
                observed = f"{eo}p{idx}"
                ground = f"ground{case_idx}p{idx}"
                lines.append(f"{observed}:=evalf(subst({eo},[{variables}],[{point}]),35);")
                tag = ",".join(json.dumps(v) for v in ("GIAC_ROW", c.case_id, op, str(idx)))
                lines.append(f"[{tag},string({eo}),string(re({observed})),string(im({observed})),"
                             f"string(re({ground})),string(im({ground}))];")

    proc = subprocess.run(
        [ic],
        input="\n".join(lines) + "\nquit;\n",
        text=True,
        capture_output=True,
        timeout=max(180, 20 * len(cases)),
        check=False,
    )
    if proc.returncode:
        raise RuntimeError(f"Giac runner failed: {proc.stderr[:600]}")
    version = re.search(r"readline interface, version ([^\s]+)", proc.stdout)
    collector = _Candidates("Giac", version[1] if version else "unknown", cases, prepared, to_giac_str)
    for line in proc.stdout.splitlines():
        if line.startswith('["GIAC_ROW",'):
            _, cid, op, idx, code, vr, vi, gr, gi = json.loads(line)
            collector.observe(cid, op, int(idx), code, (gr, gi), (vr, vi))
    return collector.rows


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
        "E ==> Expression(Complex(Integer))",
        'cfNum(v:Complex(Float)):String == concat([convert(real(v))@String,"|",convert(imag(v))@String])',
        'pointRow(tag:String,code:String,v:Complex(Float),g:Complex(Float)):Void == '
        'print(concat([tag,code,"|",cfNum(v),"|",cfNum(g)]))',
    ]
    ops = [
        ("auto", "e_in"),
        ("simplify", "simplify(e_in)"),
        ("normalize", "normalize(e_in)"),
        ("rootSimp", "rootSimp(e_in)"),
        ("complexElementary", "complexElementary(e_in)"),
    ]
    for case_idx, c in enumerate(cases):
        if any(v.dom != VarDom.COMPLEX for v in c.vars):
            continue
        try:
            f_expr = to_fricas_str(c.expr)
        except ValueError:
            continue
        penvs = _prepare_envs(c.expr, witness_bank[c.case_id])
        if not penvs:
            continue
        prepared[c.case_id] = penvs
        src = f"input{case_idx}"
        lines.append(f"{src} : E := {f_expr}")
        params = ",".join(f"{v.name}:Complex(Float)" for v in c.vars)
        direct = f"direct{case_idx}"
        lines.append(f"{direct}({params}):Complex(Float) == {f_expr}")
        variables = ",".join(f"'{v.name}::Symbol" for v in c.vars)
        points = []
        for idx, pe in enumerate(penvs):
            coords = []
            for v in c.vars:
                (rn, rd), (im, den) = pe["env"][v.name]
                coords.append(f"(({rn})/({rd})+%i*({im})/({den}))")
            points.append(",".join(p + "::E" for p in coords))
            args = ",".join(p + "::Complex(Float)" for p in coords)
            lines.append(f"ground{case_idx}p{idx} := {direct}({args})")
        for op_idx, (op, op_code) in enumerate(ops):
            eo = f"output{case_idx}o{op_idx}"
            lines.append(f"{eo} := {op_code.replace('e_in', src)}")
            for idx, point in enumerate(points):
                specialized = f"eval({eo},[{variables}],[{point}])" if c.vars else eo
                # All arguments must evaluate before pointRow can print. There is
                # no shared numeric binding to survive an interpreter error.
                # Escape '_' as '__' because '_' is FriCAS's input-string escape character.
                fr_tag = f"FR_ROW|{c.case_id}|{op}|{idx}|".replace("_", "__")
                lines.append(f'pointRow("{fr_tag}",unparse({eo}::InputForm),'
                             f'complexNumeric({specialized}),ground{case_idx}p{idx})')

    proc = subprocess.run(
        [fc, "-nosman"],
        input="\n".join(lines) + "\n)quit\n",
        text=True,
        capture_output=True,
        timeout=max(240, 20 * len(cases)),
        check=False,
    )
    if proc.returncode:
        raise RuntimeError(f"FriCAS runner failed: {proc.stderr[:600]}")
    version = re.search(r"Version: FriCAS ([^\s]+)", proc.stdout)
    collector = _Candidates("FriCAS", version[1] if version else "unknown", cases, prepared, to_fricas_str)
    for match in re.finditer(r'"FR_ROW\|([^"]+)"', proc.stdout):
        fields = "".join(match[1].split()).split("|")
        if len(fields) == 8:
            cid, op, idx, code, *nums = fields
            vr, vi, gr, gi = (n.replace("_", "") for n in nums)
            collector.observe(cid, op, int(idx), code, (gr, gi), (vr, vi))
    return collector.rows
