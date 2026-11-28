#!/usr/bin/env python3
"""Standalone reproducer for confirmed CAS wrong answers F01-F28.

Checks each finding against both:
1. The live target CAS binary (SymPy, SageMath, FriCAS, Maxima, Giac) on PATH, and
2. Independent mathematical witnesses, using certified complex balls for elementary rewrites.
"""

from __future__ import annotations
import argparse
import ast
from fractions import Fraction
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import flint
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from casaudit.oracle import eval_disjoint_acb, eval_expr_acb
from casaudit.parser import parse_elementary, sympy_to_ir


def run_cmd(argv: list[str], stdin: str = "", timeout: int = 60) -> str:
    proc = subprocess.run(
        argv,
        input=stdin,
        text=True,
        capture_output=True,
        timeout=timeout,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Command {argv} exited {proc.returncode}: {proc.stderr[:400]}")
    return proc.stdout


def as_ir(expr, variables):
    if isinstance(expr, str):
        expr = parse_elementary(expr, {v: sp.Symbol(v) for v in variables})
    return sympy_to_ir(expr)


def witness_env(point):
    return {name: tuple(map(Fraction, v if isinstance(v, tuple) else (v, 0)))
            for name, v in point.items()}


def rewrite(label, original, emitted, **point):
    env = witness_env(point)
    witness = eval_disjoint_acb(as_ir(original, env), as_ir(emitted, env), env)
    detail = f"out={emitted}, at {point}"
    if witness is not None:
        detail += f", {witness.prec} bits: {witness.ball_in.val} vs {witness.ball_out.val}"
    return label, witness is not None, detail


def ivp_residual(emitted):
    """Check the initial value and enclose the ODE residual of the actual candidate at x=1."""
    x = sp.Symbol("x", real=True)
    y = parse_elementary(emitted, {"x": x}) if isinstance(emitted, str) else emitted
    if y.subs(x, 0) != 1:
        return False
    residual = sp.diff(y, x) - 2*y*(x*sp.sqrt(y) - 1)
    return eval_disjoint_acb(sympy_to_ir(residual), sympy_to_ir(sp.S.Zero),
                             witness_env({"x": 1})) is not None


def certified_floor(x: flint.arb) -> int:
    """Floor of a real ball, or an error if the ball does not determine it."""
    n = int(x.mid().floor().unique_fmpz())
    if not (x > n and x < n + 1):
        raise ValueError(f"floor not determined by {x}")
    return n


def eval_giac_floor_expr(text: str, z: flint.acb) -> flint.acb:
    """Enclose a Giac expression in z built from + - * / ^, integers, i, pi and floor.

    Giac's floor acts on each coordinate of a complex number and its power is the principal
    one; both are checked on the binary in repros/transcripts/F26-giac-asin-sin.txt.
    """
    names = {"z": z, "i": flint.acb(0, 1), "pi": flint.acb.pi()}

    def ev(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return flint.acb(node.value)
        if isinstance(node, ast.Name) and node.id in names:
            return names[node.id]
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -ev(node.operand)
        if isinstance(node, ast.BinOp):
            a, b = ev(node.left), ev(node.right)
            if isinstance(node.op, ast.Add):
                return a + b
            if isinstance(node.op, ast.Sub):
                return a - b
            if isinstance(node.op, ast.Mult):
                return a * b
            if isinstance(node.op, ast.Div):
                return a / b
            if isinstance(node.op, ast.Pow):
                return a ** b
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                and node.func.id == "floor" and len(node.args) == 1 and not node.keywords):
            w = ev(node.args[0])
            return flint.acb(certified_floor(w.real), certified_floor(w.imag))
        raise ValueError(f"unsupported Giac syntax: {ast.dump(node)}")

    return ev(ast.parse(text.replace("^", "**"), mode="eval").body)


def check_sympy() -> list[tuple[str, bool, str]]:
    results: list[tuple[str, bool, str]] = []
    with flint.ctx.workprec(256):
        # F01: radsimp((x**(-2))**Rational(3,4))
        x = sp.Symbol("x", real=True)
        e01 = (x ** (-2)) ** sp.Rational(3, 4)
        o01 = sp.radsimp(e01)
        results.append(rewrite("F01 SymPy radsimp((x^-2)^(3/4))", e01, o01, x=-2))

        # F02: refine(sqrt(z**3), Q.real(z))
        z = sp.Symbol("z")
        e02 = sp.sqrt(z ** 3)
        o02 = sp.refine(e02, sp.Q.real(z))
        results.append(rewrite("F02 SymPy refine(sqrt(z^3), Q.real(z))", e02, o02, z=-1))

        # F16: limit(arg(-1 - I*x) - atan(x), x, 0, '+')
        o16 = sp.limit(sp.arg(-1 - sp.I * x) - sp.atan(x), x, 0, dir="+")
        # For x > 0 the point lies below the negative axis and arg(-1-I*x) = atan(x)-pi.
        results.append(rewrite("F16 SymPy limit(arg(-1-I*x)-atan(x), x, 0+)", -sp.pi, o16))

        # F18: integrate(sqrt(-a + I*x), (x, -1, 1))
        a = sp.Symbol("a", positive=True)
        o18 = sp.integrate(sp.sqrt(-a + sp.I * x), (x, -1, 1))
        output = eval_expr_acb(sympy_to_ir(o18), witness_env({"a": 1}), 256)
        ok18 = output.defined and output.val.is_finite() and bool(output.val.real < 0)
        results.append(("F18 SymPy integrate(sqrt(-a+I*x), (x,-1,1))", ok18, f"out={o18}"))

        # F19: solveset(log(z) - 2*pi*I, z, S.Complexes)
        o19 = sp.solveset(sp.log(z) - 2 * sp.pi * sp.I, z, domain=sp.S.Complexes)
        ok19 = (o19 == sp.FiniteSet(1)) and (sp.log(1) - 2 * sp.pi * sp.I != 0)
        results.append(("F19 SymPy solveset(log(z)-2*pi*I)", ok19, f"out={o19}"))

        # F20: solveset(x**(1/3) + 2, x, S.Reals)
        o20 = sp.solveset(x ** sp.Rational(1, 3) + 2, x, domain=sp.S.Reals)
        b_res = flint.acb(-8) ** (flint.acb(1) / 3) + 2
        ok20 = (o20 == sp.FiniteSet(-8)) and (not b_res.contains(0))
        results.append(("F20 SymPy solveset(x^(1/3)+2, S.Reals)", ok20, f"out={o20}"))

        # F21: solveset((x-2)*(sqrt(3+4*I*x)-(2+I)), x, S.Reals)
        p21 = (x - 2) * (sp.sqrt(3 + 4 * sp.I * x) - (2 + sp.I))
        o21 = sp.solveset(p21, x, domain=sp.S.Reals)
        ok21 = (o21 == sp.FiniteSet(2)) and (sp.simplify(p21.subs(x, 1)) == 0)
        results.append(("F21 SymPy solveset missed real root x=1", ok21, f"out={o21}"))

        y = sp.Function("y")(x)
        ode = sp.Eq(sp.diff(y, x), 2*y*(x*sp.sqrt(y) - 1))
        family = sp.dsolve(ode, y)
        c1 = sp.Symbol("C1")
        candidate = family.subs(c1, -2)
        accepted, _ = sp.checkodesol(ode, candidate)
        ok22 = family.has(c1) and accepted is False and ivp_residual(candidate.rhs)
        results.append(("F22 SymPy dsolve unrestricted family", ok22,
                        f"out={family}, checkodesol(C1=-2)={accepted}"))
        try:
            ivp = sp.dsolve(ode, y, ics={y.subs(x, 0): 1})
        except NotImplementedError as exc:
            results.append(("F22 SymPy dsolve with initial condition", True,
                            f"NotImplementedError: {exc}"))
        else:
            results.append(("F22 SymPy dsolve with initial condition", False, f"out={ivp}"))

        # F23: integrate(1/(x-a)**2, (x, 0, 2))
        a_u = sp.Symbol("a")
        o23 = sp.integrate(1 / (x - a_u) ** 2, (x, 0, 2))
        ok23 = (o23.subs(a_u, 1) == -2) and (sp.integrate(1 / (x - 1) ** 2, (x, 0, 2)) == sp.oo)
        results.append(("F23 SymPy integrate(1/(x-a)^2, (x,0,2))", ok23, f"out={o23}"))

        # F28: integrate(x**a*x**b, (x, 0, 1)) with unrestricted symbols
        x_u, b_u = sp.Symbol("x"), sp.Symbol("b")
        o28 = sp.integrate(x_u ** a_u * x_u ** b_u, (x_u, 0, 1))
        first = o28.args[0] if isinstance(o28, sp.Piecewise) else None
        at_witness = o28.subs({a_u: 0, b_u: -2})
        ground = sp.integrate(x_u ** 0 * x_u ** -2, (x_u, 0, 1))
        # Independent check: the truncated integral of x^(0-2) over [2^-30, 1] is 2^30 - 1.
        truncated = flint.acb.integral(lambda t, _: t ** (-2), flint.arb(2) ** (-30), 1)
        ok28 = (
            first is not None
            and first.expr == 1 / (a_u + b_u + 1)
            and first.cond == sp.Ne(a_u, -b_u - 1)
            and at_witness == -1
            and ground == sp.oo
            and bool(truncated.real > 10 ** 9)
        )
        results.append(("F28 SymPy integrate(x^a*x^b, (x,0,1))", ok28,
                        f"out={o28}, at a=0,b=-2: {at_witness}, ground={ground}, "
                        f"integral over [2^-30,1]={truncated.real}"))

    return results


def check_sage(sage_bin: str) -> list[tuple[str, bool, str]]:
    sage_py = os.path.join(os.path.dirname(os.path.realpath(sage_bin)), "python3")
    cmd = [sage_py, "-c"] if os.path.exists(sage_py) else [sage_bin, "-c"]
    code = r"""
import json
from sage.all import SR, I, pi, exp, log, sqrt, arg, assume, forget, real_nth_root, function, desolve, diff
out = {}
forget()
x = SR.var('x', domain='real')
g = real_nth_root(exp(x), 3) ** (2 * pi * I)
out['f03_expr'] = str(g)
out['f03'] = str(g.subs(x=1))
forget()
x = SR.var('x', domain='real'); assume(x < 0)
out['f04'] = str(sqrt(1/x) - 1/sqrt(x))
forget()
x = SR.var('x', domain='real'); y = SR.var('y', domain='real'); assume(x < 0, y < 0)
out['f05'] = str((log(x*y) - log(x) - log(y)).simplify_real())
forget()
z = SR.var('z', domain='complex'); w = SR.var('w', domain='complex')
out['f11'] = str((arg(z*w) - arg(z) - arg(w)).simplify_full())
forget()
x = SR.var('x'); yf = function('yf')(x)
g = desolve(diff(yf, x) == 2*yf*(x*sqrt(yf) - 1), yf, ics=[0, 1])
out['f22_expr'] = str(g)
print("SAGE_JSON|" + json.dumps(out))
"""
    raw = run_cmd(cmd + [code], timeout=120)
    data = json.loads(raw.split("SAGE_JSON|", 1)[1].splitlines()[0])
    return [
        # exp(x) is positive, so its real cube root is exp(x/3). Sage specializes
        # its symbolic result exactly before we decode the ground expression.
        rewrite(f"F03 Sage {data['f03_expr']} at x=1", "exp(x/3)^(2*pi*i)", data["f03"], x=1),
        rewrite("F04 Sage sqrt(1/x)-1/sqrt(x)", "sqrt(1/x)-1/sqrt(x)", data["f04"], x=-2),
        rewrite("F05 Sage simplify_real log(x*y)-log(x)-log(y)", "log(x*y)-log(x)-log(y)",
                data["f05"], x=-2, y=-2),
        rewrite("F11 Sage simplify_full arg(z*w)-arg(z)-arg(w)", "arg(z*w)-arg(z)-arg(w)",
                data["f11"], z=(-2, 1), w=(-2, 1)),
        ("F22 Sage desolve Venselaar IVP", ivp_residual(data["f22_expr"]), f"out={data['f22_expr']}"),
    ]


def check_fricas(fricas_bin: str) -> list[tuple[str, bool, str]]:
    script = "\n".join([
        ")set messages autoload off",
        ")set output length 240",
        'print(concat(["FR06|", unparse(normalize(sqrt((1-z)^2)/(1-z))::InputForm)]))',
        'print(concat(["FR07|", unparse(normalize(log(z^2)-2*log(z))::InputForm)]))',
        'print(concat(["FR08|", unparse(sinh(acoth(z))::InputForm)]))',
        'print(concat(["FR09|", unparse(sin(asec(z))::InputForm)]))',
        'print(concat(["FR10|", unparse(sinh(acosh(z))::InputForm)]))',
        'print(concat(["FR24|", unparse(normalize(asin(sin(z)))::InputForm)]))',
        ")quit",
    ]) + "\n"
    raw = run_cmd([fricas_bin, "-nosman"], stdin=script, timeout=90)
    kv: dict[str, str] = {}
    for line in raw.splitlines():
        for tag in ("FR06", "FR07", "FR08", "FR09", "FR10", "FR24"):
            if f'"{tag}|' in line:
                kv[tag] = line.split(f"{tag}|", 1)[1].strip().rstrip('"')
    return [
        rewrite("F06 FriCAS normalize(sqrt((1-z)^2)/(1-z))", "sqrt((1-z)^2)/(1-z)", kv["FR06"], z=0),
        rewrite("F07 FriCAS normalize(log(z^2)-2*log(z))", "log(z^2)-2*log(z)", kv["FR07"], z=(-2, 1)),
        rewrite("F08 FriCAS sinh(acoth(z))", "sinh(atanh(1/z))", kv["FR08"], z=2),
        rewrite("F09 FriCAS sin(asec(z))", "sin(acos(1/z))", kv["FR09"], z=-2),
        rewrite("F10 FriCAS sinh(acosh(z))", "sinh(acosh(z))", kv["FR10"], z=(-2, 1)),
        rewrite("F24 FriCAS normalize(asin(sin(z)))", "asin(sin(z))", kv["FR24"], z=Fraction(1, 2)),
    ]


def check_maxima(maxima_bin: str) -> list[tuple[str, bool, str]]:
    script = "\n".join([
        "display2d:false$",
        "linel:1000$",
        "domain:real$ assume(x<0)$",
        'print("MX04|", string(sqrt(1/x)-1/sqrt(x)))$',
        'print("MX12|", string(log(1/x)+log(x)))$',
        "kill(all)$ display2d:false$ linel:1000$ domain:complex$ declare([z,w], complex)$",
        'print("MX11|", string(carg(z*w)))$',
        'print("MX19|", string(solve(log(z)=2*%pi*%i, z)))$',
        "kill(all)$ display2d:false$ linel:1000$ domain:complex$ assume(a>0)$",
        "f17: integrate(log(-a+%i*x), x, -1, 1)$",
        'print("MX17|", string(f17))$',
        "kill(all)$ display2d:false$ linel:1000$",
        "s22: ode2('diff(y,x)=2*y*(x*sqrt(y)-1), y, x)$",
        "f22: rhs(ic1(s22, x=0, y=1))$",
        'print("MX22|", string(f22))$',
        "kill(all)$ display2d:false$ linel:1000$ domain:complex$ m1pbranch:true$",
        "f25_rf: rectform((1/x)^(2/3))$",
        'print("MX25_SYM|", string(f25_rf))$',
        'print("MX25|", string(rectform(subst(x=-2, f25_rf))))$',
        'print("MX25_GND|", string(rectform((1/(-2))^(2/3))))$',
        "quit()$",
    ]) + "\n"
    raw = run_cmd([maxima_bin, "--very-quiet"], stdin=script, timeout=90)
    kv: dict[str, str] = {}
    for line in raw.splitlines():
        for tag in ("MX04", "MX11", "MX12", "MX17", "MX19", "MX22", "MX25_SYM", "MX25", "MX25_GND"):
            if f"{tag}|" in line:
                kv[tag] = line.split(f"{tag}|", 1)[1].strip().strip('" ')
    integral = eval_expr_acb(as_ir(kv["MX17"], ["a"]), witness_env({"a": 1}), 256)
    label25, ok25_arb, detail25 = rewrite(
        f"F25 Maxima rectform((1/x)^(2/3)) -> {kv['MX25_SYM']} at x=-2",
        "(1/x)^(2/3)",
        kv["MX25"],
        x=-2,
    )
    ok25_same_session = (
        eval_disjoint_acb(as_ir(kv["MX25_GND"], {}), as_ir(kv["MX25"], {}), {}) is not None
        and eval_disjoint_acb(
            as_ir("(1/x)^(2/3)", {"x": 1}), as_ir(kv["MX25_GND"], {}), witness_env({"x": -2})
        ) is None
    )
    return [
        rewrite("F04 Maxima sqrt(1/x)-1/sqrt(x)", "sqrt(1/x)-1/sqrt(x)", kv["MX04"], x=-2),
        rewrite("F11 Maxima carg(z*w)", "arg(z*w)", kv["MX11"], z=(-2, 1), w=(-2, 1)),
        rewrite("F12 Maxima log(1/x)+log(x)", "log(1/x)+log(x)", kv["MX12"], x=-2),
        ("F17 Maxima integrate(log(-a+i*x), x, -1, 1)",
         integral.defined and integral.val.is_finite() and bool(integral.val.real < 0), f"out={kv['MX17']}"),
        ("F19 Maxima solve(log(z)=2*pi*i, z)", kv["MX19"] == "[z = 1]", f"out={kv['MX19']}"),
        ("F22 Maxima ode2+ic1 Venselaar IVP", ivp_residual(kv["MX22"]), f"out={kv['MX22']}"),
        (label25, ok25_arb and ok25_same_session, f"{detail25}, ground={kv['MX25_GND']}"),
    ]


def check_giac(icas_bin: str) -> list[tuple[str, bool, str]]:
    script = """
complex_mode:=1;
assume(z, complex);
["GI07",simplify(ln(z^2)-2*ln(z))];
["GI12",ln(1/x)];
["GI13",trigsimplify(2*cos(x)+i*sin(x))];
["GI14",sqrt(1+cos(z))];
["GI15",ln(2^(i*x))];
["GI26",asin(sin(z))];
["GI26G",evalf(sin(asin(sin(1+4*i))))-evalf(sin(1+4*i))];
["GI27",integrate(1/(x-1),x,0,2)];
["GI27N",integrate(1/x,x,-1,2)];
"""
    raw = run_cmd([icas_bin], stdin=script, timeout=90)
    # Piped icas echoes commands with numbered prompts. Only bare result vectors match.
    kv = dict(re.findall(r'^\["(GI\d+[A-Z]?)",(.+)\]\s*$', raw, re.MULTILINE))

    # F26: enclose the printed formula at z = 1+4i and compare with the principal asin(sin(z)).
    z26 = flint.acb(1, 4)
    true26 = z26.sin().asin()
    giac26 = eval_giac_floor_expr(kv["GI26"], z26)
    ok26 = (
        true26.is_finite() and giac26.is_finite() and not true26.overlaps(giac26)
        and true26.contains(z26)
        # No branch of the inverse sine: the sine of the returned value is not sin(z).
        and not giac26.sin().overlaps(z26.sin())
    )

    # F27: Giac prints 0. The one-sided truncations of the integral are log(eps) and grow
    # without bound; the symmetric pair cancels and an asymmetric pair gives -log(2).
    def inv(t, _):
        return 1 / (t - 1)
    eps = [flint.arb(2) ** (-k) for k in (10, 20, 40)]
    left = [flint.acb.integral(inv, 0, 1 - e).real for e in eps]
    sym = flint.acb.integral(inv, 0, 1 - eps[1]) + flint.acb.integral(inv, 1 + eps[1], 2)
    asym = flint.acb.integral(inv, 0, 1 - eps[1]) + flint.acb.integral(inv, 1 + 2 * eps[1], 2)
    ok27 = (
        kv["GI27"].strip() == "0"
        and all(bool(v < -6.9 * (i + 1)) for i, v in enumerate(left))
        and sym.contains(0)
        and (asym.real + flint.arb(2).log()).contains(0) and not asym.contains(0)
    )
    return [
        ("F26 Giac asin(sin(z)), complex mode", ok26,
         f"out={kv['GI26']}, at z=1+4i: {giac26} vs principal {true26}; "
         f"sin(exact ground result)-sin(z)={kv['GI26G']}"),
        ("F27 Giac integrate(1/(x-1),x,0,2)", ok27,
         f"out={kv['GI27']}; one-sided truncations {[str(v) for v in left]}; "
         f"symmetric {sym.real}, asymmetric {asym.real}; integrate(1/x,x,-1,2)={kv['GI27N']}"),
        rewrite("F07 Giac simplify(ln(z^2)-2*ln(z))", "ln(z^2)-2*ln(z)", kv["GI07"], z=(-2, 1)),
        rewrite("F12 Giac ln(1/x)", "ln(1/x)", kv["GI12"], x=-2),
        rewrite("F13 Giac trigsimplify(2*cos(x)+i*sin(x))", "2*cos(x)+i*sin(x)", kv["GI13"], x=0),
        rewrite("F14 Giac sqrt(1+cos(z))", "sqrt(1+cos(z))", kv["GI14"], z=(1, 1)),
        rewrite("F15 Giac ln(2^(i*x))", "ln(2^(i*x))", kv["GI15"], x=6),
    ]


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--require-all", action="store_true", help="Fail if any CAS binary is missing")
    args = ap.parse_args()

    all_rows: list[tuple[str, bool, str]] = []
    all_rows.extend(check_sympy())

    for name, bin_name, fn in [
        ("SageMath", "sage", check_sage),
        ("FriCAS", "fricas", check_fricas),
        ("Maxima", "maxima", check_maxima),
        ("Giac", "icas", check_giac),
    ]:
        path = shutil.which(bin_name)
        if not path:
            if args.require_all:
                print(f"MISSING required binary: {bin_name} ({name})", file=sys.stderr)
                sys.exit(2)
            print(f"[skip] {name} ({bin_name} not on PATH)")
            continue
        all_rows.extend(fn(path))

    failed = 0
    for label, ok, detail in all_rows:
        status = "PASS" if ok else "FAIL"
        print(f"[{status}] {label}  ({detail})")
        if not ok:
            failed += 1
    print(f"\nVerified {len(all_rows) - failed}/{len(all_rows)} CAS + Arb checks.")
    if failed:
        sys.exit(1)


if __name__ == "__main__":
    main()
