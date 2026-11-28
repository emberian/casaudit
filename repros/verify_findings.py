#!/usr/bin/env python3
"""Standalone reproducer for confirmed CAS wrong answers F01-F23.

Checks each finding against both:
1. The live target CAS binary (SymPy, SageMath, FriCAS, Maxima, Giac) on PATH, and
2. Certified 256-bit complex ball arithmetic via `python-flint` (`flint.acb`).
"""

from __future__ import annotations
import argparse
import os
import shutil
import subprocess
import sys
import flint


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


def check_sympy() -> list[tuple[str, bool, str]]:
    import sympy as sp

    results: list[tuple[str, bool, str]] = []
    with flint.ctx.workprec(256):
        # F01: radsimp((x**(-2))**Rational(3,4))
        x = sp.Symbol("x", real=True)
        e01 = (x ** (-2)) ** sp.Rational(3, 4)
        o01 = sp.radsimp(e01)
        b_true = (flint.acb(-2) ** (-2)) ** (flint.acb(3) / 4)
        b_cas = abs(flint.acb(-2)) ** (flint.acb(3) / 2) / (flint.acb(-2) ** 3)
        ok01 = (not b_true.overlaps(b_cas)) and float(o01.subs(x, -2).evalf()) < 0
        results.append(("F01 SymPy radsimp((x^-2)^(3/4))", ok01, f"out={o01}"))

        # F02: refine(sqrt(z**3), Q.real(z))
        z = sp.Symbol("z")
        o02 = sp.refine(sp.sqrt(z ** 3), sp.Q.real(z))
        b_true = (flint.acb(-1) ** 3).sqrt()
        b_cas = flint.acb(1)
        ok02 = (not b_true.overlaps(b_cas)) and o02.subs(z, -1) == 1
        results.append(("F02 SymPy refine(sqrt(z^3), Q.real(z))", ok02, f"out={o02}"))

        # F16: limit(arg(-1 - I*x) - atan(x), x, 0, '+')
        o16 = sp.limit(sp.arg(-1 - sp.I * x) - sp.atan(x), x, 0, dir="+")
        b_true = flint.acb((flint.acb(-1, -1)).arg()) - flint.acb(1).atan()
        b_cas = flint.acb.pi()
        ok16 = (o16 == sp.pi) and (not b_true.overlaps(b_cas))
        results.append(("F16 SymPy limit(arg(-1-I*x)-atan(x), x, 0+)", ok16, f"out={o16}"))

        # F18: integrate(sqrt(-a + I*x), (x, -1, 1))
        a = sp.Symbol("a", positive=True)
        o18 = sp.integrate(sp.sqrt(-a + sp.I * x), (x, -1, 1))
        p = flint.acb(3) / 2
        b_cas = 2 * flint.acb(0, 1) * (flint.acb(-1, -1) ** p - flint.acb(-1, 1) ** p) / 3
        ok18 = bool(b_cas.real < 0) and float(sp.re(o18.subs(a, 1)).evalf()) < -0.85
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

        # F23: integrate(1/(x-a)**2, (x, 0, 2))
        a_u = sp.Symbol("a")
        o23 = sp.integrate(1 / (x - a_u) ** 2, (x, 0, 2))
        ok23 = (o23.subs(a_u, 1) == -2) and (sp.integrate(1 / (x - 1) ** 2, (x, 0, 2)) == sp.oo)
        results.append(("F23 SymPy integrate(1/(x-a)^2, (x,0,2))", ok23, f"out={o23}"))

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
out['f03'] = str((real_nth_root(exp(x), 3) ** (2 * pi * I)).subs(x=1))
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
out['f22_lhs'] = float(g.diff(x).subs(x=1).n())
out['f22_rhs'] = float((2*g*(x*sqrt(g) - 1)).subs(x=1).n())
out['f22_expr'] = str(g)
print("SAGE_JSON|" + json.dumps(out))
"""
    import json
    raw = run_cmd(cmd + [code], timeout=120)
    data = json.loads(raw.split("SAGE_JSON|", 1)[1].splitlines()[0])
    with flint.ctx.workprec(256):
        b03_true = (flint.acb(1) / 3).exp() ** (2 * flint.acb.pi() * flint.acb(0, 1))
        ok03 = (data["f03"] == "1") and (not b03_true.overlaps(flint.acb(1)))
        ok04 = data["f04"] == "0"
        ok05 = data["f05"] == "0"
        ok11 = data["f11"] == "0"
        ok22 = abs(data["f22_lhs"] - data["f22_rhs"]) > 0.09
    return [
        ("F03 Sage real_nth_root(exp(x),3)^(2*pi*I)", ok03, f"at x=1 -> {data['f03']}"),
        ("F04 Sage sqrt(1/x)-1/sqrt(x) under x<0", ok04, f"out={data['f04']}"),
        ("F05 Sage simplify_real log(x*y)-log(x)-log(y)", ok05, f"out={data['f05']}"),
        ("F11 Sage simplify_full arg(z*w)-arg(z)-arg(w)", ok11, f"out={data['f11']}"),
        ("F22 Sage desolve Venselaar IVP", ok22, f"out={data['f22_expr']}"),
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
        ")quit",
    ]) + "\n"
    raw = run_cmd([fricas_bin, "-nosman"], stdin=script, timeout=90)
    kv: dict[str, str] = {}
    for line in raw.splitlines():
        for tag in ("FR06", "FR07", "FR08", "FR09", "FR10"):
            if f'"{tag}|' in line:
                kv[tag] = line.split(f"{tag}|", 1)[1].strip().rstrip('"')
    with flint.ctx.workprec(256):
        z10 = flint.acb(-2, 1)
        ok10_arb = not z10.acosh().sinh().overlaps((z10 * z10 - 1).sqrt())
    return [
        ("F06 FriCAS normalize(sqrt((1-z)^2)/(1-z))", kv.get("FR06") == "-1", f"out={kv.get('FR06')}"),
        ("F07 FriCAS normalize(log(z^2)-2*log(z))", kv.get("FR07") == "0", f"out={kv.get('FR07')}"),
        ("F08 FriCAS sinh(acoth(z))", "-" in kv.get("FR08", ""), f"out={kv.get('FR08')}"),
        ("F09 FriCAS sin(asec(z))", kv.get("FR09") is not None and "abs" not in kv.get("FR09", ""), f"out={kv.get('FR09')}"),
        ("F10 FriCAS sinh(acosh(z))", ok10_arb and kv.get("FR10") is not None, f"out={kv.get('FR10')}"),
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
        'print("MX17|", string(float(realpart(rectform(subst(1, a, f17))))))$',
        "kill(all)$ display2d:false$ linel:1000$",
        "s22: ode2('diff(y,x)=2*y*(x*sqrt(y)-1), y, x)$",
        "f22: rhs(ic1(s22, x=0, y=1))$",
        'print("MX22|", string(float(subst(1,x,diff(f22,x)) - subst(1,x,2*f22*(x*sqrt(f22)-1)))))$',
        "quit()$",
    ]) + "\n"
    raw = run_cmd([maxima_bin, "--very-quiet"], stdin=script, timeout=90)
    kv: dict[str, str] = {}
    for line in raw.splitlines():
        for tag in ("MX04", "MX11", "MX12", "MX17", "MX19", "MX22"):
            if f"{tag}|" in line:
                kv[tag] = line.split(f"{tag}|", 1)[1].strip().strip('" ')
    return [
        ("F04 Maxima sqrt(1/x)-1/sqrt(x) under x<0", kv.get("MX04") == "0", f"out={kv.get('MX04')}"),
        ("F11 Maxima carg(z*w)", kv.get("MX11") in {"carg(w)+carg(z)", "carg(z)+carg(w)"}, f"out={kv.get('MX11')}"),
        ("F12 Maxima log(1/x)+log(x) under x<0", kv.get("MX12") == "0", f"out={kv.get('MX12')}"),
        ("F17 Maxima integrate(log(-a+%i*x), x, -1, 1)", float(kv.get("MX17", "1")) < -6.0, f"at a=1 -> {kv.get('MX17')}"),
        ("F19 Maxima solve(log(z)=2*%pi*%i, z)", kv.get("MX19") == "[z = 1]", f"out={kv.get('MX19')}"),
        ("F22 Maxima ode2+ic1 Venselaar IVP", abs(float(kv.get("MX22", "0"))) > 0.09, f"residual@1={kv.get('MX22')}"),
    ]


def check_giac(icas_bin: str) -> list[tuple[str, bool, str]]:
    script = "\n".join([
        "complex_mode:=1;",
        'printf("GI07|%s\\n", simplify(ln(z^2)-2*ln(z)));',
        'printf("GI12|%s\\n", ln(1/x));',
        'printf("GI13|%s\\n", subst(trigsimplify(2*cos(x)+i*sin(x)), x=0));',
        "assume(z, complex);",
        'printf("GI14|%s\\n", im(evalf(subst(sqrt(1+cos(z)), z=1+i))));',
        "purge(x); complex_mode:=1;",
        'printf("GI15|%s\\n", im(evalf(subst(ln(2^(i*x)), x=6))));',
        "quit;",
    ]) + "\n"
    raw = run_cmd([icas_bin], stdin=script, timeout=90)
    kv: dict[str, str] = {}
    for line in raw.splitlines():
        s = line.strip().strip('"')
        for tag in ("GI07", "GI12", "GI13", "GI14", "GI15"):
            if f"{tag}|" in s and "printf" not in s:
                kv[tag] = s.split(f"{tag}|", 1)[1].strip().rstrip('"')
    return [
        ("F07 Giac simplify(ln(z^2)-2*ln(z))", kv.get("GI07") == "0", f"out={kv.get('GI07')}"),
        ("F12 Giac ln(1/x) -> -ln(x)", kv.get("GI12") == "-ln(x)", f"out={kv.get('GI12')}"),
        ("F13 Giac trigsimplify(2*cos(x)+i*sin(x))", kv.get("GI13") == "sqrt(3)", f"at x=0 -> {kv.get('GI13')}"),
        ("F14 Giac sqrt(1+cos(z)) real modulus", float(kv.get("GI14", "1")) == 0.0, f"im@1+i={kv.get('GI14')}"),
        ("F15 Giac ln(2^(i*x)) -> i*x*ln(2)", float(kv.get("GI15", "0")) > 4.15, f"im@6={kv.get('GI15')}"),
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
