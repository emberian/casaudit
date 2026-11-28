#!/usr/bin/env python3
"""Generate a family of integrands  sum_j a_j(x) exp(j g(x)),  decide each one with a Lean
certificate, and compare with what SymPy, Maxima, FriCAS and Sage answer.

  risch_family.py lean  <outdir>       write the generated Lean certificate files
  risch_family.py cas   <out.json>     run the four systems (binaries on PATH)
  risch_family.py report <in.json>     print the Markdown report

The family is deterministic (fixed seed).  A system's answer is classified as
`elementary` (closed form, no special function), `special` (erf, Ei, incomplete gamma, ...),
`unevaluated` (an integral sign remains), or `failed`.  Every closed form is differentiated
numerically (mpmath, 50 digits) and compared with the integrand at three points.
"""

from __future__ import annotations

import json
import random
import re
import shutil
import signal
import subprocess
import sys
from pathlib import Path

import mpmath as mp
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from casaudit.risch_exp import Instance, P_, emit_file, x  # noqa: E402

SEED = 20261128
EXPONENTS = [x, 2 * x, -x, x**2, -x**2, x**2 + x, x**3, x**2 / 2, -x**3 / 3 + x]
NUMS = [1, x, x + 1, x - 1, x**2, x**2 + 1, 2 * x - 1, x**2 - x + 1, x**3, 3 * x + 2]
DENS = [1, 1, 1, x, x**2, x + 1, (x - 1) ** 2, x**2 + 1, x * (x + 1), x**3, (x**2 + 1) ** 2,
        x**2 * (x + 1)]
PERTURB = [1, x, 1 / x, 1 / (x + 1), 1 / x**2, x**2, 1 / (x**2 + 1)]
JS = [1, 1, 1, -1, 2, -2, 3]
CHUNK = 20


def family() -> list[Instance]:
    rng = random.Random(SEED)
    out = []

    def rat():
        return sp.cancel(sp.Integer(rng.choice([1, 1, 2, -1, 3])) * rng.choice(NUMS)
                         / rng.choice(DENS))

    for n in range(120):
        g = rng.choice(EXPONENTS)
        gp = P_(sp.diff(g, x))
        js = rng.sample(sorted(set(JS)), rng.choice([1, 1, 1, 2]))
        terms = {}
        for j in js:
            mode = n % 3
            if mode == 0:                       # a random coefficient
                a = rat()
            else:                               # a derivative, perturbed when mode == 2
                y = rat()
                a = sp.cancel(sp.diff(y, x) + j * gp.as_expr() * y)
                if mode == 2:
                    a = sp.cancel(a + rng.choice([1, -1, 2]) * rng.choice(PERTURB))
            if a == 0:
                a = sp.Integer(1)
            terms[j] = a
        out.append(Instance(f"fam_{n:03d}", gp, g, terms).decide())
    return out


# ------------------------------------------------------------------ CAS drivers

class Timeout(Exception):
    pass


def _alarm(_s, _f):
    raise Timeout()


def run_sympy(insts, limit=25):
    from sympy.integrals.risch import NonElementaryIntegral, risch_integrate
    rows = {}
    signal.signal(signal.SIGALRM, _alarm)
    for inst in insts:
        f = inst.integrand()
        row = {}
        for key, fn in (("integrate", lambda: sp.integrate(f, x)),
                        ("risch_integrate", lambda: risch_integrate(f, x))):
            signal.alarm(limit)
            try:
                r = fn()
                row[key] = sp.sstr(r)
                if key == "risch_integrate":
                    row["risch_claims_nonelementary"] = isinstance(r, NonElementaryIntegral)
            except Timeout:
                row[key] = "TIMEOUT"
            except Exception as e:  # noqa: BLE001
                row[key] = f"ERROR {type(e).__name__}: {e}"[:300]
            finally:
                signal.alarm(0)
        rows[inst.name] = row
        print("sympy", inst.name, file=sys.stderr, flush=True)
    return rows


def _caret(e) -> str:
    return sp.sstr(e).replace("**", "^")


def run_maxima(insts, limit=90):
    rows = {}
    for inst in insts:
        src = (f"display2d:false$ linel:100000$ r: errcatch(integrate({_caret(inst.integrand())}, x))$\n"
               'print("ROW|", string(r))$\n')
        try:
            p = subprocess.run(["maxima", "--very-quiet"], input=src, text=True,
                               capture_output=True, timeout=limit)
            m = re.search(r"ROW\| (.*)", p.stdout)
            rows[inst.name] = m.group(1).strip() if m else "ERROR " + (p.stdout + p.stderr)[-300:]
        except subprocess.TimeoutExpired:
            rows[inst.name] = "TIMEOUT"
    return rows


def run_fricas(insts, limit=120):
    rows = {}
    for inst in insts:
        src = (")set output length 100000\n)set messages type off\n"
               f"r := integrate({_caret(inst.integrand())}, x)\n"
               'output(concat("ROW|", unparse(r::InputForm)))\noutput("ENDROW")\n)quit\n')
        try:
            p = subprocess.run(["fricas", "-nosman"], input=src, text=True,
                               capture_output=True, timeout=limit)
            m = re.search(r"ROW\|(.*?)\n\(\d+\) ->\s*ENDROW", p.stdout, re.S)   # long output wraps
            rows[inst.name] = (re.sub(r"\n\s*", "", m.group(1)).strip() if m
                               else "ERROR " + p.stdout[-300:])
        except subprocess.TimeoutExpired:
            rows[inst.name] = "TIMEOUT"
    return rows


SAGE_SCRIPT = r"""
import json, signal, sys
from sage.all import SR, var, integrate
x = var('x')
class T(Exception): pass
def h(*a): raise T()
signal.signal(signal.SIGALRM, h)
rows = {}
for name, src in json.load(open(sys.argv[1])):
    signal.alarm(90)
    try:
        rows[name] = str(integrate(SR(src), x))
    except T:
        rows[name] = "TIMEOUT"
    except Exception as e:
        rows[name] = ("ERROR %s: %s" % (type(e).__name__, e))[:300]
    finally:
        signal.alarm(0)
json.dump(rows, open(sys.argv[2], "w"))
"""


def run_sage(insts, workdir: Path):
    (workdir / "sage_in.json").write_text(json.dumps([(i.name, _caret(i.integrand())) for i in insts]))
    (workdir / "sage_run.py").write_text(SAGE_SCRIPT)
    sage_python = str(Path(shutil.which("sage")).resolve().parent / "python")
    subprocess.run([sage_python, str(workdir / "sage_run.py"), str(workdir / "sage_in.json"),
                    str(workdir / "sage_out.json")], check=True, timeout=7200)
    return json.loads((workdir / "sage_out.json").read_text())


# ------------------------------------------------------------------ classification

SPECIAL = re.compile(r"\b(erf|erfi|erfc|Ei|expint|expintegral_\w+|exp_integral_\w+|gamma_incomplete|uppergamma|"
                     r"lowergamma|Gamma|gamma|li|Si|Ci|Shi|Chi|hyper|meijerg|polylog|dilog|fresnel\w*)\b")
UNEVAL = re.compile(r"Integral\(|'integrate\(|\bintegrate\(|\bintegral\(|%integrate")


def classify(ans: str) -> str:
    if ans.startswith(("ERROR", "TIMEOUT")) or ans in ("[]", "false"):
        return "failed"
    if UNEVAL.search(ans):
        return "unevaluated"
    return "special" if SPECIAL.search(ans) else "elementary"


def _to_python(ans: str, system: str) -> str:
    s = ans.strip()
    if system == "maxima":
        s = s.strip("[]")
        s = s.replace("%e", "E_").replace("%pi", "PI_").replace("%i", "I_")
    elif system == "fricas":
        s = s.replace("%e", "E_").replace("%pi", "PI_").replace("%i", "I_")
    elif system == "sage":
        s = re.sub(r"\be\b", "E_", s)
        s = re.sub(r"\bpi\b", "PI_", s)
        s = re.sub(r"\bI\b", "I_", s)
    elif system == "sympy":
        s = re.sub(r"\bE\b", "E_", s)
        s = re.sub(r"\bpi\b", "PI_", s)
        s = re.sub(r"\bI\b", "I_", s)
    s = re.sub(r"(?<![\w.])(\d+)(?![\w.])", r"M(\1)", s)       # exact integers, not floats
    return s.replace("^", "**")


def _namespace(system: str):
    upper = lambda a, z: mp.gammainc(a, z)                     # noqa: E731
    ns = {"E_": mp.e, "PI_": mp.pi, "I_": mp.mpc(0, 1), "exp": mp.exp, "log": mp.log,
          "sqrt": mp.sqrt, "erf": mp.erf, "erfi": mp.erfi, "erfc": mp.erfc, "Ei": mp.ei,
          "expintegral_ei": mp.ei, "expintegral_e": mp.expint, "exp_integral_e": mp.expint, "expint": mp.expint,
          "gamma_incomplete": upper, "uppergamma": upper,
          "Gamma": (lambda *a: upper(*a) if len(a) == 2 else mp.gamma(*a)),
          "lowergamma": lambda a, z: mp.gammainc(a, 0, z), "sinh": mp.sinh, "cosh": mp.cosh,
          "atan": mp.atan, "Rational": lambda p, q: mp.mpf(p) / q, "pi": lambda: mp.pi,
          "complex": lambda a, b: mp.mpc(a, b), "M": mp.mpf, "abs": abs, "sin": mp.sin,
          "cos": mp.cos, "tan": mp.tan}
    ns["gamma"] = (lambda *a: upper(*a) if len(a) == 2 else mp.gamma(*a))
    return ns


def check_derivative(ans: str, system: str, integrand) -> str:
    """'ok', 'MISMATCH ...', or 'unchecked: reason'.

    The answer is evaluated as printed, with principal branches for every function.  A
    mismatch therefore means: not an antiderivative on (0.7, 2.1) under that reading."""
    mp.mp.dps = 50
    f = sp.lambdify(x, integrand, "mpmath")
    try:
        code = compile(_to_python(ans, system), "<answer>", "eval")
    except SyntaxError as e:
        return f"unchecked: {e.msg}"
    ns = _namespace(system)

    def defect(points, extra):
        worst = mp.mpf(0)
        for pt in points:
            d = mp.diff(lambda t: eval(code, {"__builtins__": {}}, {**ns, **extra, "x": t}), pt)
            want = f(pt)
            worst = max(worst, abs(d - want) / (1 + abs(want)))
        return worst

    tol = mp.mpf(10) ** (-15)
    try:
        real = defect([mp.mpf("0.7"), mp.mpf("1.3"), mp.mpf("2.1")], {})
        if real < tol:
            return "ok"
        # Off the real axis no argument sits on a branch cut; |z| is continued as z*sign(Re z).
        shifted = defect([mp.mpc("0.7", "0.01"), mp.mpc("1.3", "-0.01"), mp.mpc("2.1", "0.01")],
                         {"abs": lambda z: z * mp.sign(mp.re(z))})
    except Exception as e:  # noqa: BLE001
        return f"unchecked: {type(e).__name__}"
    if shifted < tol:
        return "ok off the real axis (differs on it by the branch chosen on a cut)"
    return f"MISMATCH (relative defect {mp.nstr(real, 3)})"


def judge(inst: Instance, ans: str, system: str) -> dict:
    cls = classify(ans)
    row = {"answer": ans, "class": cls}
    if cls in ("elementary", "special"):
        row["derivative"] = check_derivative(ans, system, inst.integrand())
    if inst.elementary and cls != "elementary":
        row["flag"] = "elementary primitive exists; not returned in elementary form"
    if not inst.elementary and cls == "elementary":
        row["flag"] = "closed elementary form returned for a certified non-elementary integrand"
    if row.get("derivative", "").startswith("MISMATCH"):
        row["flag"] = "derivative of the returned closed form differs from the integrand"
    return row


def main():
    cmd = sys.argv[1]
    insts = family()
    if cmd == "lean":
        outdir = Path(sys.argv[2])
        outdir.mkdir(parents=True, exist_ok=True)
        for n in range(0, len(insts), CHUNK):
            mod = f"ExpFamily{n // CHUNK:02d}"
            (outdir / f"{mod}.lean").write_text(
                emit_file(f"family instances {n}-{n + CHUNK - 1}", mod, insts[n:n + CHUNK]))
        print(f"{len(insts)} instances, {sum(i.elementary for i in insts)} elementary")
    elif cmd == "cas":
        out = Path(sys.argv[2])
        for exe in ("maxima", "fricas", "sage"):
            if not shutil.which(exe):
                raise SystemExit(f"{exe} not on PATH")
        from concurrent.futures import ProcessPoolExecutor
        runs = {"sympy": (run_sympy, insts), "maxima": (run_maxima, insts),
                "fricas": (run_fricas, insts), "sage": (run_sage, insts, out.parent)}
        raw = {}
        with ProcessPoolExecutor(4) as pool:
            jobs = {}
            for system, (fn, *args) in runs.items():
                cache = out.parent / f"raw_{system}.json"
                if cache.exists():
                    raw[system] = json.loads(cache.read_text())
                else:
                    jobs[system] = pool.submit(fn, *args)
            for system, job in jobs.items():
                raw[system] = job.result()
                (out.parent / f"raw_{system}.json").write_text(json.dumps(raw[system], indent=1))
        sym = raw.pop("sympy")
        rows = []
        for inst in insts:
            row = {"name": inst.name, "integrand": sp.sstr(inst.integrand()),
                   "g": sp.sstr(inst.g), "elementary": inst.elementary,
                   "certificates": {str(j): c.kind for j, c in inst.certs.items()},
                   "primitive": sp.sstr(inst.antiderivative()) if inst.elementary else None,
                   "sympy": judge(inst, sym[inst.name]["integrate"], "sympy"),
                   "sympy_risch": {"answer": sym[inst.name]["risch_integrate"],
                                   "claims_nonelementary":
                                       sym[inst.name].get("risch_claims_nonelementary")}}
            for system in ("maxima", "fricas", "sage"):
                row[system] = judge(inst, raw[system][inst.name], system)
            rows.append(row)
        out.write_text(json.dumps(rows, indent=1))
        print(f"wrote {len(rows)} rows")
    elif cmd == "report":
        rows = json.loads(Path(sys.argv[2]).read_text())
        report(rows)


def report(rows):
    n = len(rows)
    el = [r for r in rows if r["elementary"]]
    ne = [r for r in rows if not r["elementary"]]
    print(f"Instances: {n}; certified elementary: {len(el)}; certified non-elementary: {len(ne)}.\n")
    print("| System | elementary: closed elementary form | special functions | unevaluated | failed |"
          " non-elementary: unevaluated | special functions | elementary form | failed | derivative mismatch |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for system in ("sympy", "maxima", "fricas", "sage"):
        def cnt(group, cls):
            return sum(1 for r in group if r[system]["class"] == cls)
        wrong = sum(1 for r in rows if r[system].get("derivative", "").startswith("MISMATCH"))
        print(f"| {system} | {cnt(el, 'elementary')} | {cnt(el, 'special')} | {cnt(el, 'unevaluated')} |"
              f" {cnt(el, 'failed')} | {cnt(ne, 'unevaluated')} | {cnt(ne, 'special')} |"
              f" {cnt(ne, 'elementary')} | {cnt(ne, 'failed')} | {wrong} |")
    rc_false = [r for r in el if r["sympy_risch"]["claims_nonelementary"]]
    rc_true = [r for r in ne if r["sympy_risch"]["claims_nonelementary"]]
    print(f"\nSymPy `risch_integrate` returned `NonElementaryIntegral` on {len(rc_true)} of the"
          f" {len(ne)} certified non-elementary integrands and on {len(rc_false)} of the"
          f" {len(el)} certified elementary ones.\n")
    for title, pred in (
        ("Closed forms whose derivative differs from the integrand", lambda r, s: r[s].get("derivative", "").startswith("MISMATCH")),
        ("Elementary form returned for a certified non-elementary integrand",
         lambda r, s: not r["elementary"] and r[s]["class"] == "elementary"),
        ("Elementary primitive exists, system left an integral or failed",
         lambda r, s: r["elementary"] and r[s]["class"] in ("unevaluated", "failed")),
        ("Elementary primitive exists, system answered with special functions",
         lambda r, s: r["elementary"] and r[s]["class"] == "special"),
    ):
        hits = [(r, s) for r in rows for s in ("sympy", "maxima", "fricas", "sage") if pred(r, s)]
        print(f"### {title} ({len(hits)})\n")
        if hits:
            print("| Instance | Integrand | System | Answer | Certified primitive |")
            print("|---|---|---|---|---|")
            for r, s in hits:
                ans = r[s]["answer"]
                ans = ans if len(ans) < 160 else ans[:157] + "..."
                print(f"| `{r['name']}` | `{r['integrand']}` | {s} | `{ans}`"
                      f" {r[s].get('derivative', '')} | `{r['primitive']}` |")
            print()
    unchecked = sum(1 for r in rows for s in ("sympy", "maxima", "fricas", "sage")
                    if r[s].get("derivative", "").startswith("unchecked"))
    print(f"Closed forms whose derivative could not be evaluated by the checker: {unchecked}.")


if __name__ == "__main__":
    main()
