#!/usr/bin/env python3
"""Wall-clock measurements. Run with the CAS environment's Python and warm Lean dependencies."""

import argparse
import json
import math
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
SYSTEMS = ("sympy", "sage", "maxima", "giac", "fricas")


def summarize(ns):
    """Nearest-rank p95, median and aggregate throughput, in units of the named operation."""
    return {
        "n": len(ns),
        "median_ms": statistics.median(ns) / 1e6,
        "p95_ms": sorted(ns)[math.ceil(0.95 * len(ns)) - 1] / 1e6,
        "per_second": len(ns) * 1e9 / sum(ns),
        "samples_ns": ns,
    }


def balls(reps):
    from casaudit.ir import Expr, log, pow_int
    from casaudit.oracle import eval_expr_acb

    z = Expr.var("z")
    left, right = log(pow_int(z, 2)), Expr.lit(2) * log(z)
    env = {"z": (Fraction(-2), Fraction(1))}
    result = {}
    for bits in (128, 256, 512):
        for label, pair in (("point", False), ("pair", True)):
            samples = []
            for i in range(reps + 1):
                start = perf_counter_ns()
                for _ in range(128):
                    a = eval_expr_acb(left, env, bits)
                    if not (a.defined and a.off_cut and a.val.is_finite()):
                        raise ValueError("invalid log-square point")
                    if pair:
                        b = eval_expr_acb(right, env, bits)
                        if not (b.defined and b.off_cut and not a.val.overlaps(b.val)):
                            raise ValueError("invalid log-square witness")
                elapsed = perf_counter_ns() - start
                if i:
                    samples.append(elapsed / 128)
            result[f"arb_{bits}_{label}"] = summarize(samples)
    return result


def worker_spec(name, sage_python):
    """Use a native simplifier, then substitute x=0 and return the exact integer."""
    if name in ("sympy", "sage"):
        if name == "sympy":
            python = sys.executable
            setup = "from sympy import symbols, cancel\nx = symbols('x')"
            calc = "cancel((x**2-k*k)/(x-k)).subs(x,0)"
        else:
            python = sage_python
            setup = "from sage.all import SR\nx = SR.var('x')"
            calc = "((x**2-k*k)/(x-k)).simplify_rational().subs(x=0)"
        driver = f"""{setup}
import sys
for line in sys.stdin:
    k = int(line)
    print('COST=' + str({calc}) if k else 'COSTEND')
"""
        return [python, "-u", "-c", driver], "", str, "0"
    if name == "maxima":
        row = 'print(sconcat("COST=",subst(0,x,ratsimp((x^2-{0}^2)/(x-{0})))))$'
        return ["maxima", "--very-quiet"], "display2d:false$", row.format, 'print("COSTEND")$'
    if name == "giac":
        row = 'print("COST="+string(subst(normal((x^2-{0}^2)/(x-{0})),x=0)));'
        return ["icas"], "", row.format, 'print("COSTEND");'
    row = 'print(concat("COST=",string(retract(eval(simplify(((x^2-{0}^2)/(x-{0}))::Expression(Integer)),x=0))@Integer)))'
    return ["fricas", "-nosman"], ")set messages autoload off", row.format, 'print("COSTEND")'


def worker(name, sage_python, reps):
    argv, setup, row, end = worker_spec(name, sage_python)
    # 16 small commands fit in a pipe. Read every result, including the end of batch.
    width = 16
    samples = []
    record = re.compile(r'(?:\(\d+\) ->\s*)*"?(COST=\d+|COSTEND)"?')
    with subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True) as process:
        try:
            if setup:
                process.stdin.write(setup + "\n")
            for batch in range(reps + 1):
                keys = list(range(1 + batch * width, 1 + (batch + 1) * width))
                script = "\n".join([*(row(k) for k in keys), end]) + "\n"
                observed = []
                start = perf_counter_ns()
                process.stdin.write(script)
                process.stdin.flush()
                for line in process.stdout:
                    match = record.fullmatch(line.strip())
                    if match and match[1] == "COSTEND":
                        break
                    if match:
                        observed.append(int(match[1][5:]))
                else:
                    raise RuntimeError(f"{name} exited before batch completion")
                elapsed = perf_counter_ns() - start
                if observed != keys:
                    raise ValueError(f"{name} batch {batch}: expected {keys}, received {observed}")
                if batch:
                    samples.append(elapsed / width)
        finally:
            process.stdin.close()
            process.stdout.read()
    if process.returncode:
        raise RuntimeError(f"{name} worker exited {process.returncode}")
    return summarize(samples)


def runners(reps, systems):
    from casaudit import runners as batch
    from casaudit.gen_branch_cuts import build_witness_envs, generate_branch_cut_corpus

    names = {"log_prod_zw", "sqrt_inv_x_neg"}
    cases = [c for c in generate_branch_cut_corpus() if c.case_id in names]
    if len(cases) != len(names):
        raise ValueError("branch-cut workload has changed")
    envs = {c.case_id: build_witness_envs(c) for c in cases}
    result = {}
    for system in systems:
        samples, counts, errors = [], [], []
        run = getattr(batch, "run_" + system + "_batch")
        for i in range(reps + 1):
            count, error = None, None
            start = perf_counter_ns()
            try:
                count = len(run(cases, envs))
            except (RuntimeError, subprocess.TimeoutExpired) as exc:
                error = type(exc).__name__
            elapsed = perf_counter_ns() - start
            if i:
                samples.append(elapsed / len(cases))
                counts.append(count)
                errors.append(error)
            elif error:
                print(f"{system} warmup ended with {error}", file=sys.stderr, flush=True)
        result[system + "_runner_submitted"] = dict(summarize(samples), hit_counts=counts,
                                                    batch_errors=errors)
        print(f"Measured {system} generator batches", file=sys.stderr, flush=True)
    return result


def lean(project, reps):
    # Sequential elaboration places stamps after kernel checking of the preceding declaration.
    stamp = 'run_cmd do IO.println s!"COSTSTAMP {← IO.monoNanosNow}"\n'
    proofs = [
        "theorem costAlg (x : ℝ) : (x+1)^2 = x^2+2*x+1 := by ring\n",
        "theorem costSin : (0 : ℝ) < Real.sin 1 := by interval_decide\n",
        "theorem costLog : (693/1000 : ℝ) < Real.log 2 := by interval_decide\n",
    ]
    source = 'import LeanCert.Tactic\nset_option leancert.trust "kernel"\n' + stamp
    for proof in proofs:
        source += proof + "#assert_trust kernel " + proof.split()[1] + "\n" + stamp
    samples = {k: [] for k in ("lake_env_lean_file", "ring", "interval_sin", "interval_log")}
    with tempfile.TemporaryDirectory(dir=project) as scratch:
        path = Path(scratch) / "Cost.lean"
        path.write_text(source)
        for i in range(reps + 1):
            start = perf_counter_ns()
            proc = subprocess.run(["lake", "env", "lean", "-DElab.async=false", str(path)],
                                  cwd=project, capture_output=True, text=True)
            elapsed = perf_counter_ns() - start
            if proc.returncode:
                raise RuntimeError(proc.stdout + proc.stderr)
            stamps = [int(t) for t in re.findall(r"^COSTSTAMP (\d+)$", proc.stdout, re.M)]
            if len(stamps) != 4:
                raise ValueError(proc.stdout)
            if i:
                samples["lake_env_lean_file"].append(elapsed)
                for key, a, b in zip(list(samples)[1:], stamps[:-1], stamps[1:], strict=True):
                    samples[key].append(b - a)
    return {k: summarize(v) for k, v in samples.items()}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--stage", choices=("all", "arb", "workers", "runners", "lean"), default="all")
    ap.add_argument("--system", choices=SYSTEMS, help="run the CAS stages for just this system")
    ap.add_argument("--reps", type=int, default=20, help="timed samples after one warmup")
    ap.add_argument("--lean-dir", type=Path, default=ROOT / "lean")
    ap.add_argument("--sage-python", help="defaults to python3 alongside sage on PATH")
    args = ap.parse_args()
    if args.reps < 1:
        ap.error("--reps must be positive")
    result = {}
    if args.stage in ("all", "arb"):
        result.update(balls(args.reps))
    if args.stage in ("all", "workers", "runners"):
        systems = (args.system,) if args.system else SYSTEMS
        for system in systems:
            binary = "icas" if system == "giac" else system
            if system != "sympy" and not shutil.which(binary):
                ap.error(f"missing {binary} on PATH")
        if args.stage in ("all", "workers"):
            sage_python = args.sage_python
            if "sage" in systems and not sage_python:
                sage_python = str(Path(shutil.which("sage")).resolve().with_name("python3"))
            for system in systems:
                result[system + "_worker"] = worker(system, sage_python, args.reps)
        if args.stage in ("all", "runners"):
            result.update(runners(args.reps, systems))
    if args.stage in ("all", "lean"):
        result.update(lean(args.lean_dir.resolve(), args.reps))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
