#!/usr/bin/env python3
"""Controls for src/casaudit/risch_exp.py: known verdicts, and planted bad certificates."""
import copy
import sys
from pathlib import Path

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from casaudit.risch_exp import P_, decide_rde, x  # noqa: E402

KNOWN = [  # (g', a, expected kind)        integrand a * exp(g)
    (2 * x, 1, "degree"),                  # exp(x^2)
    (1, 1 / x, "simple_pole"),             # exp(x)/x
    (2 * x, x, "solution"),                # x exp(x^2)
    (2 * x, 2 * x**2 + 1, "solution"),     # (2x^2+1) exp(x^2) = (x exp(x^2))'
    (1, (x - 1) / x**2, "solution"),       # (exp(x)/x)'
    (1, 1 / x**2, "degree"),               # exp(x)/x^2
    (-2 * x, x**2, "degree"),              # x^2 exp(-x^2)
    (3 * x**2, x**2, "solution"),          # x^2 exp(x^3)
    (3 * x**2, x, "degree"),               # x exp(x^3)
]
for gp, a, want in KNOWN:
    got = decide_rde(P_(gp), sp.sympify(a))
    assert got.kind == want, (gp, a, got.kind, want)

# planted errors: every mutated certificate must fail its own check
planted = 0
for gp, a, _ in KNOWN:
    cert = decide_rde(P_(gp), sp.sympify(a))
    for name in ("P", "P0", "rho", "ps", "Q", "R", "T", "M", "E"):
        if not hasattr(cert, name):
            continue
        bad = copy.copy(cert)
        setattr(bad, name, getattr(cert, name) + P_(x + 1))
        try:
            bad.check()
        except (AssertionError, sp.PolynomialError):
            planted += 1
        else:
            raise SystemExit(f"mutation of {name} in {cert.kind} certificate was accepted")
print(f"{len(KNOWN)} known verdicts reproduced; {planted} planted certificate errors rejected")
