#!/usr/bin/env python3
"""Numerical cross-check of the 72 FriCAS inverse-composition rules, independent of Lean.

  extract_fricas_elemntry.py --spad-path .../elemntry.spad > rules.json
  check_fricas_72.py rules.json

Each rule `outer(inner(y)) -> rhs(y)` is evaluated with mpmath (30 digits, principal
branches) at 16 non-real and 6 real points.  Printed: the source lines of the rules that
fail at some sample, under FriCAS's `acot = pi/2 - atan` and under `acot(y) = atan(1/y)`.
The first list is to be compared with the rows marked Conditional in
docs/FRICAS-ELEMNTRY-AUDIT.md.
"""
import json, re, sys
import mpmath as mp
mp.mp.dps = 30
rules = json.load(open(sys.argv[1]))
outer = {"sin": mp.sin, "cos": mp.cos, "tan": mp.tan, "cot": mp.cot, "sec": mp.sec, "csc": mp.csc,
         "sinh": mp.sinh, "cosh": mp.cosh, "tanh": mp.tanh, "coth": mp.coth, "sech": mp.sech, "csch": mp.csch}
def acot_fricas(z): return mp.pi/2 - mp.atan(z)
inner_dlmf = {"asin": mp.asin, "acos": mp.acos, "atan": mp.atan, "acot": mp.acot, "asec": mp.asec, "acsc": mp.acsc,
         "asinh": mp.asinh, "acosh": mp.acosh, "atanh": mp.atanh, "acoth": mp.acoth, "asech": mp.asech, "acsch": mp.acsch}
pts = [mp.mpc(a, b) for a in (-2.3, -0.4, 0.6, 1.7) for b in (-1.9, -0.3, 0.45, 2.2)]
pts += [mp.mpf(v) for v in (-3, -1.5, -0.5, 0.5, 1.5, 3)]
def rhs(s, y):
    s = s.replace("^", "**").replace("inv ", "1/")
    s = re.sub(r"1/sqrt\(([^()]*)\)", r"1/(sqrt(\1))", s)
    return eval(s, {"sqrt": mp.sqrt, "y": y})
for conv in ("fricas-acot", "dlmf-acot"):
    inner = dict(inner_dlmf)
    if conv == "fricas-acot": inner["acot"] = acot_fricas
    bad = {}
    for r in rules:
        fails = []
        for y in pts:
            try:
                l = outer[r["outer_fn"]](inner[r["inner_fn"]](y)); rr = rhs(r["spad_rhs"], y)
            except ZeroDivisionError: continue
            if abs(l - rr) > mp.mpf(10)**-15 * (1 + abs(l)): fails.append(y)
        if fails: bad[(r["line_no"], r["outer_fn"], r["inner_fn"])] = fails
    print(conv, "rules failing somewhere:", len(bad), "of", len(rules))
    print("  ", sorted(k[0] for k in bad))
    if conv == "fricas-acot":
        offcut = [k for k, f in bad.items() if any(isinstance(y, mp.mpc) for y in f)]
        print("   failing at a non-real sample:", len(offcut), "; only at real samples:", sorted(k[0] for k in bad if k not in offcut))
