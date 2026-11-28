"""Rule table for three regions of Maxima 5.50.0's simplifier, checked against the source and the binary.

The table is declarative. This script makes it accountable in four ways:

1. every row's line range must contain its anchor regexes in the installed source;
2. every `cond` it claims to cover is parsed from the source, and the set of leaf
   clauses found must equal the set of clause lines the rows (and the explicit
   not-covered list) declare;
3. with `--verify`, every row is replayed on the live binary under its flag setting
   and the printed result must equal the recorded one; manual quotes are compared
   with `describe(...)`;
4. with `--lean-dir`, every cited theorem must exist in the Lean modules.

It prints the table as JSON (`--json-out`) and renders the audit document
(`--doc-out`), so every count in the document comes from this file.
"""

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

SIMP, RPART = "simp.lisp", "rpart.lisp"
SHA256 = {
    SIMP: "45e8fbce1ca2ac48ec6b42bfd4f148fe8d55888164c0ed461e5c0300862d28c9",
    RPART: "69bd7b86ba1ff17435e9c9b143b9ae7884247b9c30a862ba7f6e19d57ab79c0e",
}

# Manual sentences quoted in the document, checked against describe(<key>, exact).
QUOTES = {
    "logexpand": [
        "If `true`, that is the default value, causes `log(a^b)` to become `b*log(a)`.",
        "If it is set to `all`, `log(a*b)` will also simplify to `log(a)+log(b)`.",
        "(`log(1/b)`, for integer `b`, always simplifies.)",
        "If it is set to `false`, all of these simplifications will be turned off.",
    ],
    "radexpand": [
        "When `radexpand` is `all`, causes nth roots of factors of a product which are powers of n to be pulled outside of the radical.",
        "If `radexpand` is `all` or `assume (x > 0)` has been executed, `sqrt(x^2)` simplifies to `x`.",
        "If `radexpand` is `true` and `domain` is `real` (its default), `sqrt(x^2)` simplifies to `abs(x)`.",
        "If `radexpand` is `false`, or `radexpand` is `true` and `domain` is `complex`, `sqrt(x^2)` is not simplified.",
        "Note that `domain` only matters when `radexpand` is `true`.",
    ],
    "domain": [
        "When `domain` is set to `complex`, `sqrt (x^2)` will remain `sqrt (x^2)` instead of returning `abs(x)`.",
    ],
    "lognegint": [
        "If `true` implements the rule `log(-n) -> log(n)+%i*%pi` for `n` a positive integer.",
    ],
    "m1pbranch": ["`m1pbranch` is the principal branch for `-1` to a power."],
    "ratsimpexpons": [
        "When `ratsimpexpons` is `true`, `ratsimp` is applied to the exponents of expressions during simplification.",
    ],
    "carg": [
        "The complex argument is an angle `theta` in `(-%pi, %pi]` such that `r exp (theta %i) = <z>` where `r` is the magnitude of <z>.",
    ],
    "polarform": [
        "Returns an expression `r %e^(%i theta)` equivalent to <expr>, such that `r` and `theta` are purely real.",
    ],
}

S, C, DOC, MIX = "Sound", "Conditional", "Documented", "Sound / Conditional"
SILENT = "Conditional (manual silent)"
AGAINST = "Conditional (against manual)"
NA = "-"

RULES = []


def rule(id, region, file, lines, clause_lines, kind, pattern, guard, rhs, anchors,
         replay=(), P=NA, D=NA, R=NA, locus="", patch="", thms=(), finding="", note=""):
    RULES.append(dict(
        id=id, region=region, file=file, lines=list(lines), clause_lines=list(clause_lines),
        kind=kind, pattern=pattern, guard=guard, rhs=rhs, anchors=list(anchors),
        replay=[list(r) for r in replay], verdict=dict(P=P, D=D, R=R), locus=locus,
        patch=patch, theorems=list(thms), finding=finding, note=note))


F, FC = "logexpand:false", "logexpand:false, domain:complex"

# ---------------------------------------------------------------- def-simplifier log
rule("L01", "log", SIMP, (1189, 1189), [1189], "rewrite", "log(1)", "none", "0",
     [r"\(\(onep1 y\) \(addk -1 y\)\)"], [("", "log(1)", "0")],
     S, S, S, "all", "keep", ["log_one_rule"])
rule("L02", "log", SIMP, (1190, 1194), [1190], "error", "log(0)", "none",
     "error `log: encountered log(0).`", [r"\(\(zerop1 y\)", r"encountered log\(0\)"],
     [("", "errcatch(log(0))", "[]")])
rule("L03", "log", SIMP, (1196, 1196), [1196], "numeric", "log(<float>)", "none",
     "float value", [r"\(\(flonum-eval \(mop form\) y\)\)"],
     [("", "log(2.0)", "0.6931471805599453")])
rule("L04", "log", SIMP, (1198, 1199), [1198], "numeric", "log(<bigfloat>)", "none",
     "bigfloat value", [r"big-float-eval \(mop form\) y"])
rule("L05", "log", SIMP, (1200, 1200), [1200], "rewrite", "log(%e)", "none", "1",
     [r"\(\(eq y '\$%e\) 1\)"], [("", "log(%e)", "1")], S, S, S, "all", "keep", ["log_e_rule"])
L6 = dict(
    locus="P: `-%pi < imagpart(a*log(x)) <= %pi`. R: `x > 0`, or `x < 0` and `-1 < a <= 1`",
    patch="fire only on the third disjunct (`csign(x) = pos`, `a` real); for a real `x` of unknown sign require `-1 < a <= 1`",
    thms=["log_cpow_iff", "log_cpow_neg_real_iff", "log_rpow_pos_rule", "log_sq_neg_two_witness"])
rule("L06a", "log", SIMP, (1202, 1208), [1202], "rewrite", "log(x^a)",
     "`logexpand # false` and `domain = real`", "a*log(x)",
     [r"\(and \$logexpand \(eq \$domain '\$real\)\)", r"\(mul \(caddr y\) \(take '\(%log\) \(cadr y\)\)\)"],
     [("", "log(x^a)", "a*log(x)"), ("", "log(x^2)", "2*log(x)"),
      ("declare(z,complex)", "log(z^2)", "2*log(z)"), (F, "log(x^a)", "log(x^a)"),
      ("domain:complex", "log(x^a)", "log(x^a)")],
     C, DOC, C, **L6)
rule("L06b", "log", SIMP, (1202, 1208), [1202], "rewrite", "log(x^a)",
     "`logexpand` is `all` or `super` (any `domain`)", "a*log(x)",
     [r"\(member \$logexpand '\(\$all \$super\)\)"],
     [("logexpand:all, domain:complex", "log(x^a)", "a*log(x)")], C, DOC, C, **L6)
rule("L06c", "log", SIMP, (1202, 1208), [1202], "rewrite", "log(x^a)",
     "`csign(x) = pos` and `csign(a)` not `complex`/`imaginary` (no flag)", "a*log(x)",
     [r"\(eq \(\$csign \(cadr y\)\) '\$pos\)"],
     [(FC + ", assume(q>0)", "log(q^a)", "a*log(q)"),
      (FC + ", assume(q>0), declare(z,complex)", "log(q^z)", "log(q^z)")],
     S, S, S, "all `x > 0`, real `a`", "keep", ["log_rpow_pos_rule"],
     note="fires under `logexpand:false`")
L7ANCH = [r"\(maxima-integerp \(inv \(caddr y\)\)\)", r"\(eql -1 \(cadr \(caddr y\)\)\)"]
rule("L07a", "log", SIMP, (1209, 1215), [1209], "rewrite", "log(z^(1/n)), literal n >= 2",
     "none (no flag, no sign query)", "log(z)/n", L7ANCH,
     [(FC, "log(x^(1/3))", "log(x)/3"), (FC + ", declare(z,complex)", "log(sqrt(z))", "log(z)/2"),
      (F, "[log((-8)^(1/3)), subst(x=-8, log(x^(1/3)))]", "[log(-2),log(-8)/3]")],
     S, S, MIX,
     "P: all `z # 0`. R, `domain:real`, odd `n` (real odd root): `x > 0`",
     "under `domain:real` with odd `n`, require `csign(z) = pos`",
     ["log_cpow_inv_nat_rule", "log_realOddRoot_iff", "log_realOddRoot_neg_eight_witness"],
     "F12 clause", "fires under `logexpand:false`; R is Sound for even `n`")
rule("L07b", "log", SIMP, (1209, 1215), [1209], "rewrite", "log(z^(-1/n)), literal n >= 2",
     "none", "-log(z)/n", L7ANCH, [(FC, "log(x^(-1/2))", "-(log(x)/2)")],
     S, S, MIX, "P: all `z # 0`. R, `domain:real`, odd `n`: `x > 0`",
     "as L07a", ["log_cpow_neg_inv_nat_rule", "log_realOddRoot_iff"], "F12 clause",
     "fires under `logexpand:false`")
rule("L07c", "log", SIMP, (1209, 1215), [1209], "rewrite", "log(1/z)", "none", "-log(z)", L7ANCH,
     [(FC + ", declare(z,complex)", "log(1/z)", "-log(z)"),
      (FC + ", assume(x<0)", "log(1/x)+log(x)", "0")],
     C, AGAINST, C, "P: `carg(z) # %pi`. R: `x > 0`",
     "exclude exponent `-1` unless `csign(z)` is `pos` or `z` is known non-real",
     ["Loci.f12_log_inv_locus", "log_inv_real_iff", "log_cpow_inv_int_iff"], "F12")
rule("L07d", "log", SIMP, (1209, 1215), [1209], "rewrite", "log(z^(1/k)), k declared integer",
     "`maxima-integerp(1/exponent)`", "log(z)/k", L7ANCH,
     [(F + ", declare(k,integer)", "log(x^(1/k))", "log(x)/k")],
     C, AGAINST, C, "`k # -1` or `carg(z) # %pi` (for `k # 0`)",
     "as L07c: exclude `k = -1`", ["log_cpow_inv_int_iff"], "F12 clause")
L8ANCH = [r"\(eq \(cadr y\) '\$%e\)", r"\(\$csign \(mul '\$%i \(caddr y\)\)\)"]
rule("L08a", "log", SIMP, (1216, 1222), [1216], "rewrite", "log(%e^x)",
     "`csign(x)` not `complex`/`imaginary`", "x", L8ANCH,
     [(FC, "log(%e^x)", "x"), (FC + ", declare(z,complex)", "log(%e^z)", "log(%e^z)")],
     S, S, S, "all real `x`", "keep", ["log_exp_real_rule", "log_exp_iff"],
     note="fires under `logexpand:false`")
rule("L08b", "log", SIMP, (1216, 1222), [1216], "rewrite", "log(%e^(%i*y))",
     "`csign(%i*x)` not `complex`/`imaginary` (the exponent is imaginary)", "%i*y", L8ANCH,
     [(FC, "log(%e^(%i*x))", "%i*x"), (FC, "log(exp(4*%i))", "4*%i"),
      (FC, "carg(exp(4*%i))", "4-2*%pi"),
      (FC + ", declare(w,imaginary)", "log(%e^w)", "w")],
     C, AGAINST, C, "`-%pi < y <= %pi`",
     "delete the second disjunct (1219-1220), or return `%i*(y - 2*%pi*ceiling((y-%pi)/(2*%pi)))`, which is what `carg` computes",
     ["log_exp_I_mul_iff", "log_exp_four_I_witness", "log_exp_four_I_value"], "NEW (N1)")
rule("L09", "log", SIMP, (1223, 1223), [1223], "noop", "log(z^a), otherwise", "-", "unchanged",
     [r"\(t \(give-up\)\)"], [(FC, "log(x^(2/3))", "log(x^(2/3))")])
rule("L10", "log", SIMP, (1226, 1227), [1226], "rewrite", "log(1/d), integer d >= 2", "none",
     "-log(d)", [r"\(\(eql \(cadr y\) 1\)", r"\(mul -1 \(take '\(%log\) \(caddr y\)\)\)"],
     [(F, "log(1/3)", "-log(3)")], S, S, S, "all", "keep", ["log_inv_nat_rule"])
rule("L11", "log", SIMP, (1228, 1229), [1228], "rewrite", "log(n/d)", "`logexpand = super`",
     "log(n)-log(d)", [r"\(\(eq \$logexpand '\$super\)"],
     [("logexpand:super", "log(-2/3)", "log(-2)-log(3)"), ("logexpand:all", "log(2/3)", "log(2/3)")],
     S, S, S, "all (`d > 0`)", "keep", ["log_rat_rule"])
rule("L12", "log", SIMP, (1230, 1230), [1230], "noop", "log(n/d), otherwise", "-", "unchanged",
     [r"\(t \(give-up\)\)"], [("", "log(2/3)", "log(2/3)")])
rule("L13", "log", SIMP, (1231, 1236), [1231], "rewrite", "log(x*y)",
     "`logexpand` is `all` or `super`", "log(x)+log(y)",
     [r"\(mtimesp y\)", r"\(return \(addn b t\)\)"],
     [("logexpand:all", "log(x*y)", "log(y)+log(x)"), ("logexpand:all", "log(-x)", "log(x)+log(-1)"),
      ("", "log(x*y)", "log(x*y)")],
     C, DOC, C, "P: `-%pi < carg(x)+carg(y) <= %pi`. R: `x > 0` or `y > 0`",
     "pull out only factors with `csign = pos`",
     ["log_mul_rule_iff", "log_mul_real_iff", "log_mul_neg_witness"])
rule("L14", "log", SIMP, (1237, 1241), [1237], "rewrite", "log(product(f(i), i, a, b))",
     "`logexpand` is `all` or `super`", "sum(log(f(i)), i, a, b)",
     [r"'\(%product \$product\)", r"\(\(%log\) ,\(cadr y\)\)"],
     [("logexpand:all", "log('product(f(i),i,1,m))", "'sum(log(f(i)),i,1,m)")],
     C, DOC, C, "`-%pi < sum(carg(f(i))) <= %pi`", "as L13", ["log_prod_iff"])
rule("L15", "log", SIMP, (1242, 1245), [1242], "rewrite", "log(-n), n a positive integer",
     "`lognegint`", "log(n)+%i*%pi", [r"\(and \$lognegint", r"\(mul '\$%i '\$%pi\)"],
     [("lognegint:true", "log(-3)", "log(3)+%i*%pi"), ("", "log(-3)", "log(-3)")],
     S, S, S, "all", "keep", ["log_neg_pos_rule"])
rule("L16", "log", SIMP, (1246, 1246), [1246], "numeric", "log(<taylor series>)", "none",
     "taylor series", [r"\(\(taylorize \(mop form\) \(second form\)\)\)"])
rule("L17", "log", SIMP, (1247, 1247), [1247], "noop", "otherwise", "-", "unchanged",
     [r"\(t \(give-up\)\)\)\)"], [("", "log(x)", "log(x)")])

# ---------------------------------------------------------------- simpexpt: abs base
MABS = [r"\(eq \(caar gr\) 'mabs\)", r"apparently-real-to-judge-by-\$csign-p \(cadr gr\)"]
rule("A01a", "power.cont", SIMP, (2117, 2122), [2117], "rewrite",
     "abs(x)^n, n even integer, even-numerator rational, or declared even",
     "`domain = real` and `csign(x)` not `complex`/`imaginary`", "x^n",
     MABS + [r"\(or \(evnump pot\)"],
     [("", "abs(x)^2", "x^2"), ("", "abs(x)^(2/3)", "x^(2/3)"),
      ("declare(z,complex)", "abs(z)^2", "abs(z)^2")],
     MIX, S, S,
     "R: all real `x` (for `n = p/q` the power is the real odd root). P, `n = 2/3` read as a principal power: `x >= 0`",
     "keep", ["abs_pow_even_rule", "abs_realOddPow_two_thirds_rule", "abs_cpow_two_thirds_iff"])
rule("A01b", "power.cont", SIMP, (2117, 2122), [2117], "rewrite", "abs(x)^n, n as in A01a",
     "`domain = complex` and `csign(x)` real", "x^n", MABS,
     [("domain:complex", "abs(x)^2", "x^2"), ("domain:complex", "abs(x)^(2/3)", "x^(2/3)"),
      ("domain:complex", "[abs(-8)^(2/3), subst(x=-8, abs(x)^(2/3))]", "[4,4*(-1)^(2/3)]")],
     MIX, SILENT, MIX, "integer `n`: all real `x`. `n = 2/3` (principal power): `x >= 0`",
     "under `domain:complex` require an integer exponent",
     ["abs_pow_even_rule", "abs_cpow_two_thirds_iff", "abs_cpow_two_thirds_neg_eight_witness"],
     "F25 (simp.lisp half)")
rule("A02", "power.cont", SIMP, (2123, 2134), [2123], "rewrite", "abs(x)^(2n+1), n # -1",
     "as A01a or A01b", "x^(2n)*abs(x)", MABS + [r"\(oddp pot\)"],
     [("", "abs(x)^3", "x^2*abs(x)"), ("", "abs(x)^(-3)", "1/(x^2*abs(x))"),
      ("", "abs(x)^(-1)", "1/abs(x)")],
     S, S, S, "all real `x`", "keep", ["abs_pow_odd_rule"])

# ---------------------------------------------------------------- simpexpt: products
rule("O01", "power.opp", SIMP, (2191, 2191), [2191], "dispatch", "(z^a)^b", "-", "go to block e1",
     [r"\(cond \(\(eq \(caar gr\) 'mexpt\) \(go e1\)\)"])
rule("O02", "power.opp", SIMP, (2192, 2194), [2192], "rewrite", "(n/d)^b, n/d a rational number",
     "none", "n^b*d^(-b)", [r"\(\(eq \(caar gr\) 'rat\)", r"\(power \(caddr gr\) \(mul2 -1 pot\)\)"],
     [("", "(-2/3)^b", "(-2)^b/3^b")], S, S, S, "all (`d > 0`)", "keep", ["rat_cpow_rule"])
rule("O03", "power.opp", SIMP, (2195, 2195), [2195], "noop", "base not a product", "-",
     "unchanged", [r"\(\(not \(eq \(caar gr\) 'mtimes\)\) \(go up\)\)"])
OEXP = [r"\(\(or \(eq \$radexpand '\$all\) \(and \$radexpand \(simplexpon pot\)\)\)"]
MULTH = ["mul_cpow_iff", "mul_cpow_real_iff", "mul_sqrt_neg_witness"]
rule("O04a", "power.opp", SIMP, (2196, 2198), [2196], "rewrite", "(x*y)^b",
     "`radexpand = all`", "x^b*y^b", OEXP,
     [("radexpand:all", "(x*y)^b", "x^b*y^b"), ("radexpand:all", "sqrt(x*y)", "sqrt(x)*sqrt(y)"),
      ("", "(x*y)^b", "(x*y)^b")],
     C, DOC, C,
     "P: `-%pi < carg(x)+carg(y) <= %pi` or `b` an integer. R: `x > 0` or `y > 0` or `b` an integer",
     "none inside `radexpand:all`; the sign loop at 2212-2243 is the sound version", MULTH)
rule("O04b", "power.opp", SIMP, (2196, 2198), [2196], "rewrite", "(x*y)^n",
     "`radexpand # false` and `n` an integer", "x^n*y^n", OEXP,
     [("declare(k,integer)", "(x*y)^k", "x^k*y^k"),
      ("domain:complex, declare(z,complex)", "(z*y)^3", "y^3*z^3")],
     S, S, S, "all", "keep", ["mul_cpow_int_rule"])
rule("O04c", "power.opp", SIMP, (2196, 2198), [2196], "rewrite", "(x*y)^(p/q), q odd",
     "`radexpand # false` and `domain = real`", "x^(p/q)*y^(p/q)",
     OEXP,
     [("", "(x*y)^(1/3)", "x^(1/3)*y^(1/3)"), ("domain:complex", "(x*y)^(1/3)", "(x*y)^(1/3)"),
      ("", "(%i*x)^(1/3)", "(-1)^(1/6)*x^(1/3)")],
     C, SILENT, S,
     "P: as O04a. R (real odd root, real factors): all",
     "keep for real factors; a non-real factor such as `%i` has no real odd root", MULTH + ["realOddRoot_mul_rule"],
     note="R theorem is stated for exponent 1/3")
OM1 = [r"\(equal -1 \(\$num gr\)\)", r"\(and \(eq \$domain '\$real\) \$radexpand\)"]
rule("O05a", "power.opp", SIMP, (2199, 2210), [2199], "rewrite", "(-1/x)^b",
     "`domain = real`, `radexpand # false`, `csign(-1/x)` real, `csign(x) = neg`", "1/(-x)^b",
     OM1 + [r"\(return \(inv \(power \(neg w\) pot\)\)\)"],
     [("assume(n1<0)", "(-1/n1)^b", "1/(-n1)^b")], S, S, S, "all `x < 0`", "keep",
     ["neg_inv_cpow_neg_rule"])
rule("O05b", "power.opp", SIMP, (2199, 2210), [2199], "rewrite", "(-1/x)^b",
     "as O05a but `csign(x)` not `neg`", "(-1)^b/x^b", OM1 + [r"\(return \(div \(power -1 pot\)"],
     [("", "(-1/x)^b", "(-1)^b/x^b"), ("radexpand:false", "(-1/x)^b", "(-(1/x))^b"),
      ("declare(z,complex)", "(-1/z)^b", "(-(1/z))^b")],
     S, S, S, "all real `x # 0`", "keep", ["neg_inv_cpow_rule"])
rule("O06", "power.opp", SIMP, (2211, 2211), [2211], "noop", "(x*y)^b otherwise",
     "`domain = complex` or `radexpand = false`", "unchanged",
     [r"\(\(or \(eq \$domain '\$complex\) \(not \$radexpand\)\) \(go up\)\)"],
     [("domain:complex, assume(q>0)", "(q*x)^b", "(q*x)^b")])
rule("O07", "power.opp-loop", SIMP, (2229, 2242), [2235, 2240], "rewrite",
     "(p*x)^b, `csign(p)` in `pos`, `pz`, `zero`", "`domain = real` and `radexpand = true`",
     "p^b*x^b", [r"\(setq z \(\$csign \(car l\)\)\)", r"\(simplifya \(list '\(mexpt\) w pot\) t\)"],
     [("assume(q>0)", "(q*x)^b", "q^b*x^b"), ("", "(2*x)^b", "2^b*x^b")],
     S, S, S, "all `p > 0`, complex `x`", "keep", ["pos_mul_cpow_rule"])
rule("O08", "power.opp-loop", SIMP, (2229, 2242), [2232, 2240], "rewrite",
     "(n*x)^b, `csign(n)` in `neg`, `nz`", "as O07", "(-n)^b*(-x)^b",
     [r"\(setq rad \(cons -1 rad\)\)", r"\(mult -1 \(car l\)\)"],
     [("assume(n1<0)", "(n1*x)^b", "(-n1)^b*(-x)^b"), ("", "(-2*x)^b", "2^b*(-x)^b"),
      ("", "sqrt(-x)", "sqrt(-x)")],
     S, S, S, "all `n < 0`, complex `x`", "keep", ["neg_mul_cpow_rule"])
rule("O09", "power.opp-loop", SIMP, (2235, 2239), [2236, 2237, 2238], "noop",
     "factor equal to 1, factor equal to the whole base, factor of unknown sign", "-",
     "stays under the power", [r"\(\(onep1 w\)\)", r"\(\(alike1 w gr\)", r"\(\(member z '\(\$pn \$pnz\)\)"])
rule("O10", "power.start", SIMP, (2248, 2249), [2248], "noop", "no factors left", "-", "return",
     [r"\(cond \(\(null \(setq gr \(cdr gr\)\)\)"])
rule("O11", "power.start", SIMP, (2250, 2251), [2250], "rewrite", "(x^c*y)^b, the factor x^c",
     "the O04 guard that entered the block", "x^(c*b)",
     [r"\(setq y \(power \(cadar gr\) \(mult \(caddar gr\) pot\)\)\)"],
     [("radexpand:all", "(x^c*y)^b", "x^(b*c)*y^b"), ("declare(k,integer)", "(x^c*y)^k", "x^(c*k)*y^k")],
     MIX, DOC, MIX, "integer `b`: all. Otherwise as E01 and E03",
     "as E01",
     ["cpow_cpow_int_rule", "cube_cpow_real_iff", "realOddRoot_cube_rule"])
rule("O12", "power.start", SIMP, (2252, 2253), [2252], "rewrite", "(%i*y)^b, the factor %i",
     "the O04 guard", "(-1)^(b/2)", [r"\(setq y \(%itopot pot\)\)"],
     [("radexpand:all", "(%i*x)^b", "(-1)^(b/2)*x^b")], S, S, S, "all `b`", "keep",
     ["I_cpow_rule"], note="the split of `%i` from `x` is O04")
rule("O13", "power.start", SIMP, (2254, 2255), [2254], "dispatch", "numeric factor", "-",
     "number^b, re-simplified", [r"\(setq y \(list '\(mexpt\) \(car gr\) pot\)\)"])
rule("O14", "power.start", SIMP, (2256, 2256), [2256], "dispatch", "any other factor", "-",
     "factor^b; the rewrite is O04", [r"\(t \(setq y \(list '\(mexpt simp\) \(car gr\) pot\)\)\)"])

# ---------------------------------------------------------------- simpexpt: block e1
E1 = [r"\(cond \(\(or \(eq \$radexpand '\$all\)"]
INVTH = ["inv_cpow_iff", "inv_cpow_real_iff", "inv_sqrt_neg_one_witness"]
rule("E01", "power.e1", SIMP, (2349, 2349), [2349], "rewrite", "(z^a)^b", "`radexpand = all`",
     "z^(a*b)", E1,
     [("radexpand:all", "(x^a)^b", "x^(a*b)"), ("radexpand:all", "sqrt(x^2)", "x"),
      ("", "(x^a)^b", "(x^a)^b")],
     C, DOC, C,
     "sufficient: `-%pi < imagpart(a*log(z)) <= %pi` (Mathlib `Complex.cpow_mul`). Exact for `sqrt(z^2) = z`: `realpart(z) > 0`, or `realpart(z) = 0` and `imagpart(z) >= 0`. Exact for `(x^3)^b`, real `x # 0`: `x > 0` or `b` an integer",
     "none inside `radexpand:all`", ["sqrt_sq_iff", "cube_cpow_real_iff", "cube_sqrt_neg_two_witness"])
rule("E02", "power.e1", SIMP, (2351, 2351), [2351], "rewrite", "(z^a)^n, n an integer",
     "`simplexpon(b)`, integer case (no flag)", "z^(a*n)", [r"\(simplexpon pot\)"],
     [("declare(k,integer), domain:complex, radexpand:false", "(x^a)^k", "x^(a*k)"),
      ("", "(x^a)^3", "x^(3*a)")],
     S, S, S, "all", "keep", ["cpow_cpow_int_rule"])
rule("E03", "power.e1", SIMP, (2351, 2351), [2351], "rewrite", "(z^a)^(p/q), q odd",
     "`simplexpon(b)`, rational case: `domain = real` (radexpand not consulted)", "z^(a*p/q)",
     [r"\(simplexpon pot\)"],
     [("", "(x^a)^(1/3)", "x^(a/3)"), ("", "(x^3)^(1/3)", "x"),
      ("radexpand:false", "(x^a)^(1/3)", "x^(a/3)"),
      ("domain:complex", "(x^a)^(1/3)", "(x^a)^(1/3)"),
      ("", "[((-4)^(3/2))^(1/3), subst(x=-4, (x^(3/2))^(1/3))]", "[-(2*(-1)^(1/6)),2*%i]")],
     C, SILENT, MIX,
     "P, `(x^3)^(1/3) = x`: `x >= 0`. R (real odd root): all real `x` when `x^a` is real",
     "require `x^a` real (`a` an integer or `csign(x) = pos`)",
     ["cube_cpow_real_iff", "realOddRoot_cube_rule"],
     note="when `x^a` is not real the rewrite disagrees with the binary's own ground value (last replay); no theorem, see scope")
rule("E04", "power.e1", SIMP, (2352, 2359), [2352], "rewrite", "(z^a)^b",
     "`domain = complex`, `csign(a)` real, `csign(z)` in `pos`, `pz`, `zero`", "z^(a*b)",
     [r"\(and \(eq \$domain '\$complex\)", r"\(member \(base-csign\) '\(\$pos \$pz \$zero\)\)"],
     [("domain:complex, assume(q>0)", "(q^a)^b", "q^(a*b)"),
      ("domain:complex, assume(q>0), declare(z,complex)", "(q^z)^b", "(q^z)^b")],
     S, S, S, "all `z > 0`, real `a`", "keep", ["cpow_cpow_pos_base_rule"],
     note="theorem is for `z > 0`; `z = 0` is not proved")
rule("E05", "power.e1", SIMP, (2352, 2359), [2352], "rewrite", "(z^a)^b, numeric a with abs(a) < 1",
     "`domain = complex`, `csign(a)` real, `sign(1 - abs(a)) = pos`", "z^(a*b)",
     [r"\(eq \(\$sign \(sub 1 \(take '\(mabs\) \(caddr gr\)\)\)\)"],
     [("domain:complex, declare(z,complex)", "(z^(1/2))^b", "z^(b/2)"),
      ("domain:complex, declare(z,complex)", "(z^(2/3))^b", "z^((2*b)/3)"),
      ("domain:complex", "(x^3)^b", "(x^3)^b")],
     S, S, S, "all complex `z`", "keep", ["cpow_cpow_small_exponent_rule"])
rule("E06", "power.e1", SIMP, (2360, 2361), [2360], "rewrite", "(z^a)^b",
     "`domain = real` and `csign(z)` in `pos`, `pz`, `zero` (`a` and `radexpand` not examined)",
     "z^(a*b)", [r"\(and \(eq \$domain '\$real\)\n\s+\(member \(base-csign\) '\(\$pos \$pz \$zero\)\)\)"],
     [("assume(q>0)", "(q^a)^b", "q^(a*b)"), ("assume(q>0)", "(q^(%i*y))^b", "q^(%i*b*y)"),
      ("", "sqrt(exp(4*%i))", "%e^(2*%i)"), ("radexpand:false", "sqrt(exp(4*%i))", "%e^(2*%i)"),
      ("domain:complex", "sqrt(exp(4*%i))", "sqrt(%e^(4*%i))")],
     MIX, SILENT, MIX,
     "real `a`: all `z > 0`. `sqrt(%e^(%i*y)) = %e^(%i*y/2)`: `cos(y/2) > 0`, or `cos(y/2) = 0` and `sin(y/2) >= 0`",
     "add the `csign(a)` real test that the `domain:complex` disjunct (2353) already has",
     ["cpow_cpow_pos_base_rule", "sqrt_exp_I_iff", "sqrt_exp_four_I_witness"], "NEW (N3)")
rule("E07", "power.e1", SIMP, (2363, 2367), [2363], "rewrite", "(1/z)^b",
     "`radexpand # false` and `domain = real`", "1/z^b",
     [r"\(and \(eql \(caddr gr\) -1\)", r"\(or \(and \$radexpand\n\s+\(eq \$domain '\$real\)\)"],
     [("", "(1/x)^b", "1/x^b"), ("", "sqrt(1/x)", "1/sqrt(x)"),
      ("radexpand:false", "(1/x)^b", "(1/x)^b"), ("domain:complex", "(1/x)^b", "(1/x)^b")],
     C, SILENT, C, "P: `carg(z) # %pi` or `b` an integer. R: `x > 0` or `b` an integer",
     "require `csign(z) = pos` (then E06 already applies)",
     INVTH + ["Loci.f04_sqrt_inv_locus"], "F04")
rule("E08", "power.e1", SIMP, (2363, 2367), [2363], "rewrite", "(1/c)^b, c a non-real constant",
     "`csign(c) = complex` and `constantp(c)`", "1/c^b",
     [r"\(and \(eq \(base-csign\) '\$complex\)\n\s+\(\$constantp \(cadr gr\)\)\)"],
     [("domain:complex", "((1+%i)^(-1))^b", "1/(%i+1)^b")],
     S, S, S, "all `c` off the negative real axis", "keep", ["inv_cpow_iff"])
rule("E09", "power.e1", SIMP, (2368, 2374), [2373], "rewrite", "(1/z)^b",
     "`ratsimpexpons` (any `domain`, any `radexpand`)", "1/z^b",
     [r"\(and \$ratsimpexpons\n\s+\(equal \(caddr gr\) -1\)\)", r"This is in general wrong"],
     [("radexpand:false, ratsimpexpons:true", "(1/x)^b", "1/x^b"),
      ("domain:complex, radexpand:false, ratsimpexpons:true, declare(z,complex)", "sqrt(1/z)", "1/sqrt(z)")],
     C, SILENT, C, "as E07", "as E07", INVTH, "F04 clause",
     "the source comment at 2368 says the rule is wrong in general")
rule("E10", "power.e1", SIMP, (2375, 2377), [2375], "rewrite",
     "(z^a)^b, a an odd integer or odd-numerator rational", "`radexpand # false` and `domain = real`",
     "z^(a*b)", [r"\(and \$radexpand\n\s+\(eq \$domain '\$real\)\n\s+\(odnump \(caddr gr\)\)\)"],
     [("", "(x^3)^b", "x^(3*b)"), ("", "sqrt(x^3)", "x^(3/2)"), ("", "(x^(1/2))^b", "x^(b/2)"),
      ("radexpand:false", "(x^3)^b", "(x^3)^b")],
     MIX, SILENT, MIX,
     "`a = 3`, real `x # 0`: `x > 0` or `b` an integer. Numeric `a` with `abs(a) < 1`, such as `1/2`: all",
     "require `csign(z)` in `pos`, `pz` (E06), or `abs(a) < 1` with a principal root (E05)",
     ["cube_cpow_real_iff", "cube_sqrt_neg_two_witness", "cpow_cpow_small_exponent_rule"],
     "TRIAGE: 91 rows")
rule("E11", "power.e1", SIMP, (2381, 2388), [2381], "rewrite",
     "(x^a)^b, a an even integer or even-numerator rational",
     "`domain = real`, `radexpand # false`, base free of `%i`, `csign(x)` real", "abs(x)^(a*b)",
     [r"\(evnump \(caddr gr\)\)", r"gr \(radmabs \(cadr gr\)\)"],
     [("", "(x^2)^b", "abs(x)^(2*b)"), ("", "sqrt(x^2)", "abs(x)"),
      ("declare(z,complex)", "sqrt(z^2)", "sqrt(z^2)"), ("domain:complex", "sqrt(x^2)", "sqrt(x^2)")],
     S, DOC, S, "all real `x`; for complex `z`, `sqrt(z^2) = abs(z)` exactly when `imagpart(z) = 0`",
     "keep", ["sq_cpow_abs_rule", "sqrt_sq_eq_norm_iff", "sqrt_sq_I_witness"],
     note="theorems are for `a = 2`")
rule("E12", "power.e1", SIMP, (2389, 2394), [2389], "rewrite", "(z^(-a))^b",
     "`radexpand # false` and `domain = real`", "1/(z^a)^b",
     [r"\(mminusp \(caddr gr\)\)", r"gr \(power \(cadr gr\) \(neg \(caddr gr\)\)\)"],
     [("", "(x^(-a))^b", "1/(x^a)^b")],
     C, SILENT, C, "`carg(z^a) # %pi` or `b` an integer", "require `csign(z^a)` in `pos`, `pz`",
     ["neg_exponent_cpow_iff"], "F04 clause")
rule("E13", "power.e1", SIMP, (2395, 2395), [2395], "noop", "(z^a)^b otherwise", "-", "unchanged",
     [r"\(t \(go up\)\)\)\)\)"], [("domain:complex", "(x^a)^b", "(x^a)^b")])

# ---------------------------------------------------------------- rpart: carg, cabs
DZ = "declare(z,complex)"
DZW = "declare(z,complex,w,complex)"
rule("C01", "rpart.carg", RPART, (130, 131), [130], "rewrite", "carg(%i)", "none", "%pi/2",
     [r"\(cond \(\(eq z '\$%i\)"], [("", "carg(%i)", "%pi/2")], S, S, S, "all", "keep", ["carg_I_rule"])
rule("C02", "rpart.carg", RPART, (132, 133), [132], "dispatch", "carg(z), `csign(z)` complex or imaginary",
     "-", "absarg", [r"\(member \(setq sgn \(\$csign z\)\) '\(\$complex \$imaginary\)\)"])
rule("C03", "rpart.carg", RPART, (134, 135), [134], "rewrite", "carg(x)", "`csign(x)` in `pos`, `pz`, `zero`",
     "0", [r"\(\(member sgn '\(\$pos \$pz \$zero\)\)"],
     [("assume(p1>0)", "carg(p1)", "0"), ("", "carg(0)", "0")], S, S, S, "all `x >= 0`", "keep",
     ["carg_nonneg_rule"])
rule("C04", "rpart.carg", RPART, (136, 137), [136], "rewrite", "carg(x)", "`csign(x) = neg`", "%pi",
     [r"\(\(eq sgn '\$neg\)"], [("assume(n1<0)", "carg(n1)", "%pi")], S, S, S, "all `x < 0`",
     "keep", ["carg_neg_rule"])
rule("C05", "rpart.carg", RPART, (138, 139), [138], "dispatch", "carg(x), sign unknown", "-", "absarg",
     [r"\(\(eq sgn '\$pnz\)"], [("", "carg(x)", "atan2(0,x)")])
rule("C06", "rpart.carg", RPART, (140, 141), [140], "noop", "otherwise (`nz`, `pn`)", "-", "unchanged",
     [r"\(give-up\)\)\)\)\)\)"])
rule("B01", "rpart.cabs", RPART, (107, 108), [107], "rewrite", "cabs(abs(z))", "none", "cabs(z)",
     [r"\(ftake '%cabs \(cadr z\)\)"], [(DZ, "cabs(abs(z))", "abs(z)")], S, S, S, "all", "keep",
     ["cabs_abs_rule"])
rule("B02", "rpart.cabs", RPART, (110, 111), [110], "dispatch", "cabs(z), complex or imaginary", "-",
     "absarg", [r"\(cond \(\(member sgn '\(\$complex \$imaginary\)\)"])
rule("B03", "rpart.cabs", RPART, (112, 113), [112], "rewrite", "cabs(x)", "`csign(x) = zero`", "0",
     [r"\(\(eq sgn '\$zero\)"], [], S, S, S, "all", "keep", ["cabs_nonneg_rule"])
rule("B04", "rpart.cabs", RPART, (114, 115), [114], "rewrite", "cabs(x)", "`csign(x)` in `pos`, `pz`", "x",
     [r"\(\(member sgn '\(\$pos \$pz\)\)"], [("assume(p1>0)", "cabs(p1)", "p1")], S, S, S,
     "all `x >= 0`", "keep", ["cabs_nonneg_rule"])
rule("B05", "rpart.cabs", RPART, (116, 117), [116], "rewrite", "cabs(x)", "`csign(x) = neg`", "-x",
     [r"\(mul -1 z\)"], [("assume(n1<0)", "cabs(n1)", "-n1")], S, S, S, "all `x < 0`", "keep",
     ["cabs_neg_rule"])
rule("B06", "rpart.cabs", RPART, (118, 119), [118], "dispatch", "cabs(x) otherwise", "-", "absarg",
     [r"\(cabs z\)\)\)\)\)\)"], [("", "cabs(x)", "abs(x)")])

# ---------------------------------------------------------------- rpart: absarg
rule("R01", "rpart.absarg", RPART, (674, 675), [674], "rewrite", "absarg(%i)", "none", "(1, %pi/2)",
     [r"\(cons 1 \(simplify '\(\(mtimes\) \(\(rat simp\) 1 2\) \$%pi\)\)\)\)"],
     [("", "cabs(%i)", "1")], S, S, S, "all", "keep", ["carg_I_rule"])
rule("R02", "rpart.absarg", RPART, (676, 677), [676], "rewrite", "absarg(n), a Lisp number", "none",
     "(abs(n), 0 or %pi)", [r"\(cons \(abs l\) \(argnum l\)\)"],
     [("", "polarform(-3)", "3*%e^(%i*%pi)")], S, S, S, "all", "keep",
     ["carg_nonneg_rule", "carg_neg_rule", "cabs_neg_rule"])
rule("R03", "rpart.absarg", RPART, (678, 678), [678], "rewrite", "absarg(%e), absarg(%pi)", "none",
     "(l, 0)", [r"\(\(member l '\(\$%e \$%pi\) :test #'eq\) \(cons l 0\)\)"],
     [("", "polarform(%pi)", "%pi")], S, S, S, "all", "keep", ["carg_nonneg_rule", "cabs_nonneg_rule"])
rule("R04", "rpart.absarg", RPART, (679, 679), [679], "noop", "absarg(infinity)", "-", "(inf, ind)",
     [r"\(\(eq l '\$infinity\) \(cons '\$inf '\$ind\)\)"])
rule("R05", "rpart.absarg", RPART, (680, 682), [680], "noop", "absarg(z), z declared complex", "-",
     "(abs(z), carg(z)) as nouns", [r"\(\(decl-complexp l\)"], [(DZ, "carg(z)", "carg(z)")])
rule("R06", "rpart.absarg", RPART, (683, 683), [683], "rewrite", "absarg(x), only the modulus wanted",
     "`absflag`", "(abs(x), 0), the 0 is discarded", [r"\(absflag \(cons \(take '\(mabs\) l\) 0\)\)"],
     [("", "cabs(x)", "abs(x)")], S, S, S, "all real `x`", "keep", ["cabs_nonneg_rule", "cabs_neg_rule"])
rule("R07", "rpart.absarg", RPART, (684, 693), [684, 689, 690, 691, 693], "rewrite",
     "absarg(x), a real symbol", "`sign(x)`",
     "pos: (x, 0); zero: (0, 0); neg: (-x, %pi); unknown: (abs(x), atan2(0, x))",
     [r"\(\(member gs '\(\$pos \$pz\)\) \(cons l 0\)\)", r"\(cons \(neg l\) \(simplify '\$%pi\)\)",
      r"\(t \(cons \(take '\(mabs\) l\) \(genatan 0 l\)\)\)"],
     [("", "polarform(x)", "%e^(%i*atan2(0,x))*abs(x)")], S, S, S, "all real `x`", "keep",
     ["carg_nonneg_rule", "carg_neg_rule", "cabs_nonneg_rule", "cabs_neg_rule"])
rule("R08", "rpart.absarg", RPART, (694, 699), [694], "rewrite", "absarg(e), `sign(e) = zero`", "none",
     "(0, 0)", [r"\(\(eq '\$zero \(let \(\(sign-imag-errp nil\)\)"], [], S, S, S, "all", "keep",
     ["carg_nonneg_rule"])
rule("R09", "rpart.absarg", RPART, (700, 702), [700], "rewrite", "absarg(p/q)", "none",
     "(abs(p)/q, 0 or %pi)", [r"\(argnum \(cadr l\)\)\)\)"],
     [("", "polarform(-2/3)", "(2*%e^(%i*%pi))/3")], S, S, S, "all", "keep",
     ["carg_nonneg_rule", "carg_neg_rule"])
rule("R10", "rpart.absarg", RPART, (703, 711), [703], "rewrite", "absarg(z*w)", "none",
     "(abs(z)*abs(w), 2pistrip(carg(z)+carg(w)))",
     [r"\(return \(cons \(muln absl t\) \(2pistrip \(addn argl t\)\)\)\)\)"],
     [(DZW, "carg(z*w)", "carg(z)+carg(w)"), (DZW, "cabs(z*w)", "abs(w)*abs(z)"),
      (DZ, "carg(-z)", "carg(z)+%pi"), (DZ, "carg(%i*z)", "carg(z)+%pi/2"),
      (DZ + ", assume(p1>0)", "carg(p1*z)", "carg(z)"),
      (DZW, "imagpart(log(z*w))", "carg(z)+carg(w)")],
     MIX, AGAINST, MIX,
     "modulus: all. Argument: `-%pi < carg(z)+carg(w) <= %pi`; `carg(-z)`: `imagpart(z) < 0`, or `z > 0`; `carg(%i*z)`: `carg(z) <= %pi/2`",
     "wrap the sum as the general power branch does: `atan2(sin(s), cos(s))` (724-734)",
     ["cabs_mul_rule", "Loci.f11_arg_mul_locus", "carg_I_mul_iff", "carg_neg_I_witness"], "F11",
     "`2pistrip` reduces only literal multiples of `%pi`; Mathlib `Complex.arg_neg_eq_arg_add_pi_iff` and `Complex.arg_real_mul` give the `-z` and positive-factor cases")
rule("R11", "rpart.absarg", RPART, (717, 723), [717], "rewrite", "absarg(z^a), a real, abs(a) < 1",
     "`imagpart(a) = 0` and `sign(1 - abs(a)) = pos`", "(abs(z)^a, a*carg(z))",
     [r"\(eq \(\$sign \(sub 1 \(take '\(mabs\) \(car sp\)\)\)\) '\$pos\)", r"\(mul \(caddr l\) \(cdr aa\)\)"],
     [(DZ, "carg(sqrt(z))", "carg(z)/2"), (DZ, "cabs(sqrt(z))", "sqrt(abs(z))"),
      (DZ, "carg(z^(1/3))", "carg(z)/3"),
      ("", "[carg(x^(1/3)), carg((-8)^(1/3))]", "[atan2(0,x)/3,%pi]")],
     S, S, MIX,
     "P: all `z # 0`. R, `domain:real`, odd denominator (the simplifier's real odd root): `x >= 0`",
     "under `domain:real`, for an odd-denominator exponent and a real base of unknown sign, do not take the principal branch",
     ["carg_cpow_small_rule", "cabs_cpow_real_rule", "carg_realOddRoot_iff"],
     note="`absarg` reads the power as principal while the `domain:real` simplifier reads it as the real odd root; last replay shows both")
rule("R12", "rpart.absarg", RPART, (724, 734), [724], "rewrite", "absarg(z^w), general",
     "none (`generate-atan2` true)",
     "(abs(z)^realpart(w)*%e^(-carg(z)*imagpart(w)), atan2(sin(t), cos(t))), t = imagpart(w)*log(abs(z)) + realpart(w)*carg(z)",
     [r"\(take '\(%atan2\)\n\s+\(take '\(%sin\) arg\)\n\s+\(take '\(%cos\) arg\)\)"],
     [(DZ, "carg(z^a)", "a*carg(z)-2*%pi*ceiling((a*carg(z)-%pi)/(2*%pi))"),
      (DZW, "cabs(z^w)", "%e^-('imagpart(w)*carg(z))*abs(z)^'realpart(w)"),
      (DZ, "carg(1/z)", "-(2*%pi*ceiling((-carg(z)-%pi)/(2*%pi)))-carg(z)")],
     S, S, S, "all `z # 0`", "keep", ["carg_cpow_rule", "cabs_cpow_rule"],
     note="the printed `ceiling` form is Maxima's `atan2(sin t, cos t)`; Mathlib `Complex.arg_cos_add_sin_mul_I_sub` is the same reduction")
rule("R13", "rpart.absarg", RPART, (735, 750), [735], "rewrite",
     "absarg(tan(x+%i*y)), absarg(tanh(x+%i*y)), y # 0", "`imagpart` of the argument not 0",
     "tan: (sqrt((cosh(2y)-cos(2x))/(cosh(2y)+cos(2x))), atan(sinh(2y)/sin(2x))); tanh: (..., atan(sin(2y)/sinh(2x)))",
     [r"\(member \(caar l\) '\(%tan %tanh\) :test #'eq\)", r"\(take '\(%atan\)",
      r"\(div \(take '\(%sinh\) 2frst\) \(take '\(%sin\) 2scnd\)\)"],
     [("", "carg(tan(x+%i*y))", "atan(sinh(2*y)/sin(2*x))"),
      ("", "carg(tanh(x+%i*y))", "atan(sin(2*y)/sinh(2*x))"),
      ("", "cabs(tan(x+%i*y))", "sqrt((cosh(2*y)-cos(2*x))/(cosh(2*y)+cos(2*x)))"),
      ("", "carg(tan(2+%i))", "atan(sinh(2)/sin(4))"),
      ("", "is(float(carg(tan(2+%i))) < -1.3 and float(carg(rectform(tan(2+%i)))) > 1.7)", "true"),
      ("", "is(cabs(float(rectform(polarform(tan(2+%i))) + rectform(tan(2+%i)))) < 1e-12)", "true"),
      ("", "is(float(carg(tanh(-1+2*%i))) > 0.2 and float(carg(rectform(tanh(-1+2*%i)))) < -2.9)", "true")],
     C, AGAINST, C, "tan: `sin(2*x) > 0`. tanh: `x > 0`",
     "emit `atan2(sinh(2*y), sin(2*x))` and `atan2(sin(2*y), sinh(2*x))`",
     ["carg_tan_iff", "carg_tan_witness", "carg_tanh_iff"], "NEW (N2)",
     "the modulus is replayed but has no theorem; the verdict is for the argument")
rule("R14", "rpart.absarg", RPART, (751, 751), [751], "dispatch", "special representation (CRE etc.)",
     "-", "absarg of the general form", [r"\(\(specrepp l\) \(absarg \(specdisrep l\) absflag\)\)"])
rule("R15", "rpart.absarg", RPART, (752, 753), [752], "dispatch", "csc, sec, cot, csch, sech, coth of a non-real",
     "-", "absarg(1/sin(...)) etc.", [r"\(coversinemyfoot l\)"])
rule("R16", "rpart.absarg", RPART, (754, 763), [754], "rewrite", "absarg(e) otherwise", "none",
     "(sqrt(realpart(e)^2 + imagpart(e)^2), atan2(imagpart(e), realpart(e)))",
     [r"\(genatan \(cdr ris\) \(car ris\)\)", r"\(t \(hypotenuse \(car ris\) \(cdr ris\)\)\)"],
     [("", "carg(a+%i*b)", "atan2(b,a)"), ("", "cabs(a+%i*b)", "sqrt(b^2+a^2)")],
     S, S, S, "all", "keep", ["cabs_rect_rule"],
     note="sound relative to `risplit`, which is outside the table except for `%log`")
rule("G01", "rpart.risplit-log", RPART, (395, 397), [395], "rewrite", "risplit(log(z))", "none",
     "(log(abs(z)), carg(z)) from absarg1", [r"\(\(eq \(caar l\) '%log\)", r"\(rplaca aa \(take '\(%log\) \(car aa\)\)\)"],
     [(DZ, "realpart(log(z))", "log(abs(z))"), (DZ, "imagpart(log(z))", "carg(z)")],
     S, S, S, "all `z # 0`", "keep", ["realpart_log_rule", "imagpart_log_rule"],
     note="the argument inherits R10 on products and R13 on tan")

# helper definitions the guards above rely on: (file, line range, regex)
HELPERS = [
    (SIMP, (2838, 2840), r"\(defun simplexpon \(e\)\n\s+\(or \(maxima-integerp e\)\n\s+\(and \(eq \$domain '\$real\) \(ratnump e\) \(oddp \(caddr e\)\)\)\)\)"),
    (SIMP, (2832, 2836), r"\(defun evnump \(n\)"),
    (SIMP, (2832, 2836), r"\(defun odnump \(n\)"),
    (RPART, (604, 631), r"\(defun 2pistrip \(exp\)"),
]

# cond forms parsed from the source: (region, file, locator regex, expected clause count,
# indices of clauses that only contain a nested cond listed separately)
CONDS = [
    ("log", SIMP, r"\(def-simplifier log \(y\)\n\s+\(cond", 12, [5, 6]),
    ("log", SIMP, r"\(\(mexptp y\)\n\s+\(cond", 4, []),
    ("log", SIMP, r";; Simplify log\(n/d\)\n\s+\(cond", 3, []),
    ("power.cont", SIMP, r"cont\s*\n\s+\(cond \(\(\$ratp pot\)", 24, []),
    ("power.opp", SIMP, r"opp\n\s+\(cond \(\(eq \(caar gr\) 'mexpt\) \(go e1\)\)", 6, []),
    ("power.opp-loop", SIMP, r"\(setq w \(cond \(\(member z '\(\$neg \$nz\)\)", 2, []),
    ("power.opp-loop", SIMP, r"\(cond \(\(onep1 w\)\)", 4, []),
    ("power.start", SIMP, r"\(cond \(\(null \(setq gr \(cdr gr\)\)\)", 5, []),
    ("power.e1", SIMP, r"\(cond \(\(or \(eq \$radexpand '\$all\)", 4, [0]),
    ("rpart.carg", RPART, r"\(cond \(\(eq z '\$%i\)", 6, []),
    ("rpart.cabs", RPART, r"\(cond \(\(member sgn '\(\$complex \$imaginary\)\)\n\s+\(cabs z\)\)", 5, []),
    ("rpart.absarg", RPART, r"\(cond \(\(atom l\)\n\s+\(cond \(\(eq l '\$%i\)\n\s+\(cons 1", 9, [0, 4]),
    ("rpart.absarg", RPART, r"\(cond \(\(eq l '\$%i\)\n\s+\(cons 1", 7, []),
    ("rpart.absarg", RPART, r"\(cond \(\(member gs '\(\$pos \$pz\)\)", 4, []),
    ("rpart.absarg", RPART, r"\(cond \(\(and \(zerop1 \(cdr sp\)\)\n\s+\(eq \(\$sign \(sub 1", 2, []),
]
# the `or` whose disjuncts are the guards of the first clause of e1
ORS = [("power.e1", SIMP, r"\(or \(eq \$radexpand '\$all\)\n", 7)]
# leaf lines covered by an anchor only (an `if`, not a `cond` clause)
EXTRA_LEAVES = {"rpart.cabs": [107], "rpart.risplit-log": [395]}
# clauses of a parsed cond that the table does not cover, with the reason
UNCOVERED = {
    "power.cont": {
        2027: "CRE exponent: convert and retry", 2030: "CRE base: rational-function arithmetic",
        2039: "matrix or list operand", 2044: "symbol base: fast path to the numeric/constant block `atgr`",
        2047: "exponent 1", 2048: "exponent 0 or base 1", 2055: "base 0 (error and `0^a` handling)",
        2087: "two numbers, one of them a float: `exptrl`", 2092: "numeric square root",
        2097: "base `%i`: `%itopot`", 2099: "negative number to a declared-even power",
        2102: "negative number to a declared-odd power", 2104: "(-1)^(-n), integer n",
        2107: "(-1)^(odd*n)", 2116: "atomic base: block `atgr`",
        2138: "signum(x)^n", 2151: "equation base", 2156: "symbol exponent: dispatch to `opp`",
        2157: "power base: dispatch to `e1`", 2158: "sum to an integer power (`sumexpand`)",
        2166: "exponent -1: reciprocal bookkeeping", 2177: "fixnum exponent: expansion and `tms`",
    },
}


def scan_children(text, start):
    """Offsets of the direct child forms of the list that opens at `start`."""
    assert text[start] == "("
    i, depth, kids, n = start, 0, [], len(text)
    while i < n:
        c = text[i]
        if c == ";":
            i = text.index("\n", i)
        elif c == '"':
            i += 1
            while text[i] != '"':
                i += 2 if text[i] == "\\" else 1
        elif c == "#" and text[i + 1] == "\\":
            i += 2
        elif c == "(":
            depth += 1
            if depth == 2:
                kids.append(i)
        elif c == ")":
            depth -= 1
            if depth == 0:
                return kids
        i += 1
    raise ValueError("unbalanced form")


def lineno(text, offset):
    return text.count("\n", 0, offset) + 1


def check_source(src_dir):
    texts, shas = {}, {}
    for name in (SIMP, RPART):
        data = (src_dir / name).read_bytes()
        shas[name] = hashlib.sha256(data).hexdigest()
        if shas[name] != SHA256[name]:
            print(f"warning: {name} differs from the audited file; anchors decide", file=sys.stderr)
        texts[name] = data.decode("utf-8", "replace")
    missing = []
    checks = [(r["id"], r["file"], r["lines"], a) for r in RULES for a in r["anchors"]]
    checks += [("helper", f, list(span), a) for f, span, a in HELPERS]
    for who, name, span, a in checks:
        block = "\n".join(texts[name].split("\n")[span[0] - 1:span[1]])
        if not re.search(a, block):
            missing.append(f"{who}: anchor {a!r} not in {name}:{span}")
    if missing:
        raise ValueError("\n".join(missing))
    leaves, regions = {}, []
    for region, name, locator, expected, containers in CONDS:
        text = texts[name]
        found = list(re.finditer(locator, text))
        if len(found) != 1:
            raise ValueError(f"{region}: locator {locator!r} matched {len(found)} times")
        start = found[0].start() + found[0].group(0).index("(cond")
        clauses = [lineno(text, k) for k in scan_children(text, start)]
        if len(clauses) != expected:
            raise ValueError(f"{region}: {len(clauses)} clauses at {clauses}, expected {expected}")
        kept = [c for i, c in enumerate(clauses) if i not in containers]
        leaves.setdefault(region, []).extend(kept)
        regions.append(dict(region=region, file=name, cond_line=lineno(text, start),
                            clauses=clauses, leaf_clauses=kept))
    for region, name, locator, expected in ORS:
        text = texts[name]
        found = list(re.finditer(locator, text))
        if len(found) != 1:
            raise ValueError(f"{region}: or-locator matched {len(found)} times")
        kids = [lineno(text, k) for k in scan_children(text, found[0].start())]
        if len(kids) != expected:
            raise ValueError(f"{region}: {len(kids)} disjuncts, expected {expected}")
        leaves.setdefault(region, []).extend(kids)
        regions.append(dict(region=region, file=name, or_line=lineno(text, found[0].start()),
                            disjunct_lines=kids, leaf_clauses=kids))
    for region, extra in EXTRA_LEAVES.items():
        leaves.setdefault(region, []).extend(extra)
    coverage = {}
    for region, found in sorted(leaves.items()):
        claimed = {c for r in RULES if r["region"] == region for c in r["clause_lines"]}
        skipped = set(UNCOVERED.get(region, {}))
        if claimed & skipped or claimed | skipped != set(found):
            raise ValueError(f"{region}: parsed {sorted(set(found))}, rows claim {sorted(claimed)}, "
                             f"not-covered list has {sorted(skipped)}")
        coverage[region] = dict(leaf_clauses=len(set(found)), covered=len(claimed),
                                not_covered=len(skipped))
    return shas, regions, coverage


def run_maxima(maxima, commands):
    out = subprocess.run([maxima, "--very-quiet"], input="\n".join(commands) + "\n", text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True).stdout
    return out


def verify(maxima):
    cmds, expected = [], {}
    for r in RULES:
        for k, (flags, expr, want) in enumerate(r["replay"]):
            tag = f"{r['id']}.{k}"
            expected[tag] = want
            cmds.append("kill(all)$ reset()$ display2d:false$ linel:100000$")
            if flags:
                cmds.append(f"({flags})$")
            cmds.append(f'print("AUDIT|{tag}|", string({expr}))$')
    out = run_maxima(maxima, cmds)
    got = {m[1]: m[2].strip() for m in re.finditer(r"^AUDIT\|([\w.]+)\| (.*)$", out, re.M)}
    bad = [(t, expected[t], got.get(t)) for t in expected if got.get(t) != expected[t]]
    if bad:
        for t, want, have in bad:
            print(f"replay mismatch {t}: expected {want!r}, got {have!r}", file=sys.stderr)
        raise ValueError(f"{len(bad)} of {len(expected)} replays failed")
    norm = lambda s: re.sub(r"\s+", " ", s.replace("‘", "`").replace("’", "`")).strip()
    for key, sentences in QUOTES.items():
        text = norm(run_maxima(maxima, [f"describe({key}, exact);"]))
        for s in sentences:
            if norm(s) not in text:
                raise ValueError(f"manual quote for {key} not found: {s!r}")
    out = run_maxima(maxima, ['print("AUDIT|version|", build_info()@version)$'])
    version = re.search(r"^AUDIT\|version\| (\S+)", out, re.M)
    return len(expected), sum(map(len, QUOTES.values())), version[1] if version else "unknown"


def check_theorems(lean_dir):
    text = "\n".join(p.read_text() for p in sorted((lean_dir / "CasAudit" / "Maxima").glob("*.lean")))
    loci = (lean_dir / "CasAudit" / "Loci.lean").read_text()
    names = set()
    for r in RULES:
        for t in r["theorems"]:
            source, name = (loci, t[5:]) if t.startswith("Loci.") else (text, t)
            if not re.search(rf"^theorem {re.escape(name)}\b", source, re.M):
                raise ValueError(f"{r['id']}: theorem {t} not found")
            names.add(t)
    return len(names)


def counts():
    out = {}
    for prefix, label in (("log", "log"), ("power", "power"), ("rpart", "rpart"), ("", "total")):
        rows = [r for r in RULES if r["region"].startswith(prefix)]
        rew = [r for r in rows if r["kind"] == "rewrite"]
        c = dict(rows=len(rows), rewrite=len(rew), other=len(rows) - len(rew))
        for reading in "PDR":
            tally = {}
            for r in rew:
                v = r["verdict"][reading]
                tally[v] = tally.get(v, 0) + 1
            c[reading] = tally
        out[label] = c
    return out


TEMPLATE = """# Maxima 5.50.0 simplifier rule audit

{n_rules} rows cover three regions of the installed source: the log simplifier, the symbolic blocks of the power simplifier, and the polar-form code in `rpart.lisp`. {n_rewrite} rows are rewrites and {n_other} are dispatches, numeric evaluations, errors or fall-through clauses. Every row's anchors were found in the source at the stated lines, the `cond` forms were parsed and their clauses matched against the rows, and {n_replay} replays on the binary returned the recorded outputs. Two rows contradict the manual and are not in the earlier ledger: L08b and R13. A third, E06, is an unguarded disjunct whose output differs from the binary's own float evaluation under default flags.

| Reading | {vheads} |
|---|{vsep}
{vrows}

Counts are over the {n_rewrite} rewrite rows. "{mix}" marks a row whose verdict differs between the sub-cases named in its locus.

## The three new rows

**L08b, `log(%e^(%i*y)) -> %i*y`** (`simp.lisp` 1216-1222). The second disjunct of the guard accepts an imaginary exponent. No flag is consulted. With `logexpand:false` and `domain:complex`:

```text
log(exp(4*%i));        =>  4*%i
carg(exp(4*%i));       =>  4-2*%pi
float(rectform(log(exp(4.0*%i))));  =>  -2.2831853071795867*%i - 2.01e-17
```

The manual says of `logexpand:false` that "all of these simplifications will be turned off". The rule holds exactly for `-%pi < y <= %pi` (`log_exp_I_mul_iff`), fails at `y = 4` (`log_exp_four_I_witness`), and the correct value there is the one `carg` reports (`log_exp_four_I_value`).

**R13, `carg(tan(x+%i*y)) -> atan(sinh(2*y)/sin(2*x))`** (`rpart.lisp` 735-750). The clause uses `atan` of a quotient where the quadrant needs `atan2`. Under default flags:

```text
carg(tan(2+%i));                          =>  atan(sinh(2)/sin(4))     (about -1.365)
float(carg(rectform(tan(2+%i))));         =>  1.7765105343670111
float(rectform(polarform(tan(2+%i))));    =>  0.24345820118572523-1.16673625724092*%i
float(rectform(tan(2+%i)));               =>  1.16673625724092*%i-0.24345820118572523
```

`polarform` returns the negative of its input. The manual defines `carg` as the angle in `(-%pi, %pi]` with `r exp(theta %i) = z` and `polarform` as an equivalent expression. The emitted angle is the argument exactly when `sin(2*x) > 0` (`carg_tan_iff`), and for `tanh` exactly when `x > 0` (`carg_tanh_iff`).

**E06, `(z^a)^b -> z^(a*b)` for a base known nonnegative** (`simp.lisp` 2360-2361). The `domain:real` disjunct tests only the base. The `domain:complex` disjunct two lines above also tests that the inner exponent is real. Neither `radexpand:false` nor `logexpand:false` disables it:

```text
sqrt(exp(4*%i));                 =>  %e^(2*%i)            (about -0.416+0.909*%i)
rectform(sqrt(float(rectform(exp(4*%i)))));  =>  0.41614683654714235-0.9092974268256817*%i
```

For `sqrt(%e^(%i*y))` the rewrite holds exactly when `%e^(%i*y/2)` lies in the closed right half-plane with the negative imaginary axis removed (`sqrt_exp_I_iff`). It fails at `y = 4` (`sqrt_exp_four_I_witness`).

## Conventions

**Readings.** P is the principal-branch reading: `log`, `carg` and powers are Mathlib's `Complex.log`, `Complex.arg` and `Complex.cpow`. A symbol ranges over the complex numbers unless the clause's guard asked `csign` or `sign` about it, in which case it has the property the guard established. D is the manual: what `describe` says the flag setting does. R is the real-variable reading under `domain:real`: symbols are real with the signs the guard established, and a rational power with odd denominator of a negative real is the real odd root, because the binary returns `-2` for `(-8)^(1/3)` and `-1.9999999999999998` for `(-8.0)^(1/3)`. Even-denominator and symbolic powers stay principal in R (`sqrt(-4)` is `2*%i`).

**Verdicts.** "{s}" has a theorem with no hypothesis beyond the guard. "{c}" has an `iff` theorem for the exact locus and a witness off it. In column D, "{doc}" means the manual states this rewrite for this flag setting, so the rule is a documented formal expansion; its locus is still given. "{silent}" means the manual's entry for the flag does not mention the rewrite. "{against}" means the manual states something the rule contradicts: the `logexpand:false` sentence, or the range and defining equation of `carg`.

**Manual text used for column D** ({n_quotes} sentences, each compared with `describe(<name>, exact)` on the binary):

{quotes}

**Theorems.** Names are in namespace `CasAudit.Maxima` ([Log](../lean/CasAudit/Maxima/Log.lean), [Power](../lean/CasAudit/Maxima/Power.lean), [Rpart](../lean/CasAudit/Maxima/Rpart.lean)); `Loci.` names are the earlier loci in [Loci.lean](../lean/CasAudit/Loci.lean). {n_thms} distinct theorems are cited and each was found in those files by the extractor. A witness theorem has suffix `_witness`.

{tables}

## What this table does not cover

{coverage}

Within the covered clauses:

* E03 and O04c hold in the real reading only when every factor and the inner power are real. The binary gives `-(2*(-1)^(1/6))` for `((-4)^(3/2))^(1/3)` and `2*%i` after the rewrite. Maxima's `domain:real` cube root of a non-real number has no stated definition, so there is no theorem for that case.
* Theorems for a rational exponent with odd denominator are stated for `1/3` (and `2/3` in A01). Theorems for an odd or even inner exponent are stated for 3 and 2. The general exponent follows the same proofs but is not in the Lean files.
* R13's modulus formula and the `atan2` simplifier that prints the `ceiling` form in R12 are replayed, with no theorem.
* E04 and E06 are proved for a positive base. The guard also admits a base that is zero.
* The numeric, error, Taylor and dispatch rows record what the clause does. They carry no verdict.

Outside the covered clauses:

* `simpexpt`: the {n_cont_skipped} other clauses of the `cont` dispatch listed above, the numeric helper `exptrl` (1931-2017), the constant-base block `atgr` (2264-2322, including `%emode`, `demoivre` and `logsimp` on `%e^x`), and the matrix block (2327-2344).
* `simp.lisp`: `simpabs`, `simp-sqrt`, `simpsignum`, `timesin` and `simpnrt`/`nrthk` (which implements `m1pbranch`).
* `rpart.lisp`: every `risplit` clause other than `%log` (sums, products, the four `risplit-expt` helpers, trigonometric and inverse functions), `absarg1`'s `implicit-real` shortcut, the `generate-atan2 = nil` variant of R12 (it emits `atan(tan(t))` and is bound by callers, with no user flag), and `2pistrip` beyond its use in R10. F25 lives in `risplit-expt` and is not re-derived here.

## Reproduction

The source files have SHA-256 `{sha_simp}` (`simp.lisp`) and `{sha_rpart}` (`rpart.lisp`). The replay ran on Maxima {version}.

```sh
python3 src/casaudit/extract_maxima_rules.py --src-dir "$MAXIMA_SRC" --maxima maxima \\
    --verify --lean-dir lean --json-out docs/maxima-rules.json --doc-out docs/MAXIMA-RULE-AUDIT.md
cd lean && lake build CasAudit.Maxima.Log CasAudit.Maxima.Power CasAudit.Maxima.Rpart
```

Each replay runs after `kill(all)` and `reset()`, sets the row's flags and declarations, and compares `string(...)` of the result with the recorded text. The extractor and the replay establish which expressions Maxima emits. Lean checks the mathematical statements about Mathlib's functions. The reading of each Maxima head as a Mathlib function is stated at the top of each Lean file and rests on the ground evaluations quoted there.
"""

TITLES = [
    ("log", "Log simplifier: `def-simplifier log`, `simp.lisp` 1188-1247"),
    ("power.cont", "Power simplifier: main dispatch `cont`, `simp.lisp` 2026-2188 (only the two `abs` clauses, 2117-2134)"),
    ("power.opp", "Power simplifier: product base, block `opp`, `simp.lisp` 2190-2211"),
    ("power.opp-loop", "Power simplifier: sign loop, `simp.lisp` 2212-2243"),
    ("power.start", "Power simplifier: factor loop `start`, `simp.lisp` 2245-2259"),
    ("power.e1", "Power simplifier: nested power, block `e1`, `simp.lisp` 2345-2396"),
    ("rpart.carg", "`carg` simplifier, `rpart.lisp` 123-141"),
    ("rpart.cabs", "`cabs` simplifier, `rpart.lisp` 106-119"),
    ("rpart.absarg", "`absarg`, `rpart.lisp` 669-763"),
    ("rpart.risplit-log", "`risplit`, the `%log` clause only, `rpart.lisp` 395-397"),
]


def cell(s):
    return str(s).replace("|", "\\|") if s else ""


def render(shas, coverage, n_replay, n_quotes, n_thms, version):
    cs = counts()
    verdicts = [S, C, MIX, DOC, SILENT, AGAINST]
    used = [v for v in verdicts if any(cs["total"][r].get(v) for r in "PDR")]
    names = {"P": "P, principal branch", "D": "D, manual", "R": "R, real variables"}
    vrows = "\n".join(
        f"| {names[r]} | " + " | ".join(str(cs["total"][r].get(v, 0)) for v in used) + " |" for r in "PDR")
    tables = []
    for region, title in TITLES:
        rows = [r for r in RULES if r["region"] == region]
        cov = coverage[region]
        head = (f"## {title}\n\nLeaf clauses parsed: {cov['leaf_clauses']}. Covered: {cov['covered']}, in "
                f"{len(rows)} row(s)" + (f". Not covered: {cov['not_covered']}" if cov["not_covered"] else "") + ".\n\n"
                "| Row | Lines | Pattern | Guard in the code | Output | P | D | R | Exact locus | Patch | Theorems | Note |\n"
                "|---|---|---|---|---|---|---|---|---|---|---|---|\n")
        body = []
        for r in rows:
            lines = str(r["lines"][0]) if r["lines"][0] == r["lines"][1] else f"{r['lines'][0]}-{r['lines'][1]}"
            v = r["verdict"]
            note = "; ".join(x for x in (r["finding"], r["note"]) if x)
            if r["kind"] != "rewrite":
                note = "; ".join(x for x in (f"({r['kind']})", note) if x)
            body.append("| " + " | ".join(cell(x) for x in (
                r["id"], lines, f"`{r['pattern']}`" if "`" not in r["pattern"] else r["pattern"],
                r["guard"], f"`{r['rhs']}`" if "`" not in r["rhs"] and r["kind"] == "rewrite" else r["rhs"],
                v["P"], v["D"], v["R"], r["locus"], r["patch"],
                ", ".join(f"`{t}`" for t in r["theorems"]), note)) + " |")
        tables.append(head + "\n".join(body))
    cov_lines = []
    for region, title in TITLES:
        c = coverage[region]
        line = f"* {title}: {c['covered']} of {c['leaf_clauses']} leaf clause(s) covered."
        if c["not_covered"]:
            skipped = "; ".join(f"{ln} ({why})" for ln, why in sorted(UNCOVERED[region].items()))
            line += f" Not covered, by line: {skipped}."
        cov_lines.append(line)
    quotes = "\n".join(f"* `{k}`: " + " ".join(f"\"{s}\"" for s in v) for k, v in QUOTES.items())
    return TEMPLATE.format(
        n_rules=len(RULES), n_rewrite=cs["total"]["rewrite"], n_other=cs["total"]["other"],
        n_replay=n_replay, n_quotes=n_quotes, n_thms=n_thms, version=version,
        vheads=" | ".join(used), vsep="---:|" * len(used), vrows=vrows, mix=MIX, s=S, c=C, doc=DOC,
        silent=SILENT, against=AGAINST, quotes=quotes, tables="\n\n".join(tables),
        coverage="\n".join(cov_lines), n_cont_skipped=coverage["power.cont"]["not_covered"],
        sha_simp=shas[SIMP], sha_rpart=shas[RPART])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--src-dir", type=Path, required=True, help="directory with simp.lisp and rpart.lisp")
    ap.add_argument("--maxima", default="maxima")
    ap.add_argument("--verify", action="store_true", help="replay every row on the binary")
    ap.add_argument("--lean-dir", type=Path, help="check that cited theorems exist")
    ap.add_argument("--json-out", type=Path)
    ap.add_argument("--doc-out", type=Path)
    args = ap.parse_args()
    shas, regions, coverage = check_source(args.src_dir)
    n_replay, n_quotes, version = verify(args.maxima) if args.verify else (0, 0, "not run")
    n_thms = check_theorems(args.lean_dir) if args.lean_dir else 0
    result = dict(maxima=version, source_sha256=shas, conds=regions, coverage=coverage,
                  counts=counts(), replays_verified=n_replay, manual_quotes_verified=n_quotes,
                  theorems_cited=n_thms, manual_quotes=QUOTES, not_covered=UNCOVERED, rules=RULES)
    text = json.dumps(result, indent=1, ensure_ascii=False, default=str) + "\n"
    if args.json_out:
        args.json_out.write_text(text)
    else:
        print(text, end="")
    if args.doc_out:
        if not (args.verify and args.lean_dir):
            raise SystemExit("--doc-out needs --verify and --lean-dir, so its counts are checked ones")
        args.doc_out.write_text(render(shas, coverage, n_replay, n_quotes, n_thms, version))
    print(f"{len(RULES)} rows, {n_replay} replays, {n_thms} theorems checked", file=sys.stderr)


if __name__ == "__main__":
    main()
