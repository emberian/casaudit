# Open

The hard things that remain. An item leaves this list only when a theorem or a rerunnable file closes it.

## 1. Certified integration beyond Laurent polynomials in one exponential

Closed in this class: integrands `∑ⱼ aⱼ(x) exp(j g(x))`, `g` a polynomial, `j ≠ 0`, `aⱼ ∈ ℚ(x)`. A procedure decides each one and the Lean kernel checks its answer either way ([`docs/RISCH-EXP.md`](docs/RISCH-EXP.md)).

Still open, in the order they would be attacked:

1. **The `j = 0` term.** Integration in the base field `k(x)`: Hermite reduction plus the Rothstein–Trager resultant for the logarithmic part, with the algebraic constants the logarithms need. The tower definition in `Tower.lean` forbids new constants at every step, so over `k = ℚ` it does not even admit `∫ dx/(x²+1)`; the certificates say what they say for every `k`, and the classical statement is the case of algebraically closed `k`. A positive certificate for a rational integrand needs either `k` algebraically closed in the statement or constant extensions in the tower.
2. **Denominators in the exponential.** `Residue.lean` proves the Rothstein–Trager condition at one linear factor `t − a` (`no_elementary_of_linear_residue`) and one instance, `x/(exp x − 1)`. Missing: Hermite reduction in `t` for higher-order poles, the resultant form for factors of any degree (residues in an algebraic extension), the positive direction (construct the logarithms), and a procedure that emits these certificates. `residue_at_simple_pole` is the lemma all of that rests on, and it is proved for both primitive and exponential generators.
3. **Logarithmic extensions.** `isLiouville_log` and `primitive_linear` exist. There is no proof that adjoining `log x` to `k(x)` adds no constants, so not one logarithmic integrand (`1/log x`, `log x/(x+1)`) has a certificate. That lemma, then the polynomial case (a triangular system of limited-integration problems), are the next two steps.
4. **`g` rational, towers of height two.** The Risch equation `y′ + S y = a` is decided here only for polynomial `S`. With `S` rational the denominator bound needs the weak-normalisation step, and with coefficients in an extension the equation is over `k(x, t₁)`.
5. **Algebraic extensions**, and the question of which constants a CAS input denotes (`exp(x)` and `exp(2x)` are dependent; `log 2` and `log 3` are constants whose independence is number theory). Nothing here touches either.

## 2. From CAS output to the certified statement

A generated theorem is about `∑ⱼ aⱼ tʲ` in `k(x)(t)` with `t′ = g′ t`. That this field models the function `x ↦ exp(g(x))` that a CAS integrates is the standard dictionary and is not formalised: there is no Lean statement connecting a `CasExpr` integral, or real-analytic antiderivatives, to the differential-field statement. The comparison in `docs/RISCH-EXP.md` checks each returned closed form numerically (mpmath, 50 digits, three points); a wrong CAS answer that passes at all three points would be missed.

The same seam is open for the findings: the reproducer decodes printed output, and no theorem is produced from a machine-read CAS expression (HORSESHIT §1).

## 3. Rule tables

Done: FriCAS `elemntry.spad` inverse compositions (72 of 72), Maxima `simpln`, four blocks of `simpexpt`, `carg`/`cabs`/`absarg` (85 rows, [`docs/MAXIMA-RULE-AUDIT.md`](docs/MAXIMA-RULE-AUDIT.md)).

Open: the 22 remaining clauses of Maxima's `simpexpt` main dispatch, `exptrl`, `simpabs` and `risplit` beyond `%log`; SymPy (`refine.py`, `solveset.py`); Giac (`usual.cc`, `subst.cc`). The Maxima extractor is a hand-written table checked against the source text and replayed on the binary, not a parser of the Lisp; a rule the table omits is not detected unless the clause count of its `cond` changes.

## 4. Leads recorded and not followed

Listed with inputs in the disposition tables of [`reviews/04`](reviews/04-astra-source-hunt.md)–[`07`](reviews/07-kimi-wave-one-review.md). The ones that look most like real defects: SymPy `integrate(x**a*exp(-x),(x,0,1))` at `a = -3/2` (finite value for a divergent integral), SymPy `solve(sqrt(x)-a, x)` → `[a**2]`, Sage `log(exp(z))` → `z` at `z = 4i`, Giac `limit(sqrt(x^2)/x,x,0,-1)` → `1`, Maxima/Sage on `y′ = 2y(x√y+1)`.

## 5. Effective Baker bounds (START entry 39)

Untouched. No effective linear-forms-in-logarithms bound, no verified LLL reduction.
