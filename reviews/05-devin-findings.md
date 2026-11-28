# casaudit soundness hunt — confirmed wrong answers

> **Author:** Devin. **Date:** 2026-11-27/28, wave one.
>
> **Asked:** to find 10 or more distinct root-cause wrong answers in SageMath 10.10 and SymPy 1.14.0 without `force=True`, `simplify_radical` or `canonicalize_radical`, looking especially at Sage `SR` assumption translation and simplifiers, definite and parametric integrals that cross branch cuts or lose sign assumptions, and `solve`/`dsolve` radical and branch-cut errors (including Venselaar's IVP). Every candidate was to be verified at a rational or Gaussian-rational witness inside the CAS and with `flint.acb`.
>
> The text below is the model's report, edited only to replace machine-local paths and private host and account names. A disposition table, checked against the repository on 2026-11-28, is appended at the end.

Hunt date 2026-11-27. Systems: **SageMath 10.10** (`sage-env/bin/python3`, GAP on PATH) and
**SymPy 1.14.0** (`cas-env/bin/python3`) on the build box. Every finding was verified
(a) inside the CAS itself by substituting the witness into input and output, and
(b) against `flint.acb` complex balls at 128-bit precision (script
`verify_acb.py` in the session scratch on the build box — all 20 checks return `separated=True`).
No `force=True`, no `canonicalize_radical`/`simplify_radical`/`powexpand`/`radcan` used anywhere.

Legend: "true" = certified `acb` value at the witness; "CAS" = what the system produced.

---

## SageMath 10.10 findings (Pynac/GiNaC simplifier + Maxima `desolve`)

### S1. `log(exp(z))` simplifies to `z` for a generic complex symbol

```python
z = SR.var('z')
log(exp(z)).simplify()          # -> z    (also .simplify_full(), .simplify_log(), .simplify_rectform())
```

Witness `z = 4*i`. Inside Sage: `log(exp(4*I)).n(50)` gives `-2.2831853071796*I`, while the
simplified form `z` gives `4.0000000000000*I` — Sage's own evaluator refutes the rewrite.
`acb`: `log(e^{4i}) = -2.28318530717959i` vs `4i` — separated.
Root cause: Pynac's `log(exp(z)) → z` rewrite ignores the winding of `Im z mod 2π`.
Only the residual range reduction `log(exp(z)) = z - 2πi·round(...)` is valid.

### S2. `arg(exp(z))` simplifies to `0` for a generic complex symbol

```python
arg(exp(z)).simplify()          # -> 0    (also .simplify_full())
```

Witness `z = 4*i`: `arg(e^{4i}) = 4 - 2π ≈ -2.28318530717959` (Sage itself gives
`arg(exp(4*I)).n() = -2.2831853`), simplified form gives `0` — separated.
Note: `SR.var('zc', domain='complex'); arg(exp(zc)).simplify()` instead returns the
correct modular form `-2*pi*ceil(-1/2*(pi - imag_part(zc))/pi) + imag_part(zc)`, so the
bug is specifically on the plain-variable path (plain `var` is already complex).
Root cause: the plain-var branch treats `exp(z)` as positive real (arg of a positive
real = 0).

### S3. `sqrt(exp(z))` simplifies to `e^(z/2)` for a generic complex symbol

```python
sqrt(exp(z)).simplify()         # -> e^(1/2*z)   (also .simplify_full())
```

Witness `z = 4*i`: principal `sqrt(e^{4i}) = e^{(2-π)i} = -e^{2i} = 0.416146836547 - 0.909297426826i`;
Sage's simplified value `e^{2i} = -0.416146836547 + 0.909297426826i` — sign-flipped, separated.
Even the concrete call `sqrt(exp(4*I)).n(40)` returns the wrong sign (`-0.416+0.909i`), i.e.
Pynac canonicalizes `sqrt(e^z) → e^{z/2}` before numerics. Valid only for `Im z ∈ (-π, π]`.
Root cause: `(e^z)^{1/2} → e^{z/2}` power rewrite ignoring the branch of `arg(e^z)`.

### S4. `sqrt(x)*sqrt(1/x)` simplifies/evaluates to `1` for negative real `x`

```python
assume(x < 0)
(sqrt(x)*sqrt(1/x)).simplify()          # -> 1   (also .simplify_full(), .simplify_rectform())
(sqrt(x)*sqrt(1/x)).subs(x=-2)          # -> 1   (substitution itself gives the wrong value!)
sqrt(-2)*sqrt(SR(-1)/2)                 # -> -1  (literal evaluation is correct)
```

Witness `x = -2`: principal `sqrt(-2)·sqrt(-1/2) = i√2 · i/√2 = -1` (acb-separated).
So the same expression is `1` after `subs` but `-1` when evaluated as literals — the
substitution/simplification path merges `sqrt(u)*sqrt(v) → sqrt(u·v)` disregarding
sign. Same wrong answer with `SR.var('x2', domain='real'); assume(x2<0)`.
Root cause: Pynac `mul` canonicalization combines powers with the same exponent over the
negative reals, where `sqrt(a)·sqrt(b) = ±sqrt(ab)` fails.

### S5. `log(x) + log(1/x)` simplifies to `0` for negative real `x`

```python
assume(x < 0)
(log(x) + log(1/x)).simplify()   # -> 0
```

Witness `x = -2`: `log(-2) + log(-1/2) = (ln2 + iπ) + (-ln2 + iπ) = 2πi ≈ 6.28318530717959i`;
Sage's own `.subs(x=-2)` agrees (returns `6.2831853072*I`), simplified gives `0` — separated.
For `x < 0` both `x` and `1/x` sit on the upper side of the log cut (arg `+π`, not `−π`),
so `log(1/x) = -log(x) + 2πi`, not `-log(x)`. Generic-symbol variant:
`(log(z)+log(1/z)).simplify_log()` → `0`, same witness `z = -2`.
Root cause: log contraction `log(u) + log(v) → log(u·v)` applied without checking the
arg-sum wrap; only valid when `arg u + arg v ∈ (-π, π]`.

### S6. `simplify_log` contracts `log(a)+log(b) → log(a*b)` for generic symbols

```python
(log(SR.var('aa')) + log(SR.var('bb'))).simplify_log()   # -> log(aa*bb)
```

Witness `a=-2, b=-3`: `log(-2)+log(-3) = ln6 + 2πi`; `log(6) = ln6` — separated by `2πi`.
(Same arg-wrap root cause as S5, listed separately because it is the `simplify_log`
entry point on bare complex symbols rather than `simplify` under `assume`.)

### S7. `desolve` returns a non-solution for the Venselaar IVP `y' = 2y(x√y − 1)`, `y(0)=1`

```python
yfn = function('yfn')
desolve(diff(yfn(x),x) == 2*yfn(x)*(x*sqrt(yfn(x))-1), yfn(x), ics=[0,1])
# -> 1/(x^2 - 2*x*(2*e^x - 1) + 4*e^(2*x) - 4*e^x + 1)   ==  1/(x + 1 - 2*e^x)^2
```

Residual check inside Sage (also `acb`-separated at 128 bits):
`x=1`: lhs `y' = -0.21863` vs rhs `2y(x√y−1) = -0.12007`;
`x=-1`: lhs `1.32686` vs rhs `-8.71591`; `x=1/2`: `-0.79124` vs `-0.44684`.
Root cause: the solver takes `sqrt(y) = 1/(x+1-2e^x)` with the wrong sign —
`x+1-2e^x < 0` for all real `x` (its max is `-ln 2` at `x=-ln 2`), so
`sqrt(y) = 1/|x+1-2e^x| = -1/(x+1-2e^x)` and the returned function satisfies the
conjugate equation `y' = -2y(x√y+1)`-ish instead. The true local solution is
`y = 1/(x+1)^2` (the `C1=0` branch), which the solver misses.

---

## SymPy 1.14.0 findings

### P1. `integrate(x**a*x**b, (x,0,1))` drops the convergence condition

```python
integrate(x**a*x**b, (x,0,1))
# -> Piecewise((1/(a + b + 1), Ne(a, -b - 1)), (oo, True))
integrate(x**a*x**b, (x,0,1)).subs({a:0, b:-2})   # -> -1
integrate(x**-2, (x,0,1))                          # -> oo   (correct answer)
```

Witness `a=0, b=-2`: the integral equals `∫₀¹ x⁻² dx`, divergent (`∫_ε¹ = 1/ε − 1 → ∞`;
acb ball `1073741823` vs `-1` at `ε = 2⁻³⁰`). The `Piecewise` has no `re(a+b) > -1`
condition; contrast `integrate(x**a,(x,0,1))`, which correctly keeps the boundary
term `-0**(a+1)/(a+1)`. Root cause: the two-power product is unified to
`x^{a+b}` and the boundary contribution is assumed to vanish.

### P2. Parametric interior-pole integrals: antiderivative evaluated across the pole, no divergence check — divergent integrals get finite answers

All verified by `acb` (truncated one-sided integrals blow up as `ε → 0`; CAS value finite):

| call | CAS answer | witness | CAS value at witness | truth |
|---|---|---|---|---|
| `integrate(1/(x-a),(x,0,2))` | `log(2-a) - log(-a)` | `a=1` | `-iπ` | divergent (`∫₀^{1-ε} = ln ε → -∞`) |
| `integrate(1/(x-a)**2,(x,0,2))` | `-1/(2-a) - 1/a` | `a=1` | `-2` | divergent (`2/ε - 2 → +∞`) |
| `integrate(1/(x-a),(x,-1,1))` | `log(1-a) - log(-a-1)` | `a=0` | `-iπ` | divergent |
| `integrate(1/(x**2+a),(x,0,1))` | atanh-form | `a=-1/4` | `-ln2 - ln(3/2) - iπ` | divergent (pole at `x=1/2`); `integrate(1/(x**2-S(1)/4),(x,0,1))` correctly returns `nan` |
| `integrate(1/(x**2+a)**2,(x,0,1))` | formula | `a=-1/4` | `-0.4694 + 2πi` | divergent |
| `integrate(1/(x**2-a**2),(x,-1,1))` | formula | `a=1/2` | `-2.1972245773` | divergent (poles at `±1/2`) |
| `integrate(1/(x**3-a),(x,0,1))` | formula | `a=1/8` | `-2.9455 - 4.1888i` | divergent (pole at `x=1/2`); direct call returns `nan` |
| `integrate((x-a)**(-S(3)/2),(x,0,1))` | `-2/√(1-a) + 2/√(-a)` | `a=1/2` | `-2√2 - 2√2 i` | divergent (non-integrable `|x-1/2|^{-3/2}`) |

Root cause (one mechanism for the whole family): definite integration substitutes the
bounds into the antiderivative and never checks whether a parameter-dependent
singularity lies inside the interval — concrete poles *are* caught
(`integrate(1/(x-2)**2,(x,0,4))` → `oo`), so the check is missing exactly on the
parametric path.

### P3. `x**a·f(x)` integrals on `(0,1)` evaluated without the `Re(a) > -1` convergence check

All `acb`-verified: truncated integrals exceed `3·10⁴` at `ε = 2⁻³⁰` while CAS returns a
finite number (lower bound `2(ε^{-1/2} − 1) > 32767` used for `x^{-3/2}`-type integrands).

| call | witness | CAS value | truth |
|---|---|---|---|
| `integrate(x**a/(1+x),(x,0,1))` | `a=-3/2` | `-3.5707963268` | divergent (`x^{-3/2}/2 ≤` integrand) |
| `integrate(x**a/(1+x**2),(x,0,1))` | `a=-3/2` | `-2.4874954944` | divergent |
| `integrate(x**a/(1+x**2)**2,(x,0,1))` | `a=-3/2` | `-2.8593693680` | divergent |
| `integrate(x**a/(1+x**3),(x,0,1))` | `a=-3/2` | `-2.2868515549` | divergent |
| `integrate(x**a*exp(-x),(x,0,1))` | `a=-3/2` | `-3.7230554136` | divergent (`≥ e^{-1}·x^{-3/2}`) |
| `integrate(x**a*cos(x),(x,0,1))` | `a=-3/2` | `-2.3216778186` | divergent |

Root cause: the meijer-G/hypergeometric path returns a closed form analytic in `a`
(evaluating e.g. `gamma(a+1)·lowergamma(a+1,1)` by continuation) and never intersects
with the `re(a) > -1` condition that the `0` boundary term requires — while
`integrate(x**a*exp(-x),(x,0,oo))` correctly guards with `Piecewise(..., re(a) > -1)`.
(Plausibly the same code family as P1/P2, kept separate since the mechanism here is
analytic-continuation of a parameter rather than a missed interior pole.)

### P4. `solve` on radical equations with a parameter returns solutions with no range conditions — parasitic roots

| call | CAS answer | witness | check |
|---|---|---|---|
| `solve(sqrt(x) - a, x)` | `[a**2]` | `a=-1 → x=1` | `sqrt(1) = 1 ≠ -1` |
| `solve(sqrt(x**2-4) - a, x)` | `[-√(a²+4), √(a²+4)]` | `a=-1 → x=±√5` | `sqrt(5-4) = 1 ≠ -1` |
| `solve(sqrt(x)+sqrt(1-x) - a, x)` | `[(1-a√(2-a²))/2, (1+a√(2-a²))/2]` | `a=-1 → x=0, x=1` | `sqrt0+sqrt1 = 1 ≠ -1` both |

`acb`-separated at each witness (`1` vs `-1`). Root cause: the radical solver squares
away `sqrt(...)` and never records the requirement that the isolated `sqrt` be ≥ 0
(principal value), so parameter values outside the lhs range produce claimed
solutions that fail substitution. (`solve(sqrt(x)-an, x)` with `an` declared
`negative=True` correctly returns `[]`, so the check exists but only when the sign is
known a priori.)

### P5. `dsolve` returns a spurious branch for the Venselaar ODE — refuted by SymPy's own `checkodesol`

```python
dsolve(Eq(y(x).diff(x), 2*y(x)*(x*sqrt(y(x)) - 1)), y(x))
# -> Eq(y(x), 1/(C1**2*exp(2x) + 2*C1*x*exp(x) + 2*C1*exp(x) + x**2 + 2*x + 1))
#    = 1/(x + 1 + C1*exp(x))**2
checkodesol(Eq(...), sol)     # -> (False, <nonzero residual>)
```

For the IC-compatible branch `C1 = -2` (giving `y(0)=1`), the residual at `x=1` is
`lhs = -0.21863` vs `rhs = -0.12007` — `acb`-separated; the `C1=0` branch `y=1/(x+1)²`
is the true solution. With `ics={y(0):1}` SymPy raises
`NotImplementedError('Initial conditions produced too many solutions for constants')`
— it detects the two `C1` branches but cannot tell the spurious one from the true one.
Root cause (same mathematics as S7, independently implemented): squaring
`1/(x+1+C1e^x)` loses the sign of `sqrt(y)`; the returned family only solves the ODE
where `x+1+C1e^x > 0`.

---

## Summary of distinct root causes (≥10)

Sage/Pynac: (1) `log(exp z)→z`, (2) `arg(exp z)→0`, (3) `(e^z)^{1/2}→e^{z/2}`,
(4) `sqrt u·sqrt v→√(uv)` product merger under `subs`/`simplify`,
(5) `log u + log v→log(uv)` arg-wrap contraction (S5/S6),
(6) `desolve` sqrt-sign spurious branch (Venselaar).

SymPy: (7) `x^a x^b` boundary-term/vanishing-condition drop (P1),
(8) parametric interior-pole antiderivative evaluation with no singularity check (P2),
(9) parameter-continuation results returned without the `Re(a)>-1` integrability
condition (P3), (10) radical-`solve` with parameters omits range conditions →
parasitic roots (P4), (11) `dsolve` sqrt-sign spurious branch, caught by its own
`checkodesol` (P5).

Artifacts in the session scratch on the build box:
`probe{,_sympy,2,3,4,5}.py` (probe batteries) and `verify_acb.py` (20 acb checks, all
`separated=True`).

---

## Disposition (checked 2026-11-28)

Checked against `FINDINGS.md`, `TRIAGE.md`, `HORSESHIT.md`, `lean/CasAudit/**`, `src/casaudit/gen_branch_cuts.py` and `repros/verify_findings.py`.

| # | Lead in this report | Disposition |
|---|---|---|
| S1 | Sage `log(exp(z)).simplify()` → `z`, `z = 4i` | not followed up (the generator template `log_exp_z` submits this input; no ledger entry) |
| S2 | Sage `arg(exp(z)).simplify()` → `0`, `z = 4i` | not followed up |
| S3 | Sage `sqrt(exp(z)).simplify()` → `e^(z/2)`, `z = 4i` | not followed up |
| S4 | Sage `sqrt(x)*sqrt(1/x)` → `1` under `x < 0`, `x = -2` (true value `-1`) | not followed up under this input. F04 (`f04_sage_maxima_sqrt_inv_neg_false`), whose ledger provenance is the generator, records Sage's eager `sqrt(1/x)` → `1/sqrt(x)` construction for `x < 0`. |
| S5 | Sage `(log(x)+log(1/x)).simplify()` → `0` under `x < 0`, `x = -2` | became F12 (`f12_maxima_giac_log_inv_neg_false`) through the Maxima conversion: `TRIAGE.md` assigns the five Sage `log_inv_neg` rows to the F12 cause. The F12 ledger row names Maxima and Giac only; its provenance is the generator. |
| S6 | Sage `simplify_log` contracts `log(a)+log(b)` → `log(a*b)` on bare symbols, `a = -2, b = -3` | not followed up as a separate entry. The same `simplify_log` → Maxima `logcontract` path is F05 (`f05_sage_simplify_real_log_prod_neg_false`), which the ledger classifies as Class II (documented contraction behind a docstring overclaim). |
| S7 | Sage `desolve` on Venselaar's IVP → `1/(x+1-2e^x)^2` | became F22 (`f22_maxima_sage_venselaar_ivp_false`, `venselaar_ivp_unique`, `venselaarCas_solves_conjugate_ode`) |
| P1 | SymPy `integrate(x**a*x**b, (x,0,1))` → `Piecewise((1/(a+b+1), Ne(a,-b-1)), (oo, True))` with no `re(a+b) > -1` condition; at `a=0, b=-2` gives `-1` against `oo` | not followed up in waves one and two; taken up in wave three |
| P2 | SymPy parametric interior-pole integrals: `integrate(1/(x-a)**2, (x,0,2))` → `-1/(2-a) - 1/a` | became F23 (`f23_sympy_parametric_pole_integral_false`). The ledger's provenance column credits GPT-6.2 Astra; the lead appears in this report and not in `reviews/04`. |
| P2a | The other seven rows of the P2 table (`1/(x-a)` on two intervals, `1/(x**2+a)`, `1/(x**2+a)**2`, `1/(x**2-a**2)`, `1/(x**3-a)`, `(x-a)**(-3/2)`) | not followed up |
| P3 | SymPy `integrate(x**a*f(x), (x,0,1))` returned without `Re(a) > -1` for six integrands, `a = -3/2` | not followed up |
| P4 | SymPy `solve(sqrt(x)-a, x)` → `[a**2]` and two further parametric radical equations, `a = -1` | not followed up |
| P5 | SymPy `dsolve` general family for the Venselaar ODE contains `C1 = -2`, rejected by `checkodesol`; `ics={y(0):1}` raises `NotImplementedError` | acted on: recorded in the F22 row of `FINDINGS.md`, the F22 commentary in `lean/CasAudit/Findings/CalculusAndSolvers.lean`, and checked in `repros/verify_findings.py`. Correction to the summary's root cause (11): the ledger does not count SymPy as an F22 system, because SymPy returns no IVP answer. |
