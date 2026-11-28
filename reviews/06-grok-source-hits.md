# CAS soundness hits

> **Author:** Grok. **Date:** 2026-11-27/28, wave one.
>
> **Asked:** to find 8 to 12 distinct root-cause wrong answers in FriCAS 1.4.0, Maxima 5.50.0 and Giac 2.0.0 (two or three per system) without Maxima `radcan` or Giac `powexpand`, verifying each at a rational or Gaussian-rational witness inside the CAS and with `flint.acb`. The brief's list of commands to try included Maxima `logcontract` and `rootscontract` and Giac `lncollect`.
>
> The text below is the model's report, edited only to replace machine-local paths and private host and account names. A disposition table, checked against the repository on 2026-11-28, is appended at the end.

Systems, all on the build box with the audit's `cas-env/bin` first on `PATH`:

- FriCAS 1.4.0 (sbcl 2.6.10), `fricas -nosman`
- Maxima 5.50.0, `maxima --very-quiet`
- Giac 2.0.0, `icas`
- Ground truth: `python-flint` 0.9.0, `flint.acb` principal branch

Not used: Maxima `radcan`, Giac `powexpand`. No `logexpand:all` and no `logexpand:super`.

Each numbered hit was checked by substitution or numeric evaluation inside that CAS and by `flint.acb`. A hit is a wrong value, not a failure to simplify.

12 hits are numbered. Four further disagreements that checked out the same way are listed after them, so the count stays in the requested band while the extra evidence is not dropped.

## 1. Maxima `logcontract`: `log(a)+log(b) = log(a*b)`

Class: principal logarithm, sum contracted to a product. Arguments add to `2π`, outside `(-π, π]`.

```
domain: complex;
declare(z, complex);
logcontract(log(z)+log(z));
```

Maxima output: `log(z^2)`

Witness `z0 = -1`.

| form | value |
| --- | --- |
| `rectform(subst(z=-1, log(z)+log(z)))` | `2*%i*%pi` |
| `rectform(subst(z=-1, log(z^2)))` | `0` |
| flint `acb(-1).log()+acb(-1).log()` | `2*pi*i` (ball `[6.28318530717959 +/- 4.22e-15]j`) |

Same contraction on explicit negatives: `logcontract(log(-2)+log(-8))` returns `log(16)`, while `rectform(log(-2)+log(-8))` returns `log(8)+log(2)+2*%i*%pi`.

## 2. Maxima `rootscontract`: `sqrt(a)*sqrt(b) = sqrt(a*b)`

Class: principal square root, product rule. Not the logarithm contraction. The constant call `rootscontract(sqrt(-2)*sqrt(-8))` stays `-4` and is right; the symbolic rewrite is what fails.

```
domain: complex;
declare(z, complex);
declare(w, complex);
rootscontract(sqrt(z)*sqrt(1/z));
```

Maxima output: `1`

Witness `z0 = -1`.

| form | value |
| --- | --- |
| `rectform(subst(z=-1, sqrt(z)*sqrt(1/z)))` | `-1` |
| contracted value | `1` |
| flint `acb(-1).sqrt()*(1/acb(-1)).sqrt()` | `-1` |

General form, same rule, witness `z0=-2`, `w0=-8`:

```
rootscontract(sqrt(z)*sqrt(w));                         =>  sqrt(w*z)
rectform(subst([z=-2,w=-8], rootscontract(sqrt(z)*sqrt(w))))  =>  4
rectform(subst([z=-2,w=-8], sqrt(z)*sqrt(w)))          =>  -4
```

flint `acb(-2).sqrt()*acb(-8).sqrt()` is `-4` (ball `[-4.00000000000000 +/- 2.59e-15]`). Both principal square roots lie on the cut and each contributes a factor of `+i`, so the product is negative.

## 3. Maxima `carg`: `carg(z*w) = carg(z)+carg(w)`

Class: principal argument addition with no `2π` fold. The simplifier rewrites this as soon as `carg` is applied. It is not `logcontract`.

```
domain: complex;
declare(z, complex);
declare(w, complex);
carg(z*w);
```

Maxima output: `carg(z)+carg(w)`

Witness `z0 = w0 = -1`.

| form | value |
| --- | --- |
| `carg((-1)*(-1))` | `0` |
| `rectform(subst([z=-1,w=-1], carg(z*w)))` | `2*%pi` |
| `rectform(carg(-1)+carg(-1))` | `2*%pi` |
| flint `acb(1).arg()` | `0` |
| flint `acb(-1).arg()+acb(-1).arg()` | `2*pi` |

## 4. Maxima `rectform(log(exp(4*%i)))` stays `4*%i`

Class: `log(exp(z)) = z` with no reduction of the imaginary part into `(-π, π]`. Inverse direction from hit 1. Exact and float paths inside Maxima disagree.

```
domain: complex;
rectform(log(exp(4*%i)));
```

Maxima output: `4*%i`

Witness `z0 = 4*i` (Gaussian integer).

| form | value |
| --- | --- |
| `rectform(log(exp(4*%i)))` | `4*%i` |
| `rectform(log(rectform(exp(4*%i))))` | `%i*(4-2*%pi)` |
| `float(rectform(log(exp(4.0*%i))))` | `-2.2831853071795867*%i` |
| flint `acb(0,4).exp().log()` | `[-2.28318530717959 +/- 4.66e-15]j` |

`4 - 2*π = -2.283185307179586...`. The float evaluation and the rectform-of-exp-then-log evaluation are the principal value. The exact rewrite is not.

## 5. Maxima `solve` returns a spurious log root

Class: solver ignores the range of the principal logarithm. `exp` is `2πi`-periodic, `log` is not surjective onto that period. Distinct from the simplifier hits: the residual was computed by substituting the solver's own root back into the original equation.

```
domain: complex;
declare(z, complex);
solve(log(z) = 3*%i*%pi, z);
```

Maxima output: `[z = -1]`

Witness: the returned root `z0 = -1`.

| form | value |
| --- | --- |
| `rectform(log(-1))` | `%i*%pi` |
| `rectform(subst(z=-1, log(z)-3*%i*%pi))` | `-(2*%i*%pi)` |
| flint `acb(-1).log() - 3*acb(-1).log()` | `-2*pi*i` |

`log(-1) = π i`, not `3 π i`. The equation is not satisfied. (`solve(exp(z)=0, z)` correctly returned `[]`.)

## 6. Maxima simplifies `log(1/z)` to `-log(z)`

Class: unary rule `log(1/z) = -log(z)`, false on the negative axis (the two sides differ by `2πi`, so this is a sign flip of `πi`, not the binary contraction in hit 1). This still happens after `logexpand: false`.

```
domain: complex;
declare(z, complex);
logexpand: false;
log(1/z);
```

Maxima output: `-log(z)`

Witness `z0 = -1`.

| form | value |
| --- | --- |
| `rectform(log(1/(-1)))` | `%i*%pi` |
| `rectform(log(-1))` | `%i*%pi` |
| `rectform(subst(z=-1, log(1/z)))` | `-(%i*%pi)` |
| flint `acb(-1).log()` | `π i` |

Direct evaluation of the number `log(1/(-1))` is `+π i`. Substitution into the rewritten expression yields `-π i`.

## 7. Giac `simplify`: `ln(x^2) = 2*ln(x)`

Class: principal logarithm, integer power pulled out of `ln`. `powexpand` was not used.

```
complex_mode:=1;
simplify(ln(x^2)-2*ln(x));
```

Giac output: `0`

Witness `x0 = -1`.

| form | value |
| --- | --- |
| `subst(ln(x^2)-2*ln(x), x, -1)` | `-2*i*pi` |
| simplified value | `0` |
| `evalf(ln(-1))` | `3.14159265359*i` |
| `evalf(ln(1))` | `0.0` |
| flint `2*acb(-1).log()` | `2*pi*i` |

Giac's own substitution of the unsimplified expression is already `-2*i*pi`.

## 8. Giac `normal` / `simplify`: `sqrt(x^2) = x`

Class: principal square root of a square, rewritten to the identity. Not a logarithm identity. Maxima does not do this: `subst(z=-1, sqrt(z^2))` is `1` there.

```
complex_mode:=1;
normal(sqrt(x^2));
simplify(sqrt(x^2));
```

Giac output (both): `x`

Witness `x0 = -1`.

| form | value |
| --- | --- |
| `subst(sqrt(x^2), x, -1)` | `-1` |
| `evalf(sqrt((-1)^2))` | `1.0` |
| `evalf(sqrt(1))` | `1.0` |
| flint `acb(1).sqrt()` | `1` |

Same rewrite, seen from the left limit: `limit(sqrt(x^2)/x, x, 0, -1)` returns `1`. The true limit of `|x|/x` as `x → 0-` is `-1`. Sample: flint `(acb(-1)/1000)` gives `sqrt(x^2)/x = -1`.

Corollary, same square-root rewrite: `simplify(sqrt(-x^2))` returns `i*x`. At `x=-1` that is `-i`, while `subst(sqrt(-x^2), x, -1)` is `i` and `evalf(sqrt(-1))` is `i`.

## 9. Giac `simplify`: `sqrt(x)*sqrt(1/x) = 1`

Class: product rule for principal square roots. Distinct from hit 8. `sqrt(x)*sqrt(x)` equals `x` (true at `x=-1`, value `-1`). The identity used here is the reciprocal product.

```
complex_mode:=1;
simplify(sqrt(x)*sqrt(1/x));
```

Giac output: `1`

Witness `x0 = -1`.

| form | value |
| --- | --- |
| `subst(sqrt(x)*sqrt(1/x), x, -1)` | `1` |
| `evalf(sqrt(-1)*sqrt(-1))` | `-1.0` |
| flint `acb(-1).sqrt()*acb(-1).sqrt()` | `-1` |

## 10. Giac `simplify(ln(exp(x)))` returns `x`

Class: `ln(exp(x)) = x` outside the principal strip. Direct numeric evaluation in Giac is correct; the symbolic rewrite is not. Distinct from hit 7, which is a power rule on `ln` of an algebraic expression rather than the inverse of `exp`.

```
complex_mode:=1;
simplify(ln(exp(x)));
```

Giac output: `x`

Witness `x0 = 4*i`.

| form | value |
| --- | --- |
| `evalf(subst(simplify(ln(exp(x))), x, 4*i))` | `4.0*i` |
| `evalf(ln(exp(4*i)))` | `-2.28318530718*i` |
| flint `acb(0,4).exp().log()` | `-2.28318530717959 i` |

`simplify(ln(exp(4*i)))` on the constant, without a symbol, stays unsimplified and `evalf` is correct. The bug is the symbolic identity.

## 11. FriCAS `normalize` sends `log(z^2)-2*log(z)` to `0`

Class: same principal-log power rule as hit 7, different system and command. `simplify` does not cancel this expression; `normalize` does. `complexElementary` leaves it unchanged.

```
normalize(log(z^2) - 2*log(z));
```

FriCAS output: `0`

Witness `z0 = -1`.

| form | value |
| --- | --- |
| `eval(log(z^2)-2*log(z), z=-1)` | `-2 log(-1)` |
| `log(-1::Complex Float)` | `3.1415926535897932385 %i` |
| `(-2*log(-1))::Complex Float` | `-6.2831853071795864769 %i` |
| normalized value | `0` |
| flint `acb(1).log() - 2*acb(-1).log()` | `-2*pi*i` |

## 12. FriCAS `rootSimp(sqrt(z^2))` returns `z`

Class: principal square root of a square. `simplify(sqrt(z^2))` stays `sqrt(z^2)`. `rootSimp` rewrites it. FriCAS's own `eval` of the two forms disagrees. The left-hand limit is computed correctly (`limit(sqrt(z^2)/z, z=0, "left")` is `-1`), so this is `rootSimp`, not the limit engine.

```
rootSimp(sqrt(z^2));
```

FriCAS output: `z`

Witness `z0 = -1`.

| form | value |
| --- | --- |
| `eval(sqrt(z^2), z=-1)` | `1` |
| `eval(rootSimp(sqrt(z^2)), z=-1)` | `-1` |
| flint `acb(1).sqrt()` | `1` |

---

## Further confirmed, same standard

These passed the same two checks. They are separated so the numbered list stays at 12.

### F1. FriCAS `rootSimp(sqrt(z)*sqrt(1/z))` returns `1`

Class: square-root product rule, sibling of hit 2 and hit 9, in FriCAS.

```
rootSimp(sqrt(z)*sqrt(1/z));
```

Output: `1`

Witness `z0 = -1`.

| form | value |
| --- | --- |
| `eval(sqrt(z)*sqrt(1/z), z=-1)` | `-1` |
| `eval(rootSimp(sqrt(z)*sqrt(1/z)), z=-1)` | `1` |
| flint | `-1` |

### F2. FriCAS `simplify` / `complexElementary` of `log(exp(z))` returns `z`

Class: sibling of hits 4 and 10.

```
simplify(log(exp(z)));
complexElementary(log(exp(z)));
```

Both output: `z`

Witness `z0 = 4*%i`.

| form | value |
| --- | --- |
| `eval(simplify(log(exp(z))), z=4*%i)` | `4 %i` |
| `eval(log(exp(z)), z=4*%i)` | `4 %i` |
| `log(exp(4.0*%i))` | `-2.2831853071795864769 %i` |
| flint `acb(0,4).exp().log()` | `-2.28318530717959 i` |

The exact call `log(exp(4*%i))` stays unevaluated (`log(%e^(4%i))`). The float call is the principal value. Forcing the symbolic identity and then substituting `4*i` produces `4*i`.

### F3. Giac `simplify(ln(-x)-ln(x))` returns the constant `i*pi`

Class: quotient rule for `ln`, collapsed to `ln(-1)`. Distinct from hit 7: substitution of the unsimplified difference is already the true value, and that value is the opposite constant, not zero.

```
complex_mode:=1;
simplify(ln(-x)-ln(x));
```

Output: `i*pi`

Witness `x0 = -1`.

| form | value |
| --- | --- |
| `subst(ln(-x)-ln(x), x, -1)` | `-i*pi` |
| `evalf(ln(1)-ln(-1))` | `-3.14159265359*i` |
| simplified value | `i*pi` |
| flint `acb(1).log()-acb(-1).log()` | `-π i` |

For `x>0` the constant `i*π` is right. For `x=-1` it is the wrong sign.

### F4. Giac `integrate(1/(x-1), x, 0, 2)` returns `0`

Class: definite integral straight through a non-integrable pole. No principal-value warning on stdout or stderr (`complex_mode:=1`).

```
complex_mode:=1;
integrate(1/(x-1), x, 0, 2);
```

Output: `0`

The improper integral diverges. The principal logarithm antiderivative does not give 0 either:

| form | value |
| --- | --- |
| `evalf(ln(1)-ln(-1))` | `-3.14159265359*i` |
| flint `acb(1).log()-acb(-1).log()` | `-π i` |
| Giac definite integral | `0` |

`0` is the cancellation of `ln|x-1|` at the endpoints. That cancellation crosses the pole at `x=1`.

## What was tried and was right

Recorded so they are not re-filed as bugs.

- Maxima `limit(sqrt(x^2)/x, x, 0, minus)` is `-1`. `integrate(sqrt(x^2), x, -1, 1)` is `1`. `integrate(sqrt(x), x, -1, 1)` is `2/3 + (2/3)*%i`, matching the principal antiderivative. `(-1)^(3/2)` is `-%i`. `acos(cos(4))` is `2*%pi-4`. `atan(tan(4))` is `4-%pi`. `solve(sqrt(z)+1=0, z)` stays unsolved rather than returning `z=1`. `conjugate(log(-1))-log(-1)` is `-2*%i*%pi`, which is the true cut discrepancy, not a bogus simplification to 0.
- Giac `evalf((-8)^(1/3))` is `1+1.732...*i` (principal). `solve(x^(1/3)+2=0, x)` is `[]`. `solve` of `sqrt(x)=-1` is `[]`. `arg((-1)*(-1))` is `0`, and the simplified `arg(x*y)` formula also evaluates to `0` at `(-1,-1)`. `acos(cos(4))` matches `2π-4`. `integrate(sqrt(x), x, -1, 1)` is `(2+2*i)/3`. `integrate(1/x, x, -2, -1)` is `-ln(2)`.
- FriCAS `limit(sqrt(z^2)/z, z=0, "left")` is `-1`. `sqrt(-1::Complex Float)` is `%i`. `D(sqrt(z^2), z)` stays `z/sqrt(z^2)` rather than `1`.

---

## Disposition (checked 2026-11-28)

Checked against `FINDINGS.md`, `TRIAGE.md`, `HORSESHIT.md`, `lean/CasAudit/**`, `src/casaudit/gen_branch_cuts.py` and `repros/verify_findings.py`.

| # | Lead in this report | Disposition |
|---|---|---|
| 1 | Maxima `logcontract(log(z)+log(z))` → `log(z^2)`, `z = -1` | rejected: documented formal contraction, recorded in `TRIAGE.md` (Maxima `logcontract` rows) and the header of `lean/CasAudit/Findings/BranchCuts.lean`; the command was dropped from the runner action lists |
| 2 | Maxima `rootscontract(sqrt(z)*sqrt(1/z))` → `1`, `z = -1` | rejected: documented formal contraction, recorded in `TRIAGE.md` (Maxima `rootscontract` rows) and the header of `lean/CasAudit/Findings/BranchCuts.lean`; the command was dropped from the runner action lists |
| 3 | Maxima `carg(z*w)` → `carg(z)+carg(w)`, `z = w = -1` | became F11 (`f11_maxima_sage_carg_mul_false`, `f11_arg_mul_locus`). The ledger uses the off-cut witness `z = w = -2+i`; its provenance is the generator. |
| 4 | Maxima `rectform(log(exp(4*%i)))` → `4*%i` against `(4-2π)i` | not followed up |
| 5 | Maxima `solve(log(z) = 3*%i*%pi, z)` → `[z = -1]` | became F19, Maxima half (`f19_sympy_solveset_log_range_false`). The ledger uses the target `2πi` and credits GPT-6.2 Astra. |
| 6 | Maxima `log(1/z)` → `-log(z)` with `domain: complex` and `logexpand: false`, `z = -1` | became F12, Maxima half (`f12_maxima_giac_log_inv_neg_false`, `f12_log_inv_locus`); the ledger row records that the rewrite survives `logexpand:false` and `domain:complex`. The ledger's provenance column credits Grok with the Giac half of F12 (`ln(1/x)`, `usual.cc` 473), which is record 11 of `reviews/04` and is not in this report. |
| 7 | Giac `simplify(ln(x^2)-2*ln(x))` → `0` under `complex_mode:=1`, `x = -1` | became F07, Giac half (`f07_fricas_giac_log_sq_interior_false`, `f07_log_sq_locus`). The ledger uses `assume(z,complex)` and the off-cut witness `z = -2+i`. |
| 8 | Giac `normal(sqrt(x^2))` and `simplify(sqrt(x^2))` → `x` under `complex_mode:=1`, `x = -1`; `limit(sqrt(x^2)/x, x, 0, -1)` → `1`; `simplify(sqrt(-x^2))` → `i*x` | not followed up |
| 9 | Giac `simplify(sqrt(x)*sqrt(1/x))` → `1` under `complex_mode:=1`, `x = -1` | not followed up |
| 10 | Giac `simplify(ln(exp(x)))` → `x` under `complex_mode:=1`, `x = 4i` | not followed up (the generator template `log_exp_z` submits this input; no ledger entry) |
| 11 | FriCAS `normalize(log(z^2)-2*log(z))` → `0`, `z = -1` | became F07, FriCAS half (`f07_fricas_giac_log_sq_interior_false`, `ast_f07_refutes_offcut`). Correction: the ledger classifies the FriCAS half as Class III (a coherent logarithm kernel in the Risch tower), not as a wrong value. Ledger provenance: generator. |
| 12 | FriCAS `rootSimp(sqrt(z^2))` → `z`, `z = -1` | not followed up in waves one and two; taken up in wave three |
| F1 | FriCAS `rootSimp(sqrt(z)*sqrt(1/z))` → `1`, `z = -1` | not followed up under this input. `TRIAGE.md` classifies the FriCAS `rootSimp` radical rows as documented formal algebraic radical extraction. |
| F2 | FriCAS `simplify(log(exp(z)))` and `complexElementary(log(exp(z)))` → `z`, `z = 4i` | not followed up (the generator template `log_exp_z` submits this input; no ledger entry) |
| F3 | Giac `simplify(ln(-x)-ln(x))` → `i*pi` under `complex_mode:=1`, `x = -1` (true value `-i*pi`) | not followed up |
| F4 | Giac `integrate(1/(x-1), x, 0, 2)` → `0` (divergent integral through the pole at `x = 1`) | not followed up in waves one and two; taken up in wave three |

The ledger's provenance column also credits Grok with F13, F14 and F15. Those three leads are records 13, 14 and 12 of `reviews/04` and do not appear in this report.
