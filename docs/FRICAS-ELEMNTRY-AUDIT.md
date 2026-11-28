# FriCAS 1.4.0 inverse-composition audit

All 72 branches occur in the installed `elemntry.spad`. FriCAS reproduced every extracted right-hand side with a symbolic generator in both `Expression(Integer)` and `Expression(Complex(Integer))`. The source signature requires `F : Join(FunctionSpace R, RadicalCategory)`. The column proofs quantify over either choice of the one radical shared by all six entries, including the generic root in the quadratic function field. The analytic proofs use the principal complex logarithm and square root. The two readings give different answers.

| Reading | Verdict |
|---|---|
| Algebraic, 12 columns | Eleven satisfy every defining relation. In the `acoth` column, lines 516 and 571 both need a sign change if the `cosh` and `sech` entries are retained. |
| Principal, FriCAS numerical convention | 48 rules hold throughout their stated domain. Each of the other 24 has a proved correction, an exact guard, and a live ground-value discrepancy. |
| Principal, DLMF cotangent convention | Four additional `acot` rules require a guard. The other two are invariant under the angle difference of π. |

For example, with `k² = y² − 1`, FriCAS emits `sinh = −1/k`, `cosh = y/k`, and `coth = y`. On **every** regular specialization, division of the first two coordinates in `cosh/sinh` gives `−y ≠ y`. Stripping the two minus signs gives a consistent algebraic column. Principal evaluation also needs the oriented kernel below. Negating the `cosh` and `sech` entries instead would give the other algebraically consistent choice of orientation. [Algebraic certificates](../lean/CasAudit/FriCAS/ElemntryKernel.lean)

## Analytic conventions and patch notation

Write `r(w) = exp(log(w)/2)` for nonzero `w`, with `r(0) = 0` and `arg ∈ (−π,π]`. Let `H(w)` mean `Re w > 0` or `Re w = 0 ∧ Im w ≥ 0`. For either root of a quadratic, this half-plane test selects the principal root, including its value on the cut. The following products are directly evaluable patch expressions. In the table, each guard uses only the input and these radicals. [Root selection and coordinate proofs](../lean/CasAudit/FriCAS/Principal.lean)

| Symbol | Expression |
|---|---|
| S | `y r(1 − (1/y)²)` |
| B | `r(y + 1) r(y − 1)` |
| E | `y r(1/y + 1) r(1/y − 1)` |
| C | `y r((1/y)² + 1)` |
| T | `y r(1 + (1/y)²)` (the same value as C) |

For the four conditional `asech` rows, the half-plane test H(E) simplifies to **every nonreal input and every regular real input ≥ −1**. Their failure set is exactly the real ray `y < −1`. The other 20 conditional FriCAS rows have witnesses strictly off the cuts. The two simplification certificates are `sechRoot_side_nonreal` and `sechRoot_side_real`.

For example, at `y = −2`, S equals `−√3`. The guard H(S) fails at line 347. The emitted `sqrt(y²−1)/y` gives `−√3/2`, and the patch `S/y` gives the numerical composition’s `+√3/2`.

The trigonometric definitions are `asin z = −i log(iz + r(1−z²))`, `acos z = π/2 − asin z`, and Mathlib's `atan z = −(i/2) log((1+iz)/(1−iz))`. Reciprocal arguments define `asec = acos(1/z)` and `acsc = asin(1/z)`. FriCAS uses `acot = π/2 − atan z` on the open arctangent domain. DLMF uses `atan(1/z)`. At `−2` the two angles are about 2.678 and −0.464 respectively. The table gives both readings in that column. [DLMF §4.23](https://dlmf.nist.gov/4.23)

The hyperbolic definitions are `asinh z = log(z + r(z²+1))`, `acosh z = log(z + B)`, and `atanh z = (log(1+z) − log(1−z))/2`. Their reciprocal-argument versions define `acsch`, `asech`, and `acoth`, respectively. B takes a separate principal square root of each linear factor. [DLMF §4.37](https://dlmf.nist.gov/4.37)

**Domain.** Each row assumes its inverse exists and its outer function and RHS have no poles. Reciprocal arguments require `y ≠ 0`, and `atanh(w)` requires `w ≠ ±1`. For `atan(w)` the open domain is `(1+iw)/(1−iw) ∈ slitPlane`, equivalently `Re w ≠ 0` or `−1 < Im w < 1`. Apply it at `w=y` for FriCAS `acot` and at `w=1/y` for DLMF `acot`. This matters on the imaginary cuts. At `−2i` the FriCAS and Mathlib arctangents have opposite real parts. The other pair identities use the specified logarithmic closures. They include regular cut values such as `asech(−2)`. The complex quantifier includes real inputs via the usual embedding. On the real-valued domain of an inverse this also gives the real-argument identity. Every guard in the table is relative to the corresponding row domain. The Lean theorem states its denominators explicitly.

**Certificates.** Prefix each theorem name with `CasAudit.FriCAS.`. The algebraic certificate for each column is `<inner>_kernel`, except for `acoth_kernel_false`, `acoth_contradiction`, and `acoth_kernel_repaired`. “Kept” marks an entry preserved by that two-sign repair. “Keep” in the patch column means the displayed source RHS already works. For conditional entries the named analytic theorem proves both the corrected identity and the equivalence with the guard. The corresponding concrete inequality has suffix `_witness`. [Trig theorems](../lean/CasAudit/FriCAS/ElemntryTrig.lean) · [Hyperbolic theorems](../lean/CasAudit/FriCAS/ElemntryHyp.lean)

## Trigonometric rules

| SPAD line | Composition | SPAD RHS | Algebraic | Principal | Exact guard | Patch | Theorem |
|---:|---|---|---|---|---|---|---|
| 343 | `sin(asin(y))` | `y` | Pass | Sound | All | Keep | `sin_asin` |
| 344 | `sin(acos(y))` | `sqrt(1 - y^2)` | Pass | Sound | All | Keep | `sin_acos` |
| 345 | `sin(atan(y))` | `y / sqrt(1 + y^2)` | Pass | Sound | All | Keep | `sin_atan` |
| 346 | `sin(acot(y))` | `inv sqrt(1 + y^2)` | Pass | Sound / conditional | All / H(T) | Keep / `1/T` | `sin_acot` / `sin_acot_dlmf` |
| 347 | `sin(asec(y))` | `sqrt(y^2 - 1) / y` | Pass | Conditional | H(S) | `S / y` | `sin_asec` |
| 348 | `sin(acsc(y))` | `inv y` | Pass | Sound | All | Keep | `sin_acsc` |
| 362 | `cos(asin(y))` | `sqrt(1 - y^2)` | Pass | Sound | All | Keep | `cos_asin` |
| 363 | `cos(acos(y))` | `y` | Pass | Sound | All | Keep | `cos_acos` |
| 364 | `cos(atan(y))` | `inv sqrt(1 + y^2)` | Pass | Sound | All | Keep | `cos_atan` |
| 365 | `cos(acot(y))` | `y / sqrt(1 + y^2)` | Pass | Sound / conditional | All / H(T) | Keep / `y / T` | `cos_acot` / `cos_acot_dlmf` |
| 366 | `cos(asec(y))` | `inv y` | Pass | Sound | All | Keep | `cos_asec` |
| 367 | `cos(acsc(y))` | `sqrt(y^2 - 1) / y` | Pass | Conditional | H(S) | `S / y` | `cos_acsc` |
| 381 | `tan(asin(y))` | `y / sqrt(1 - y^2)` | Pass | Sound | All | Keep | `tan_asin` |
| 382 | `tan(acos(y))` | `sqrt(1 - y^2) / y` | Pass | Sound | All | Keep | `tan_acos` |
| 383 | `tan(atan(y))` | `y` | Pass | Sound | All | Keep | `tan_atan` |
| 384 | `tan(acot(y))` | `inv y` | Pass | Sound | All | Keep | `tan_acot` / `tan_acot_dlmf` |
| 385 | `tan(asec(y))` | `sqrt(y^2 - 1)` | Pass | Conditional | H(S) | `S` | `tan_asec` |
| 386 | `tan(acsc(y))` | `inv sqrt(y^2 - 1)` | Pass | Conditional | H(S) | `1/S` | `tan_acsc` |
| 398 | `cot(asin(y))` | `sqrt(1 - y^2) / y` | Pass | Sound | All | Keep | `cot_asin` |
| 399 | `cot(acos(y))` | `y / sqrt(1 - y^2)` | Pass | Sound | All | Keep | `cot_acos` |
| 400 | `cot(atan(y))` | `inv y` | Pass | Sound | All | Keep | `cot_atan` |
| 401 | `cot(acot(y))` | `y` | Pass | Sound | All | Keep | `cot_acot` / `cot_acot_dlmf` |
| 402 | `cot(asec(y))` | `inv sqrt(y^2 - 1)` | Pass | Conditional | H(S) | `1/S` | `cot_asec` |
| 403 | `cot(acsc(y))` | `sqrt(y^2 - 1)` | Pass | Conditional | H(S) | `S` | `cot_acsc` |
| 415 | `sec(asin(y))` | `inv sqrt(1 - y^2)` | Pass | Sound | All | Keep | `sec_asin` |
| 416 | `sec(acos(y))` | `inv y` | Pass | Sound | All | Keep | `sec_acos` |
| 417 | `sec(atan(y))` | `sqrt(1 + y^2)` | Pass | Sound | All | Keep | `sec_atan` |
| 418 | `sec(acot(y))` | `sqrt(1 + y^2) / y` | Pass | Sound / conditional | All / H(T) | Keep / `T / y` | `sec_acot` / `sec_acot_dlmf` |
| 419 | `sec(asec(y))` | `y` | Pass | Sound | All | Keep | `sec_asec` |
| 420 | `sec(acsc(y))` | `y / sqrt(y^2 - 1)` | Pass | Conditional | H(S) | `y / S` | `sec_acsc` |
| 434 | `csc(asin(y))` | `inv y` | Pass | Sound | All | Keep | `csc_asin` |
| 435 | `csc(acos(y))` | `inv sqrt(1 - y^2)` | Pass | Sound | All | Keep | `csc_acos` |
| 436 | `csc(atan(y))` | `sqrt(1 + y^2) / y` | Pass | Sound | All | Keep | `csc_atan` |
| 437 | `csc(acot(y))` | `sqrt(1 + y^2)` | Pass | Sound / conditional | All / H(T) | Keep / `T` | `csc_acot` / `csc_acot_dlmf` |
| 438 | `csc(asec(y))` | `y / sqrt(y^2 - 1)` | Pass | Conditional | H(S) | `y / S` | `csc_asec` |
| 439 | `csc(acsc(y))` | `y` | Pass | Sound | All | Keep | `csc_acsc` |

## Hyperbolic rules

| SPAD line | Composition | SPAD RHS | Algebraic | Principal | Exact guard | Patch | Theorem |
|---:|---|---|---|---|---|---|---|
| 513 | `sinh(asinh(y))` | `y` | Pass | Sound | All | Keep | `sinh_asinh` |
| 514 | `sinh(acosh(y))` | `sqrt(y^2 - 1)` | Pass | Conditional | H(B) | `B` | `sinh_acosh` |
| 515 | `sinh(atanh(y))` | `y / sqrt(1 - y^2)` | Pass | Sound | All | Keep | `sinh_atanh` |
| 516 | `sinh(acoth(y))` | `- inv sqrt(y^2 - 1)` | **Sign** | Conditional | H(−S) | `1/S` | `sinh_acoth` |
| 517 | `sinh(asech(y))` | `sqrt(1 - y^2) / y` | Pass | Conditional | H(E) | `E / y` | `sinh_asech` |
| 518 | `sinh(acsch(y))` | `inv y` | Pass | Sound | All | Keep | `sinh_acsch` |
| 524 | `cosh(asinh(y))` | `sqrt(y^2 + 1)` | Pass | Sound | All | Keep | `cosh_asinh` |
| 525 | `cosh(acosh(y))` | `y` | Pass | Sound | All | Keep | `cosh_acosh` |
| 526 | `cosh(atanh(y))` | `inv sqrt(1 - y^2)` | Pass | Sound | All | Keep | `cosh_atanh` |
| 527 | `cosh(acoth(y))` | `y / sqrt(y^2 - 1)` | Kept | Conditional | H(S) | `y / S` | `cosh_acoth` |
| 528 | `cosh(asech(y))` | `inv y` | Pass | Sound | All | Keep | `cosh_asech` |
| 529 | `cosh(acsch(y))` | `sqrt(y^2 + 1) / y` | Pass | Conditional | H(C) | `C / y` | `cosh_acsch` |
| 535 | `tanh(asinh(y))` | `y / sqrt(y^2 + 1)` | Pass | Sound | All | Keep | `tanh_asinh` |
| 536 | `tanh(acosh(y))` | `sqrt(y^2 - 1) / y` | Pass | Conditional | H(B) | `B / y` | `tanh_acosh` |
| 537 | `tanh(atanh(y))` | `y` | Pass | Sound | All | Keep | `tanh_atanh` |
| 538 | `tanh(acoth(y))` | `inv y` | Kept | Sound | All | Keep | `tanh_acoth` |
| 539 | `tanh(asech(y))` | `sqrt(1 - y^2)` | Pass | Conditional | H(E) | `E` | `tanh_asech` |
| 540 | `tanh(acsch(y))` | `inv sqrt(y^2 + 1)` | Pass | Conditional | H(C) | `1/C` | `tanh_acsch` |
| 546 | `coth(asinh(y))` | `sqrt(y^2 + 1) / y` | Pass | Sound | All | Keep | `coth_asinh` |
| 547 | `coth(acosh(y))` | `y / sqrt(y^2 - 1)` | Pass | Conditional | H(B) | `y / B` | `coth_acosh` |
| 548 | `coth(atanh(y))` | `inv y` | Pass | Sound | All | Keep | `coth_atanh` |
| 549 | `coth(acoth(y))` | `y` | Kept | Sound | All | Keep | `coth_acoth` |
| 550 | `coth(asech(y))` | `inv sqrt(1 - y^2)` | Pass | Conditional | H(E) | `1/E` | `coth_asech` |
| 551 | `coth(acsch(y))` | `sqrt(y^2 + 1)` | Pass | Conditional | H(C) | `C` | `coth_acsch` |
| 557 | `sech(asinh(y))` | `inv sqrt(y^2 + 1)` | Pass | Sound | All | Keep | `sech_asinh` |
| 558 | `sech(acosh(y))` | `inv y` | Pass | Sound | All | Keep | `sech_acosh` |
| 559 | `sech(atanh(y))` | `sqrt(1 - y^2)` | Pass | Sound | All | Keep | `sech_atanh` |
| 560 | `sech(acoth(y))` | `sqrt(y^2 - 1) / y` | Kept | Conditional | H(S) | `S / y` | `sech_acoth` |
| 561 | `sech(asech(y))` | `y` | Pass | Sound | All | Keep | `sech_asech` |
| 562 | `sech(acsch(y))` | `y / sqrt(y^2 + 1)` | Pass | Conditional | H(C) | `y / C` | `sech_acsch` |
| 568 | `csch(asinh(y))` | `inv y` | Pass | Sound | All | Keep | `csch_asinh` |
| 569 | `csch(acosh(y))` | `inv sqrt(y^2 - 1)` | Pass | Conditional | H(B) | `1/B` | `csch_acosh` |
| 570 | `csch(atanh(y))` | `sqrt(1 - y^2) / y` | Pass | Sound | All | Keep | `csch_atanh` |
| 571 | `csch(acoth(y))` | `- sqrt(y^2 - 1)` | **Sign** | Conditional | H(−S) | `S` | `csch_acoth` |
| 572 | `csch(asech(y))` | `y / sqrt(1 - y^2)` | Pass | Conditional | H(E) | `y / E` | `csch_asech` |
| 573 | `csch(acsch(y))` | `y` | Pass | Sound | All | Keep | `csch_acsch` |

## Reproduction and scope

The source used for these line numbers has SHA-256 `4c3111f76e9374b1c921e1467ade23e6cac15302d8ac492199767d55a827979e`. Run the extractor with the FriCAS 1.4.0 executable on `PATH`. It prints source line, outer and inner functions, guard, and literal RHS as JSON. Replay checks each live symbolic expression against the parsed RHS and requires one success marker per domain and source row.

```sh
python3 src/casaudit/extract_fricas_elemntry.py --spad-path "$SPAD_PATH" --verify
cd lean
lake build CasAudit.FriCAS.ElemntryTrig CasAudit.FriCAS.ElemntryHyp
```

For a ground discrepancy, construct the input in `Complex(Float)` *before* calling the inner function. Separately construct the symbolic composition, substitute, and coerce the resulting expression. For example, the following two outputs at line 517 are approximately `+0.8660254 i` and `−0.8660254 i`.

```text
z: Expression Complex Integer := 'z
x: Complex Float := -2.0
sinh(asech(x))
eval(sinh(asech(z)), z=x)::Complex(Float)
```

The same four-line recipe reproduces every conditional FriCAS row. Use `complex(-2.0,1.0)` for the four `acosh` rows, `2.0` for lines 516 and 571, and `-2.0` for the remaining 18. Every observed absolute difference exceeded 0.1. The four additional DLMF `acot` witnesses also use `−2` and compare against `atan(1/x)`.

Numerical branch probes checked all twelve inverse definitions in all four quadrants at `±2 ± i`, and checked agreement between `Float` and `Complex(Float)` at a regular real point for each inverse (tolerance 10⁻¹⁴). The real probes used ½ for `asin`, `acos`, and `asech`, −½ for `atanh`, 2 for `acosh`, and −2 for the remaining seven inverses. These probes test the installed executable. The universal statements are about the explicitly defined Lean functions. Lean checks the mathematical identities and witnesses. The extractor and live replay establish which expressions FriCAS emits.

The adjacent `iexp` guard on `oplog` is at line **605** and returns `first argument kernel x`. Live symbolic evaluation gives `z` for `exp(log(z))`. For a nonzero logarithm argument this is Mathlib's `Complex.exp_log`. It lies outside the 72 entries. The converse composition `log(exp z)` has a different domain condition.
