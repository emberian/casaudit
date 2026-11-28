# Independent review: FriCAS inverse compositions and Liouville certificates

## Overall verdict

I found no material mathematical error in the reviewed developments.

- The algebraic FriCAS audit is correctly formulated: eleven source columns satisfy the full six-coordinate relations, and the `acoth` column has a branch-independent sign contradiction. The proposed two-sign repair is consistent.
- Under the explicitly defined principal complex functions and stated row domains, the **48 sound / 24 conditional** split is exact, not merely a collection of counterexamples. Every conditional row has a corrected value and an if-and-only-if root-side guard. The four additional guarded DLMF-`acot` rows are also correctly identified.
- The four conditional `asech` rows fail precisely at real inputs `x < -1`; there are no nonreal failures. The endpoint `-1` is not a failure.
- The two Liouville certificates correctly prove non-elementarity for every characteristic-zero constant field `k`, in finite elementary differential towers with no new constants. Starting the formal tower at `k(x,t)` is not an unfair restriction for the stated integrands. The documentation’s base-change from a classical tower over `k(x)` is mathematically sound under its stated hypotheses, although that base-change is not itself formalized in Lean.

Two scope qualifications matter. First, `AtanOpen` deliberately proves the arctangent rows only on the open complement of the imaginary-axis cuts, not at FriCAS’s additional closed-form boundary evaluations. This is disclosed in the audit document, so it is not a silent exclusion. Second, agreement of the Lean functions with FriCAS’s numerical conventions is established by the extractor/replay and numerical probes, not by the Lean proofs themselves.

This was a read-only source and mathematical review. I did not run a build or rerun either CAS. The reviewed files contain `#assert_trust kernel` annotations and no visible `sorry`, `admit`, or added axioms, but this review is not a fresh compilation check.

## 1. FriCAS: the twelve algebraic kernel columns

### The relations are complete

[`Column`](lean/CasAudit/FriCAS/ElemntryKernel.lean#L18) contains exactly the expected five defining relations:

- the trigonometric conic `c²+s²=1`, or hyperbolic conic `c²-s²=1`;
- `t=s/c` and `ct=c/s`;
- `sc=c⁻¹` and `cs=s⁻¹`.

[`InverseColumn`](lean/CasAudit/FriCAS/ElemntryKernel.lean#L23) additionally selects `s`, `c`, `t`, `ct`, `sc`, or `cs` according to the inverse operation and equates that coordinate with `y`. Thus the proofs do not merely check the conic or a subset of convenient entries: they check all six source coordinates and the inverse-coordinate condition.

The eleven successful kernels use one shared `k` and the appropriate quadratic equation. This correctly represents either radical specialization at a regular input as well as the generic quadratic function-field root. The nonzero assumptions on `y` and `k` are the regularity conditions needed for all six entries to coexist; they are not vacuous.

### The `acoth` contradiction is independent of the radical

For the source column, the sine and cosine coordinates are `s=-k⁻¹` and `c=y/k`, while the cotangent coordinate is asserted to be `ct=y`. But

```text
c/s = (y/k)/(-k⁻¹) = -y.
```

Consequently `ct=c/s` would imply `y=-y`. In characteristic zero, `y≠0` makes this impossible. This is exactly what [`acoth_contradiction`](lean/CasAudit/FriCAS/ElemntryKernel.lean#L86) and [`acoth_kernel_false`](lean/CasAudit/FriCAS/ElemntryKernel.lean#L96) prove.

No equation for `k`, choice of square root, or analytic branch is used. The contradiction therefore applies to both roots and to the generic algebraic root. The source `tanh` coordinate is inconsistent as well, but one contradiction suffices. [`acoth_kernel_repaired`](lean/CasAudit/FriCAS/ElemntryKernel.lean#L103) verifies that removing the minus signs from the `sinh` and `csch` entries gives a fully consistent column. Negating `cosh` and `sech` instead would give the opposite consistent orientation, as the audit document says.

### Extractor scope

The [extractor](src/casaudit/extract_fricas_elemntry.py#L27) constructs the full expected set of 72 `(outer,inner)` pairs and rejects duplicates, unexpected branches, and missing branches. Its [replay](src/casaudit/extract_fricas_elemntry.py#L50) substitutes the symbolic generator into each extracted right-hand side in both integer and complex-integer expression domains. This is good evidence that the parsed table and emitted symbolic expressions agree. It does not, by itself, prove which numerical principal branch FriCAS uses; that part comes from the separately documented numerical convention checks.

## 2. FriCAS: principal-branch definitions and all 72 rows

### Definitions and root selection

The definitions in [`Principal.lean`](lean/CasAudit/FriCAS/Principal.lean#L53) match the intended conventions:

- DLMF: `acot z = atan(z⁻¹)`, `asec z = acos(z⁻¹)`, `acsc z = asin(z⁻¹)`;
- FriCAS: `acot z = π/2 - atan z` on the stated arctangent domain;
- hyperbolic reciprocal functions: `acoth z = atanh(z⁻¹)`, `asech z = acosh(z⁻¹)`, and `acsch z = asinh(z⁻¹)`.

The underlying `asin`, `acos`, `asinh`, `acosh`, and `atanh` formulas are the standard principal-logarithm formulas in [DLMF §4.23](https://dlmf.nist.gov/4.23) and [DLMF §4.37](https://dlmf.nist.gov/4.37). In particular, `acoshRoot z = R(z+1)R(z-1)` uses separate principal roots of the two linear factors, rather than indiscriminately replacing their product by `R(z²-1)`. This distinction is essential and is handled correctly.

`R` is the complex principal square root. [`root_eq_iff`](lean/CasAudit/FriCAS/Principal.lean#L41) proves that, among the two solutions of `v²=p`, `RootSide v` selects exactly `v=R p`, including the zero root and the negative-real-axis closure. This makes every subsequent guard an exact branch test.

DLMF itself regards inverse functions as two-valued on their cuts. The Lean definitions choose the closure supplied by the principal complex logarithm; comparisons on cuts must therefore refer to that explicit closure, as this audit does.

### Exact count

For the FriCAS `acot` convention, the 72 rows split as follows:

| Inner inverse | Unconditional rows | Root-side-conditional rows |
| --- | ---: | ---: |
| `asin`, `acos`, `atan`, `acot` | 24 | 0 |
| `asec`, `acsc` | 4 | 8 |
| `asinh`, `atanh` | 12 | 0 |
| `acosh`, `acoth`, `asech`, `acsch` | 8 | 16 |
| **Total** | **48** | **24** |

The count is mathematically justified by the theorem statements, not just by evaluation at witnesses. The conditional families use these oriented roots:

| Root | Definition | Main use |
| --- | --- | --- |
| `S` | `z R(1-z⁻²)` | `asec`, `acsc`, and `acoth` |
| `B` | `R(z+1)R(z-1)` | `acosh` |
| `E` | `z acoshRoot(z⁻¹)` | `asech` |
| `C` | `z R(z⁻²+1)` | `acsch` |
| `T` | `z R(1+z⁻²)` | DLMF `acot`; equal to `C` |

For each conditional row, the first conjunct proves the corrected expression. The second proves that the original source expression agrees with it **if and only if** the relevant root lies in `RootSide`; the two signed `acoth` rows use `RootSide(-S)`. Representative statements are [`sin_acot_dlmf`](lean/CasAudit/FriCAS/ElemntryTrig.lean#L38), [`sin_asec`](lean/CasAudit/FriCAS/ElemntryTrig.lean#L55), [`sinh_acoth`](lean/CasAudit/FriCAS/ElemntryHyp.lean#L43), and [`sinh_asech`](lean/CasAudit/FriCAS/ElemntryHyp.lean#L60).

The witnesses are live points in the respective theorem domains: `-2` for the trigonometric and most hyperbolic failures, `-2+i` for `acosh`, and `+2` for the two signed `acoth` failures. Under the DLMF `acot` convention, `sin`, `cos`, `sec`, and `csc` need the additional `T` guard; `tan` and `cot` are invariant under the angle change. Nothing in the proofs supports extending the four DLMF guards to the FriCAS convention.

### Domain guards do not hide a counterexample

[`atanOpen_iff`](lean/CasAudit/FriCAS/Principal.lean#L344) proves

```text
AtanOpen z  ↔  Re z ≠ 0  or  -1 < Im z < 1.
```

This is exactly the open complement of the two imaginary arctangent cuts, including exclusion of the poles at `±i`. It does exclude regular boundary values where FriCAS can still evaluate a closed expression, and the audit explicitly notes that the FriCAS and Mathlib conventions can differ there. Therefore the 48/24 claim is exact **on the documented open arctangent domain**, but is not a claim about all those additional cut values.

The other guards have the expected meaning:

- reciprocal arguments require `z≠0`;
- `atanh z` requires `z≠±1`, and reciprocal `acoth` consequently excludes `z=0,±1`;
- denominator hypotheses exclude exactly the poles of the corresponding outer function or source right-hand side.

Several hypotheses are syntactically unused because Lean’s division and inverse are total. That does not make them mathematically vacuous: they delimit the source row’s meaningful domain, even when a junk-value equality might happen to remain true outside it. The `acoth` contradiction’s hypotheses are genuinely used.

### The `asech` failure set is exactly `x < -1`

The final hyperbolic module proves two strong classification results:

- [`sechRoot_side_nonreal`](lean/CasAudit/FriCAS/ElemntryHyp.lean#L425): if `Im z≠0`, then `RootSide(sechRoot z)` holds;
- [`sechRoot_side_real`](lean/CasAudit/FriCAS/ElemntryHyp.lean#L471): for nonzero real `x`, `RootSide(sechRoot x)` holds exactly when `-1≤x`.

The nonreal proof writes `E=2/(a/b+b/a)` with `a=R(z⁻¹+1)` and `b=R(z⁻¹-1)`, then proves the denominator has positive real part. The real proof handles `x<-1`, `x=-1`, `-1<x<0`, and `x>0` separately. Combining these with the four exact row equivalences proves that all nonreal inputs satisfy the original formulas and that the only real failures are on `(-∞,-1)`. The additional nonzero-root hypotheses on `coth` and `csch` only remove their pole points and do not change that failure set.

## 3. Liouville descent and the non-elementarity certificates

### Exact formal scope

Let `k` be an arbitrary characteristic-zero field with zero derivation, and give `k(x)` the ordinary derivation `x'=1`. In the two final theorems, the outer indeterminate `t` has:

- `t'=2xt` for `exp(x²)`;
- `t'=t` for `exp(x)/x`.

The certificates [`exp_x_sq_no_elementary_antiderivative`](lean/CasAudit/Liouville/Certificates.lean#L99) and [`exp_x_div_x_no_elementary_antiderivative`](lean/CasAudit/Liouville/Certificates.lean#L116) say, respectively, that no `w` in any admitted elementary extension `K` of `k(x,t)` has derivative `t` or `t/x`.

Here “admitted” has precise content. [`ElementaryStep`](lean/CasAudit/Liouville/Tower.lean#L14) is either a finite-dimensional algebraic extension or a transcendental rational-function presentation of a logarithmic or exponential adjunction with the correct differential equation. [`IsElementaryExtension`](lean/CasAudit/Liouville/Tower.lean#L70) is a finite composition of such steps, with compatible scalar towers and `ContainConstants` at every stage. Thus constants in every new field come from its immediate base; these are exactly finite elementary differential towers with no new constants, not towers permitting arbitrary new constants.

This is the right formal counterpart of Rosenlicht’s elementary-tower theorem. The algebraic-step descent uses Mathlib’s finite-dimensional Liouville instance, while [`ElementaryStep.isLiouville`](lean/CasAudit/Liouville/Tower.lean#L47) handles the two transcendental cases.

### The transcendental descent is correct

[`polynomialPart`](lean/CasAudit/Liouville/PolynomialPart.lean#L69) uniquely splits a rational function into a polynomial and a strictly proper part. For `Dt=b+st`, differentiation preserves both parts. The formula in `polynomialPart_logDeriv` correctly gives the polynomial part of `Du/u` as

```text
D(lc P)/(lc P) + (deg P - deg Q)s
```

for reduced numerator `P` and monic denominator `Q`.

[`project_liouville`](lean/CasAudit/Liouville/Transcendental.lean#L20) applies this projection to a Liouville representation. The two step proofs then do exactly what Rosenlicht’s argument requires:

- [`isLiouville_log`](lean/CasAudit/Liouville/Transcendental.lean#L43) uses `s=0`, commutes formal differentiation with the primitive differential, and obtains one additional constant coefficient multiplying `logDeriv z`.
- [`isLiouville_exp`](lean/CasAudit/Liouville/Transcendental.lean#L77) absorbs the integer signed-degree contribution into a constant multiple of `z` in the primitive.
- [`exp_risch_equation`](lean/CasAudit/Liouville/Transcendental.lean#L96) takes the degree-one coefficient for an integrand `at` and obtains `y∈F` with `Dy+sy=a`.

Finally, [`no_elementary_of_risch`](lean/CasAudit/Liouville/Certificates.lean#L19) starts with an empty logarithmic sum, descends a hypothetical primitive to the base, moves the constant coefficients back to `F`, and applies the rational Risch obstruction. This matches the standard proof of Liouville’s theorem described by Rosenlicht (1972), pp. 968–970.

### Constant preservation and both rational obstructions are sound

[`exp_containConstants`](lean/CasAudit/Liouville/Constants.lean#L39) assumes the precise nonresonance condition

```text
logDeriv a + s n = 0  ⇒  n = 0.
```

A constant of signed degree zero has constant leading coefficient; subtracting it leaves a strictly proper constant, whose signed degree would otherwise be negative. [`polynomial_nonresonant`](lean/CasAudit/Liouville/Constants.lean#L68) verifies this condition for every nonzero polynomial rate over ordinary `k(x)`. No algebraic closure of `k` is needed.

The two proofs in [`Risch.lean`](lean/CasAudit/Liouville/Risch.lean#L70) are also correct:

- For `y'+2xy=1`, reduced `y=P/Q` gives `Q∣Q'`; characteristic zero and monicity force `Q=1`. The top coefficient of `P'+2xP` is then twice the leading coefficient of `P`, a contradiction.
- For `y'+y=1/x`, evaluation at zero forces `Q(0)=0`. Writing `xQ'=Qg`, coprimality gives `P(0)≠0`, and the cleared equation gives `g(0)=0`. Hence `Q∣Q'`, so `Q=1`, contradicting `Q(0)=0`.

The documentation’s explanations of both arguments accurately reflect the Lean proofs.

### Starting at `k(x,t)` and changing base

Starting above `k(x,t)` does not silently omit a relevant classical case. Suppose

```text
E₀=k(x) ⊆ E₁ ⊆ ⋯ ⊆ Eₙ
```

is a finite elementary tower with common constants `k`, and the chosen exponential `t` belongs to `Eₙ`. Any tower containing a primitive of `t` automatically contains `t`, since `t= Dw`; for `t/x`, it likewise contains `t=x Dw`.

Following the [documented base-change](docs/LIOUVILLE-CERTIFICATES.md#L12), form `E_j(t)` inside `Eₙ`. These are differential subfields because `Dt` lies in `k(x,t)`. On each old step, the generator either remains transcendental with the same logarithmic/exponential equation or becomes algebraic, giving a finite-dimensional step. The composed tower therefore satisfies the Lean definition above `k(x,t)`.

There is no hidden new-constants edge case in this argument: every `E_j(t)` is already a subfield of `Eₙ`, and all constants of `Eₙ` come from `k`. By contrast, externally adjoining `t` to an arbitrary extension, or allowing the original tower to acquire new constants, would require an additional argument and is not covered. The Lean development does not claim those stronger cases.

The base-change construction is mathematical prose, not a separate formal theorem. The exact Lean quantifier remains over constant-preserving elementary extensions of the already-formed field `k(x,t)`. The one-step facts `exp_x_sq_elementary` and `exp_x_elementary` verify that these formal base fields themselves have the intended exponential presentations.

### Pole reduction, coercions, and zero conventions

The pole lemmas in [`Poles.lean`](lean/CasAudit/Liouville/Poles.lean) and the extended [`PoleReduction.lean`](lean/CasAudit/Liouville/PoleReduction.lean) correctly implement the usual local argument: at a normal irreducible, differentiation raises pole order; logarithmic derivatives contribute only simple poles; residue coefficients cancel. The primitive and exponential reductions then give, respectively, a polynomial/affine rational part and a Laurent/base rational part under the stated constant-preservation hypotheses. These results are consistent with Rosenlicht’s finite-pole argument. They are auxiliary: the two final certificate files do not depend on `PoleReduction`.

I found no hidden coercion change in the examples. `RatFunc.X` in `RatFunc k` is `x`, while `RatFunc.X` in `RatFunc (RatFunc k)` is `t`; `RatFunc.C` supplies the intended embedding. Numerals and integer casts operate in characteristic zero. The outer expression for `exp(x)/x` is exactly `t / C(x)`.

Mathlib’s `logDeriv 0=0` junk value is handled explicitly. The polynomial-part formula branches on `x=0`; the pole exponent assigns zero weight to zero; and the logarithmic decompositions separately handle zero inputs. No nonzero logarithm or degree term is fabricated from `u=0`.

## Conclusion

The FriCAS audit supports its algebraic and principal-branch claims, with the arctangent-cut qualification kept explicit. The Liouville development proves the two advertised non-elementarity certificates in the correct characteristic-zero, no-new-constants differential-field setting, and the prose base-change justifies the usual classical interpretation. I found no hidden vacuity, branch-choice dependence in the `acoth` contradiction, missing `asech` nonreal exception, or overstatement of the formal certificate scope in [`docs/LIOUVILLE-CERTIFICATES.md`](docs/LIOUVILLE-CERTIFICATES.md).
