import CasAudit.Liouville.Constants
import CasAudit.Liouville.Tower

/-! # Non-elementarity certificates for two exponential integrals

The indeterminate in the outer rational function field represents the exponential.
The extension containing a putative primitive is universally quantified. -/

noncomputable section
namespace CasAudit.Liouville
open Differential Polynomial
attribute [local instance 2000] Ring.toIntAlgebra
universe u v

section Reduction
variable {F : Type u} [Field F] [CharZero F] [Differential F] [Differential (RatFunc F)]
  [DifferentialAlgebra F (RatFunc F)] [ContainConstants F (RatFunc F)]

theorem no_elementary_of_risch {s a : F}
    (hx : (RatFunc.X : RatFunc F)′ = RatFunc.C s * RatFunc.X)
    (obstruction : ¬ ∃ y : F, y′ + s * y = a)
    {K : Type v} [Field K] [Differential K] [Algebra (RatFunc F) K]
    (tower : IsElementaryExtension (RatFunc F) K) :
    ¬ ∃ w : K, w′ = algebraMap (RatFunc F) K (RatFunc.C a * RatFunc.X) := by
  rintro ⟨w, hw⟩
  obtain ⟨I, _, c, hc, u, v, h⟩ := tower.isLiouville.isLiouville
    (RatFunc.C a * RatFunc.X) (Fin 0) (fun _ => 0) (by simp) (fun _ => 1) w (by simpa using hw.symm)
  have hbase (i : I) := mem_range_of_deriv_eq_zero F (hc i)
  choose d hd using hbase
  apply obstruction
  apply exp_risch_equation hx d u v
  simpa only [← RatFunc.algebraMap_eq_C, hd] using h

end Reduction

section Examples
variable (k : Type u) [Field k] [CharZero k]
local instance : Differential (RatFunc k) := ordinary k

/-- The outer variable has logarithmic derivative `s`. -/
@[reducible] def exponentialDifferential (s : RatFunc k) : Differential (RatFunc (RatFunc k)) :=
  ratDifferential (affine 0 s)

omit [CharZero k] in
lemma exponential_X (s : RatFunc k) :
    letI := exponentialDifferential k s
    (RatFunc.X : RatFunc (RatFunc k))′ = RatFunc.C s * RatFunc.X := by
  simpa [affine] using deriv_X (affine 0 s)

lemma polynomialExp_containConstants (s : RatFunc k) {p : k[X]} (hp : p ≠ 0)
    (hs : algebraMap k[X] (RatFunc k) p = s) :
    letI := exponentialDifferential k s
    ContainConstants (RatFunc k) (RatFunc (RatFunc k)) := by
  let := exponentialDifferential k s
  let := ratDifferential_algebra (affine 0 s)
  exact exp_containConstants (exponential_X k s) (fun a n h =>
    polynomial_nonresonant hp a n (hs ▸ h))

theorem gaussian_containConstants :
    letI := exponentialDifferential k (2 * RatFunc.X)
    ContainConstants (RatFunc k) (RatFunc (RatFunc k)) :=
  polynomialExp_containConstants k _ (p := 2 * X) (by simp) (by simp [← one_add_one_eq_two])

theorem exp_x_containConstants :
    letI := exponentialDifferential k 1
    ContainConstants (RatFunc k) (RatFunc (RatFunc k)) :=
  polynomialExp_containConstants k 1 (p := 1) one_ne_zero (map_one _)

/-- The concrete Gaussian field itself is an elementary extension of the rational
function field, with exponent `x²`. -/
theorem exp_x_sq_elementary :
    letI := exponentialDifferential k (2 * RatFunc.X)
    IsElementaryExtension (RatFunc k) (RatFunc (RatFunc k)) := by
  let s := 2 * (RatFunc.X : RatFunc k)
  let := exponentialDifferential k s
  let := ratDifferential_algebra (affine 0 s)
  have : ContainConstants (RatFunc k) (RatFunc (RatFunc k)) :=
    gaussian_containConstants k
  apply IsElementaryExtension.single (.exponential (AlgEquiv.refl : RatFunc (RatFunc k) ≃ₐ[RatFunc k] RatFunc (RatFunc k)) (RatFunc.X ^ 2) ?_)
  change (RatFunc.X : RatFunc (RatFunc k))′ = RatFunc.C ((RatFunc.X : RatFunc k) ^ 2)′ * RatFunc.X
  simpa [s, Derivation.leibniz_pow, ordinary_X, smul_eq_mul, nsmul_eq_mul] using exponential_X k s

#assert_trust kernel exp_x_sq_elementary

/-- The concrete exponential-integral field is a transcendental exponential step
with exponent `x`. -/
theorem exp_x_elementary :
    letI := exponentialDifferential k 1
    IsElementaryExtension (RatFunc k) (RatFunc (RatFunc k)) := by
  let := exponentialDifferential k 1
  let := ratDifferential_algebra (affine 0 (1 : RatFunc k))
  have : ContainConstants (RatFunc k) (RatFunc (RatFunc k)) :=
    exp_x_containConstants k
  apply IsElementaryExtension.single (.exponential (AlgEquiv.refl : RatFunc (RatFunc k) ≃ₐ[RatFunc k] RatFunc (RatFunc k)) RatFunc.X ?_)
  change (RatFunc.X : RatFunc (RatFunc k))′ = RatFunc.C (RatFunc.X : RatFunc k)′ * RatFunc.X
  rw [ordinary_X]
  exact exponential_X k 1

#assert_trust kernel exp_x_elementary

/-- No elementary differential tower preserving constants over `k(x, exp(x²))`
contains a primitive of `exp(x²)`. -/
theorem exp_x_sq_no_elementary_antiderivative :
    letI := exponentialDifferential k (2 * RatFunc.X)
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K RatFunc.X := by
  let s := 2 * (RatFunc.X : RatFunc k)
  let := exponentialDifferential k s
  let := ratDifferential_algebra (affine 0 s)
  have : ContainConstants (RatFunc k) (RatFunc (RatFunc k)) :=
    gaussian_containConstants k
  intro K _ _ _ ht
  simpa using no_elementary_of_risch (a := 1) (exponential_X k s) risch_exp_x_sq_unsolvable ht

#assert_trust kernel exp_x_sq_no_elementary_antiderivative

/-- No elementary differential tower preserving constants over `k(x, exp(x))`
contains a primitive of `exp(x)/x`. -/
theorem exp_x_div_x_no_elementary_antiderivative :
    letI := exponentialDifferential k 1
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (RatFunc.X / RatFunc.C (RatFunc.X : RatFunc k)) := by
  let := exponentialDifferential k 1
  let := ratDifferential_algebra (affine 0 (1 : RatFunc k))
  have : ContainConstants (RatFunc k) (RatFunc (RatFunc k)) :=
    exp_x_containConstants k
  intro K _ _ _ ht
  have h : ¬ ∃ y : RatFunc k, y′ + 1 * y = RatFunc.X⁻¹ := by
    simpa using (risch_exp_x_div_x_unsolvable (k := k))
  simpa [div_eq_mul_inv, mul_comm] using no_elementary_of_risch (exponential_X k 1) h ht

#assert_trust kernel exp_x_div_x_no_elementary_antiderivative

end Examples
end CasAudit.Liouville
