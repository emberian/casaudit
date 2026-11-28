import CasAudit.Liouville.PolynomialPart
import Mathlib.Tactic.LinearCombination
import LeanCert.Tactic.Verification

/-! # Rational Risch obstructions over an arbitrary characteristic-zero constant field -/

noncomputable section
namespace CasAudit.Liouville
open Polynomial Differential
attribute [local instance 2000] Ring.toIntAlgebra

/-- The ordinary differential on rational functions over a constant field. -/
@[reducible] def ordinary (k : Type*) [Field k] : Differential (RatFunc k) :=
  letI : Differential k := ⟨0⟩
  ratDifferential (1 : k[X])

variable {k : Type*} [Field k]
local instance : Differential (RatFunc k) := ordinary k
local notation "ι" => algebraMap k[X] (RatFunc k)

lemma ordinary_polynomial (p : k[X]) : (ι p)′ = ι (derivative p) := by
  let : Differential k := ⟨0⟩
  apply (deriv_polynomial 1 p).trans
  congr 1
  ext i
  simp [implicitDeriv, show ∀ a : k, a′ = 0 from fun _ => rfl]

lemma ordinary_X : (RatFunc.X : RatFunc k)′ = 1 := by simpa using ordinary_polynomial (X : k[X])

lemma ordinary_logPart (x : RatFunc k) : polynomialPart (logDeriv x) = 0 := by
  let : Differential k := ⟨0⟩
  let := ratDifferential_algebra (1 : k[X])
  have hx : (RatFunc.X : RatFunc k)′ = ι (affine 1 0) := by simpa [affine] using (ordinary_X (k := k))
  simpa [logDeriv, show ∀ a : k, a′ = 0 from fun _ => rfl] using polynomialPart_logDeriv hx x

private lemma clear_risch (y : RatFunc k) (B A R : k[X])
    (h : ι B * (y′ + ι A * y) = ι R) :
    B * (y.num.derivative * y.denom - y.num * y.denom.derivative + A * y.num * y.denom) =
      R * y.denom ^ 2 := by
  apply RatFunc.algebraMap_injective k
  simp only [map_mul, map_sub, map_add, map_pow]
  conv at h => lhs; rw [← y.num_div_denom, Derivation.leibniz_div, ordinary_polynomial,
    ordinary_polynomial]
  simp only [smul_eq_mul] at h
  field_simp [RatFunc.algebraMap_ne_zero y.denom_ne_zero] at h
  linear_combination h

private lemma denominator_dvd (y : RatFunc k) {B A R : k[X]}
    (h : ι B * (y′ + ι A * y) = ι R) : y.denom ∣ B * y.denom.derivative := by
  apply y.isCoprime_num_denom.symm.dvd_of_dvd_mul_left
  refine ⟨B * (y.num.derivative + A * y.num) - R * y.denom, ?_⟩
  linear_combination -(clear_risch y B A R h)

variable [CharZero k]

private lemma denom_one (y : RatFunc k) (h : y.denom ∣ y.denom.derivative) : y.denom = 1 :=
  eq_one_of_monic_natDegree_zero y.monic_denom (derivative_eq_zero.mp (dvd_derivative_iff.mp h))

theorem ordinary_containConstants : ContainConstants k (RatFunc k) where
  mem_range_of_deriv_eq_zero {y} hy := by
    have hd := denominator_dvd y (B := 1) (A := 0) (R := 0) (by simpa)
    have hq := denom_one y (by simpa using hd)
    have hp : ι y.num = y := by simpa [hq] using y.num_div_denom
    have hdp : y.num.derivative = 0 := by
      apply RatFunc.algebraMap_injective k
      rw [← ordinary_polynomial, hp, hy, map_zero]
    exact ⟨y.num.coeff 0, (congrArg ι (eq_C_of_derivative_eq_zero hdp).symm).trans hp⟩

/-- A reduced denominator divides its own derivative. Once it is constant, the
coefficient one degree above the numerator's leading term gives the contradiction. -/
theorem risch_exp_x_sq_unsolvable :
    ¬ ∃ y : RatFunc k, y′ + 2 * RatFunc.X * y = 1 := by
  rintro ⟨y, hy⟩
  have h : ι 1 * (y′ + ι (2 * X) * y) = ι 1 := by simpa [← one_add_one_eq_two] using hy
  have hq := denom_one y (by simpa using denominator_dvd y h)
  have eqn : y.num.derivative + 2 * X * y.num = 1 := by
    simpa [hq] using clear_risch y 1 (2 * X) 1 h
  have hz : y.num ≠ 0 := by rintro hz; simp [hz] at eqn
  have htop := congrArg (·.coeff (y.num.natDegree + 1)) eqn
  rw [coeff_add, mul_assoc, ← C_ofNat, coeff_C_mul, coeff_X_mul, coeff_natDegree,
    coeff_eq_zero_of_natDegree_lt (by have := natDegree_derivative_le y.num; omega)] at htop
  simp [coeff_one, leadingCoeff_ne_zero.mpr hz] at htop

#assert_trust kernel risch_exp_x_sq_unsolvable

/-- At zero, clearing the simple pole forces the reduced denominator to vanish.
Coprimality then forces that denominator to divide its derivative. -/
theorem risch_exp_x_div_x_unsolvable :
    ¬ ∃ y : RatFunc k, y′ + y = (RatFunc.X : RatFunc k)⁻¹ := by
  rintro ⟨y, hy⟩
  have h : ι X * (y′ + ι 1 * y) = ι 1 := by simp [hy, RatFunc.X_ne_zero]
  have eqn := clear_risch y X 1 1 h
  obtain ⟨g, hg⟩ := denominator_dvd y h
  have hq : y.denom.eval 0 = 0 := by
    have := congrArg (eval 0) eqn
    simpa [pow_two] using this.symm
  have hp : y.num.eval 0 ≠ 0 := by
    obtain ⟨a,b,hab⟩ := y.isCoprime_num_denom
    intro hn
    have := congrArg (eval 0) hab
    simp [hn, hq] at this
  have he : X * (y.num.derivative + y.num) - y.num * g = y.denom := by
    apply mul_right_cancel₀ y.denom_ne_zero
    linear_combination eqn + y.num * hg
  have hg0 : g.coeff 0 = 0 := by
    have := congrArg (eval 0) he
    simpa [hq, hp, coeff_zero_eq_eval_zero] using this
  obtain ⟨a, ha⟩ := X_dvd_iff.mpr hg0
  have hdiv : y.denom ∣ y.denom.derivative := by
    refine ⟨a, mul_left_cancel₀ (a := (X : k[X])) X_ne_zero ?_⟩
    rw [hg, ha]
    ring
  have := denom_one y hdiv
  simp [this] at hq

#assert_trust kernel risch_exp_x_div_x_unsolvable

end CasAudit.Liouville
