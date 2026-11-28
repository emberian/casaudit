import CasAudit.Liouville.PolynomialPart
import Mathlib.FieldTheory.Differential.Liouville
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ApplyFun
import LeanCert.Tactic.Verification

/-! # Transcendental Liouville steps

Apply the polynomial-part projection to the Liouville identity. In a logarithmic
adjunction the two polynomial differentiations commute. In an exponential adjunction
the differential acts separately on each coefficient. -/

noncomputable section
namespace CasAudit.Liouville
open Polynomial Differential
attribute [local instance 2000] Ring.toIntAlgebra
variable {F : Type*} [Field F] [Differential F]
local notation "ι" => algebraMap F[X] (RatFunc F)

section Rational
variable [Differential (RatFunc F)] [DifferentialAlgebra F (RatFunc F)]

lemma project_liouville {b s : F} (hX : (RatFunc.X : RatFunc F)′ = ι (affine b s))
    {I : Type*} [Fintype I] (c : I → F) (u : I → RatFunc F) (v : RatFunc F) (p : F[X])
    (h : ι p = ∑ i, RatFunc.C (c i) * Differential.logDeriv (u i) + v′) :
    p = C (∑ i, c i * (logDeriv (u i).num.leadingCoeff + s * (u i).intDegree)) +
      implicitDeriv (affine b s) (polynomialPart v) := by
  have term (i : I) : polynomialPart (RatFunc.C (c i) * logDeriv (u i)) =
      C (c i * (logDeriv (u i).num.leadingCoeff + s * (u i).intDegree)) := by
    rw [← RatFunc.smul_eq_C_mul, LinearMap.map_smul, polynomialPart_logDeriv hX, map_mul]
    exact Algebra.smul_def _ _
  apply_fun polynomialPart at h
  rw [polynomialPart_polynomial, map_add, map_sum, polynomialPart_deriv hX] at h
  simpa only [term, map_sum] using h

omit [Differential (RatFunc F)] [DifferentialAlgebra F (RatFunc F)] in
/-- Formal differentiation in the indeterminate commutes with a primitive extension's
differential because its value on the indeterminate belongs to the coefficient field. -/
private lemma commute_primitive (b : F) (p : F[X]) :
    derivative (implicitDeriv (affine b 0) p) = implicitDeriv (affine b 0) (derivative p) := by
  ext n
  simp [coeff_derivative, coeff_affine, Derivation.leibniz, smul_eq_mul]
  ring

/-- A polynomial whose primitive-extension differential belongs to the base has
a formal derivative equal to a constant of the base. -/
lemma primitive_polynomial_slope [ContainConstants F (RatFunc F)] {a b : F} {p : F[X]}
    (hx : (RatFunc.X : RatFunc F)′ = ι (affine b 0)) (h : implicitDeriv (affine b 0) p = C a) :
    ∃ k : F, k′ = 0 ∧ C k = derivative p := by
  have hconst : (ι (derivative p))′ = 0 := by
    rw [deriv_poly_of_X hx, ← commute_primitive, h, derivative_C, map_zero]
  obtain ⟨k, hk⟩ := mem_range_of_deriv_eq_zero F hconst
  refine ⟨k, ?_, RatFunc.algebraMap_injective F hk⟩
  rw [← hk, deriv_algebraMap] at hconst
  exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F (RatFunc F))).mp hconst

/-- Adjoining a transcendental logarithm preserves the Liouville property. -/
theorem isLiouville_log [ContainConstants F (RatFunc F)] (z : F)
    (hX : (RatFunc.X : RatFunc F)′ = RatFunc.C (logDeriv z)) : IsLiouville F (RatFunc F) where
  isLiouville a I _ c hc u v h := by
    have hx : (RatFunc.X : RatFunc F)′ = ι (affine (logDeriv z) 0) := by simpa [affine]
    let p := polynomialPart v
    let L := ∑ i, c i * Differential.logDeriv (u i).num.leadingCoeff
    have eqn : C a = C L + implicitDeriv (affine (logDeriv z) 0) p := by
      simpa [p, L] using project_liouville hx c u v (C a) h
    obtain ⟨k, hk', he⟩ := primitive_polynomial_slope (p := p) (a := a - L) hx (by
      rw [map_sub, eqn]; abel)
    have hk1 : k = p.coeff 1 := by simpa [coeff_derivative] using congrArg (·.coeff 0) he
    refine ⟨Option I, inferInstance, Option.elim' k c, ?_, Option.elim' z
      (fun i => (u i).num.leadingCoeff), p.coeff 0, ?_⟩
    · rintro (_ | i)
      · exact hk'
      · exact hc i
    · have h0 := congrArg (·.coeff 0) eqn
      simp only [coeff_C_zero, coeff_add, coeff_affine, Nat.reduceAdd, Nat.cast_one, one_mul,
        zero_mul, add_zero] at h0
      rw [Fintype.sum_option]
      simp only [Option.elim']
      rw [h0, hk1]
      dsimp [L]
      ring

#assert_trust kernel isLiouville_log

/-- Adjoining a transcendental exponential preserves the Liouville property. -/
theorem isLiouville_exp (z : F)
    (hX : (RatFunc.X : RatFunc F)′ = RatFunc.C z′ * RatFunc.X) : IsLiouville F (RatFunc F) where
  isLiouville a I _ c hc u v h := by
    have hx : (RatFunc.X : RatFunc F)′ = ι (affine 0 z′) := by simpa [affine]
    have eqn := project_liouville hx c u v (C a) h
    let k := ∑ i, c i * ((u i).intDegree : F)
    have hk : k′ = 0 := by simp [k, Derivation.leibniz, hc]
    refine ⟨I, inferInstance, c, hc, fun i => (u i).num.leadingCoeff,
      (polynomialPart v).coeff 0 + k * z, ?_⟩
    have h0 := congrArg (·.coeff 0) eqn
    simp [coeff_affine] at h0
    rw [h0, map_add, Derivation.leibniz, hk]
    simp only [smul_eq_mul, mul_zero, add_zero, k, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
    simp only [mul_comm, mul_assoc, add_comm, add_assoc]

#assert_trust kernel isLiouville_exp

/-- Extract the Risch equation from any Liouville representation of a degree-one
integrand in an exponential extension. -/
theorem exp_risch_equation {s a : F}
    (hX : (RatFunc.X : RatFunc F)′ = RatFunc.C s * RatFunc.X)
    {I : Type*} [Fintype I] (c : I → F) (u : I → RatFunc F) (v : RatFunc F)
    (h : RatFunc.C a * RatFunc.X = ∑ i, RatFunc.C (c i) * Differential.logDeriv (u i) + v′) :
    ∃ y : F, y′ + s * y = a := by
  have hx : (RatFunc.X : RatFunc F)′ = ι (affine 0 s) := by simpa [affine]
  have eqn := project_liouville hx c u v (C a * X) (by simpa)
  exact ⟨(polynomialPart v).coeff 1, by
    simpa [coeff_affine, coeff_C_mul] using (congrArg (·.coeff 1) eqn).symm⟩

end Rational
end CasAudit.Liouville
