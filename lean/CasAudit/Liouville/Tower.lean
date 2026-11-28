import CasAudit.Liouville.Transcendental

/-! # Finite elementary differential towers preserving constants -/

noncomputable section
namespace CasAudit.Liouville
open Differential
universe u v
variable {F : Type u} {K : Type v} [Field F] [Field K] [Differential F] [Differential K]
  [Algebra F K] [DifferentialAlgebra F K]

/-- A simple elementary adjunction, with an algebraic presentation of the whole
extension in the two transcendental cases. -/
inductive ElementaryStep (F K : Type*) [Field F] [Field K] [Differential F] [Differential K]
    [Algebra F K] : Prop where
  | algebraic [FiniteDimensional F K] : ElementaryStep F K
  | logarithm (e : RatFunc F ≃ₐ[F] K) (z : F)
      (h : (e RatFunc.X)′ = algebraMap F K (logDeriv z)) : ElementaryStep F K
  | exponential (e : RatFunc F ≃ₐ[F] K) (z : F)
      (h : (e RatFunc.X)′ = algebraMap F K z′ * e RatFunc.X) : ElementaryStep F K

omit [DifferentialAlgebra F K] in
private lemma transfer (e : RatFunc F ≃ₐ[F] K) :
    letI := Differential.equiv e.toRingEquiv
    IsLiouville F (RatFunc F) → IsLiouville F K := by
  let := Differential.equiv e.toRingEquiv
  intro H
  constructor
  intro a I _ c hc u v h
  apply H.isLiouville a I c hc (e.symm ∘ u) (e.symm v)
  apply e.injective
  have he (x : RatFunc F) : e x′ = (e x)′ := e.apply_symm_apply _
  simpa only [map_add, map_sum, map_mul, AlgEquiv.commutes, logDeriv, map_div₀, he,
    Function.comp_apply, AlgEquiv.apply_symm_apply] using h

omit [Differential F] [DifferentialAlgebra F K] in
private lemma constants_equiv [ContainConstants F K] (e : RatFunc F ≃ₐ[F] K) :
    letI := Differential.equiv e.toRingEquiv
    ContainConstants F (RatFunc F) := by
  let := Differential.equiv e.toRingEquiv
  constructor
  intro x hx
  have he : e x′ = (e x)′ := e.apply_symm_apply _
  obtain ⟨a, ha⟩ := mem_range_of_deriv_eq_zero F (he.symm.trans (by rw [hx, map_zero]))
  exact ⟨a, e.injective ((e.commutes a).trans ha)⟩

theorem ElementaryStep.isLiouville [CharZero F] [ContainConstants F K]
    (step : ElementaryStep F K) : IsLiouville F K := by
  cases step with
  | algebraic => infer_instance
  | logarithm e z h =>
    let := Differential.equiv e.toRingEquiv
    let := DifferentialAlgebra.equiv e
    let := constants_equiv e
    apply transfer e
    apply isLiouville_log z
    apply e.injective
    exact (e.apply_symm_apply _).trans (h.trans (e.commutes _).symm)
  | exponential e z h =>
    let := Differential.equiv e.toRingEquiv
    let := DifferentialAlgebra.equiv e
    apply transfer e
    apply isLiouville_exp z
    apply e.injective
    rw [map_mul]
    exact (e.apply_symm_apply _).trans (h.trans (by rw [← e.commutes]; rfl))

/-- Finite towers of algebraic, logarithmic and exponential adjunctions with the
same constants throughout. A trivial tower is represented by a degree-one step. -/
inductive IsElementaryExtension (F : Type u) [Field F] [Differential F] :
    (K : Type v) → [Field K] → [Differential K] → [Algebra F K] → Prop where
  | single {K : Type v} [Field K] [Differential K] [Algebra F K]
      [DifferentialAlgebra F K] [ContainConstants F K] (step : ElementaryStep F K) :
      IsElementaryExtension F K
  | adjoin {E K : Type v} [Field E] [Differential E] [Algebra F E] [DifferentialAlgebra F E]
      [ContainConstants F E] [Field K] [Differential K] [Algebra F K] [Algebra E K]
      [IsScalarTower F E K] [DifferentialAlgebra E K] [ContainConstants E K]
      (tower : IsElementaryExtension F E) (step : ElementaryStep E K) : IsElementaryExtension F K

theorem IsElementaryExtension.refl : IsElementaryExtension F F := .single .algebraic

omit [DifferentialAlgebra F K] in
theorem IsElementaryExtension.isLiouville [CharZero F] (tower : IsElementaryExtension F K) :
    IsLiouville F K := by
  induction tower with
  | single step => exact step.isLiouville
  | @adjoin E K _ _ _ _ _ _ _ _ _ _ _ _ tower step ih =>
    let : CharZero E := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective F E)
    exact IsLiouville.trans F E ih step.isLiouville

#assert_trust kernel IsElementaryExtension.isLiouville

end CasAudit.Liouville
