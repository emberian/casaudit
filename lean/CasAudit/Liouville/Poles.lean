import CasAudit.Liouville.PolynomialPart
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Finite poles in a transcendental Liouville identity -/

noncomputable section
namespace CasAudit.Liouville
open Polynomial Differential
attribute [local instance 2000] Ring.toIntAlgebra
variable {F : Type*} [Field F] [Differential F] [Differential (RatFunc F)]
  [DifferentialAlgebra F (RatFunc F)]
local notation "ι" => algebraMap F[X] (RatFunc F)
variable {b s : F} {p : F[X]}

private lemma log_poly_of_dvd (hx : (RatFunc.X : RatFunc F)′ = ι (affine b s))
    (hm : p.Monic) (h : p ∣ implicitDeriv (affine b s) p) :
    logDeriv (ι p) = RatFunc.C (s * p.natDegree) := by
  obtain ⟨q,hq⟩ := h
  have he : logDeriv (ι p) = ι q := by
    rw [logDeriv, deriv_poly_of_X hx, hq, map_mul, mul_div_cancel_left₀ _ (RatFunc.algebraMap_ne_zero hm.ne_zero)]
  have ht := congrArg polynomialPart he
  simp [polynomialPart_logDeriv hx, hm.leadingCoeff] at ht
  rw [he, ← ht]
  simp

theorem primitive_normal [ContainConstants F (RatFunc F)] (b : F)
    (hx : (RatFunc.X : RatFunc F)′ = ι (affine b 0))
    (hm : p.Monic) (hi : Irreducible p) : ¬p ∣ implicitDeriv (affine b 0) p := by
  intro h
  have he := log_poly_of_dvd hx hm h
  have hd : (ι p)′ = 0 := (logDeriv_eq_zero _).mp (by simpa using he)
  obtain ⟨c,hc⟩ := mem_range_of_deriv_eq_zero F hd
  have heq : C c = p := RatFunc.algebraMap_injective F hc
  have := hi.natDegree_pos
  simp [← heq] at this

/-- Under the no-new-constants hypothesis the only monic eigenpolynomials of the
exponential differential are powers of the indeterminate. -/
theorem exponential_monic_of_dvd [ContainConstants F (RatFunc F)] (s : F)
    (hx : (RatFunc.X : RatFunc F)′ = ι (affine 0 s)) (hm : p.Monic)
    (h : p ∣ implicitDeriv (affine 0 s) p) : p = X ^ p.natDegree := by
  have hxlog : logDeriv (RatFunc.X : RatFunc F) = RatFunc.C s := by
    simp [logDeriv, hx, affine, RatFunc.X_ne_zero]
  have hzero : (ι p / RatFunc.X ^ p.natDegree)′ = 0 := by
    apply (logDeriv_eq_zero _).mp
    rw [logDeriv_div _ _ (RatFunc.algebraMap_ne_zero hm.ne_zero) (pow_ne_zero _ RatFunc.X_ne_zero),
      log_poly_of_dvd hx hm h, logDeriv_pow, hxlog, map_mul, map_natCast, mul_comm, sub_self]
  obtain ⟨c,hc⟩ := mem_range_of_deriv_eq_zero F hzero
  have he : p = C c * X ^ p.natDegree := by
    apply RatFunc.algebraMap_injective F
    simpa using (div_eq_iff (pow_ne_zero _ RatFunc.X_ne_zero)).mp hc.symm
  have hc1 : c = 1 := by simpa [hm.leadingCoeff] using (congrArg leadingCoeff he).symm
  simpa [hc1] using he

theorem exponential_normal [ContainConstants F (RatFunc F)] (s : F)
    (hx : (RatFunc.X : RatFunc F)′ = ι (affine 0 s)) (hm : p.Monic)
    (hi : Irreducible p) (hne : p ≠ X) : ¬p ∣ implicitDeriv (affine 0 s) p := by
  intro h
  have he := exponential_monic_of_dvd s hx hm h
  have hd : p ∣ X ^ p.natDegree := dvd_of_eq he
  exact hne (eq_of_monic_of_associated hm monic_X
    (hi.associated_of_dvd irreducible_X (hi.prime.dvd_of_dvd_pow hd)))

end CasAudit.Liouville
