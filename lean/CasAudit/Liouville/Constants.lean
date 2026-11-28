import CasAudit.Liouville.Risch
import Mathlib.Tactic.ApplyFun

/-! # Constants of transcendental exponential extensions

A constant rational function of nonzero signed degree would give an integer resonance
between the logarithmic derivative of its leading coefficient and that of the generator.
Subtracting its leading coefficient handles signed degree zero. -/

noncomputable section
namespace CasAudit.Liouville
open Polynomial Differential
attribute [local instance 2000] Ring.toIntAlgebra
variable {F : Type*} [Field F] [Differential F]
local notation "ι" => algebraMap F[X] (RatFunc F)

omit [Differential F] in
private lemma proper_sub_leading {x : RatFunc F} (hd : x.intDegree = 0) :
    x - RatFunc.C x.num.leadingCoeff ∈ proper F := by
  have hn : x.num.natDegree = x.denom.natDegree := by
    unfold RatFunc.intDegree at hd
    omega
  have hlt : (x.num - C x.num.leadingCoeff * x.denom).degree < x.denom.degree := by
    rw [degree_eq_natDegree x.denom_ne_zero, degree_lt_iff_coeff_zero]
    intro n h
    rcases eq_or_lt_of_le h with rfl | h
    · rw [coeff_sub, coeff_C_mul, coeff_natDegree, x.monic_denom.leadingCoeff, ← hn,
        coeff_natDegree, mul_one, sub_self]
    · simp [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt h,
        coeff_eq_zero_of_natDegree_lt (hn.trans_lt h)]
  convert proper_div hlt using 1
  conv_lhs => lhs; rw [← x.num_div_denom]
  rw [map_sub, map_mul, RatFunc.algebraMap_C]
  field_simp [RatFunc.algebraMap_ne_zero x.denom_ne_zero]

variable [Differential (RatFunc F)] [DifferentialAlgebra F (RatFunc F)]

/-- Absence of integer resonances in the base implies that adjoining the exponential
leaves its constant field unchanged. -/
theorem exp_containConstants {s : F}
    (hx : (RatFunc.X : RatFunc F)′ = RatFunc.C s * RatFunc.X)
    (hn : ∀ (a : F) (n : ℤ), logDeriv a + s * n = 0 → n = 0) :
    ContainConstants F (RatFunc F) := by
  have hX : (RatFunc.X : RatFunc F)′ = ι (affine 0 s) := by simpa [affine]
  have lead {x : RatFunc F} (h : x′ = 0) :
      logDeriv x.num.leadingCoeff + s * x.intDegree = 0 := by
    apply C_injective (R := F)
    rw [← polynomialPart_logDeriv hX, (logDeriv_eq_zero x).mpr h, map_zero, map_zero]
  have deg {x : RatFunc F} (h : x′ = 0) := hn _ _ (lead h)
  constructor
  intro x h
  have hd := deg h
  have hl := lead h
  rw [hd, Int.cast_zero, mul_zero, add_zero, logDeriv_eq_zero] at hl
  have hdiff : (x - RatFunc.C x.num.leadingCoeff)′ = 0 := by
    change (x - algebraMap F (RatFunc F) _)′ = 0
    rw [map_sub, deriv_algebraMap, hl, map_zero, h, sub_self]
  refine ⟨x.num.leadingCoeff, ?_⟩
  rcases proper_sub_leading hd with he | he
  · exact (sub_eq_zero.mp he).symm
  · rw [deg hdiff] at he
    exact (lt_irrefl _ he).elim

section Ordinary
variable {k : Type*} [Field k] [CharZero k]
local instance : Differential (RatFunc k) := ordinary k

/-- Every nonzero polynomial exponential rate over a constant field is nonresonant. -/
theorem polynomial_nonresonant {p : k[X]} (hp : p ≠ 0) (a : RatFunc k) (n : ℤ)
    (h : logDeriv a + algebraMap k[X] (RatFunc k) p * n = 0) : n = 0 := by
  have he : logDeriv a + algebraMap k[X] (RatFunc k) (p * n) = 0 := by simpa using h
  apply_fun polynomialPart at he
  rw [map_add, ordinary_logPart, polynomialPart_polynomial, map_zero, zero_add] at he
  exact_mod_cast (mul_eq_zero.mp he).resolve_left hp

end Ordinary
end CasAudit.Liouville
