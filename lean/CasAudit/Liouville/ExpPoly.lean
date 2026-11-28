import CasAudit.Liouville.Certificates
import CasAudit.Liouville.ExpLaurent
import CasAudit.Liouville.RischDE

/-! # Integrands `∑ⱼ aⱼ(x) exp(j g(x))` with `g` a nonconstant polynomial

The field is `k(x)(t)` with `x′ = 1` and `t′ = g′ t`; `t` stands for `exp(g)`. The two
theorems here specialise the Laurent criterion to this field, where the no-new-constants
hypothesis is discharged once for every nonzero polynomial `g′`. Together with the three
certificates of `RischDE.lean` they are what a generated instance file calls. -/

noncomputable section
namespace CasAudit.Liouville
open Differential Polynomial
attribute [local instance 2000] Ring.toIntAlgebra
universe u v

variable (k : Type u) [Field k] [CharZero k]
local instance expPolyOrdinary : Differential (RatFunc k) := ordinary k
local notation "ι" => algebraMap k[X] (RatFunc k)

/-- Non-integrability: one unsolvable Risch equation at a nonzero exponent. -/
theorem exp_poly_no_elementary (g' : k[X]) (hg : g' ≠ 0)
    (J : Finset ℤ) (α : ℤ → RatFunc k) (m : ℕ) (hm : ∀ j ∈ J, 0 ≤ j + m)
    {j₀ : ℤ} (h₀ : j₀ ∈ J) (hj₀ : j₀ ≠ 0)
    (obstruction : ¬ ∃ y : RatFunc k, y′ + (j₀ : RatFunc k) * ι g' * y = α j₀) :
    letI := exponentialDifferential k (ι g')
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ J, RatFunc.C (α j) * (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  let s := ι g'
  let := exponentialDifferential k s
  let := ratDifferential_algebra (affine 0 s)
  have : ContainConstants (RatFunc k) (RatFunc (RatFunc k)) :=
    polynomialExp_containConstants k s hg rfl
  intro K _ _ _ ht
  exact no_elementary_of_laurent_sum (exponential_X k s) J α m hm h₀ hj₀ obstruction ht

omit [CharZero k] in
/-- Integrability: a solution of the Risch equation at every exponent of the support. -/
theorem exp_poly_antiderivative (g' : k[X]) (J : Finset ℤ) (α y : ℤ → RatFunc k)
    (h : ∀ j ∈ J, (y j)′ + (j : RatFunc k) * ι g' * y j = α j) :
    letI := exponentialDifferential k (ι g')
    (∑ j ∈ J, RatFunc.C (y j) * (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ J, RatFunc.C (α j) * (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  let s := ι g'
  let := exponentialDifferential k s
  let := ratDifferential_algebra (affine 0 s)
  exact laurent_sum_antiderivative (exponential_X k s) J α y h

omit [CharZero k] in
lemma rde_scale (j : ℤ) (g' S : k[X]) (hS : S = (j : k[X]) * g') :
    (j : RatFunc k) * ι g' = ι S := by
  rw [hS, map_mul, map_intCast]

/-- The two verdicts exclude each other: an integrand with a primitive in the field itself
cannot satisfy the conclusion of a non-integrability certificate, because the field is an
elementary extension of itself. So no integrand can receive both kinds of certificate. -/
theorem verdicts_exclusive {F : Type u} [Field F] [Differential F] (f w : F) (hw : w′ = f) :
    ¬ ∀ {K : Type u} [Field K] [Differential K] [Algebra F K],
      IsElementaryExtension F K → ¬ ∃ w : K, w′ = algebraMap F K f :=
  fun h => h (K := F) IsElementaryExtension.refl ⟨w, by simpa using hw⟩

#assert_trust kernel exp_poly_no_elementary
#assert_trust kernel exp_poly_antiderivative

end CasAudit.Liouville
