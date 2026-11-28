import CasAudit.Liouville.PoleReduction
import CasAudit.Liouville.Tower
import Mathlib.Tactic.Linarith

/-! # Laurent polynomials in a transcendental exponential

Let `t` be an exponential over `F` with `t′ = s t` and no new constants. For a Laurent
polynomial `f = ∑ⱼ aⱼ tʲ` with coefficients in `F`:

* `laurent_risch_equations`: every Liouville representation of `f` over `F(t)` yields,
  for each `j ≠ 0`, a solution `y ∈ F` of the Risch differential equation
  `y′ + j s y = aⱼ`;
* `no_elementary_of_laurent_sum`: so one unsolvable equation with `j ≠ 0` excludes a
  primitive of `f` from every constant-preserving elementary tower over `F(t)`;
* `laurent_sum_antiderivative`: conversely solutions `yⱼ` for every `j` in the support
  give the primitive `∑ⱼ yⱼ tʲ` inside `F(t)`.

The index `j = 0` is integration in the base field `F` and is not treated here. -/

noncomputable section
namespace CasAudit.Liouville
open Polynomial Differential
attribute [local instance 2000] Ring.toIntAlgebra
universe u v
variable {F : Type u} [Field F] [Differential F]
variable [Differential (RatFunc F)] [DifferentialAlgebra F (RatFunc F)]
local notation "ι" => algebraMap F[X] (RatFunc F)

omit [Differential F] [DifferentialAlgebra F (RatFunc F)] in
lemma deriv_X_pow {s : F} (hX : (RatFunc.X : RatFunc F)′ = RatFunc.C s * RatFunc.X) (n : ℕ) :
    ((RatFunc.X : RatFunc F) ^ n)′ = (n : RatFunc F) * RatFunc.C s * RatFunc.X ^ n := by
  rw [Derivation.leibniz_pow, hX]
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, pow_succ]
    ring

omit [Differential F] [DifferentialAlgebra F (RatFunc F)] in
lemma deriv_X_zpow {s : F} (hX : (RatFunc.X : RatFunc F)′ = RatFunc.C s * RatFunc.X) (j : ℤ) :
    ((RatFunc.X : RatFunc F) ^ j)′ = (j : RatFunc F) * RatFunc.C s * RatFunc.X ^ j := by
  have hX0 : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · rw [zpow_natCast, deriv_X_pow hX]
    simp
  · rw [zpow_neg, zpow_natCast, Derivation.leibniz_inv, deriv_X_pow hX]
    simp only [smul_eq_mul, Int.cast_neg, Int.cast_natCast]
    field_simp

/-- The derivative of one Laurent term. -/
lemma deriv_laurent_term {s : F} (hX : (RatFunc.X : RatFunc F)′ = RatFunc.C s * RatFunc.X)
    (y : F) (j : ℤ) :
    (RatFunc.C y * (RatFunc.X : RatFunc F) ^ j)′ =
      RatFunc.C (y′ + j * s * y) * RatFunc.X ^ j := by
  have hC : (RatFunc.C y : RatFunc F)′ = RatFunc.C y′ := by
    simpa [RatFunc.algebraMap_eq_C] using deriv_algebraMap (A := F) (B := RatFunc F) y
  rw [Derivation.leibniz, deriv_X_zpow hX, hC]
  simp only [smul_eq_mul, map_add, map_mul, map_intCast]
  ring

/-- Termwise solutions of the Risch equations give a primitive in the same field. -/
theorem laurent_sum_antiderivative {s : F}
    (hX : (RatFunc.X : RatFunc F)′ = RatFunc.C s * RatFunc.X)
    (J : Finset ℤ) (α y : ℤ → F) (h : ∀ j ∈ J, (y j)′ + j * s * y j = α j) :
    (∑ j ∈ J, RatFunc.C (y j) * (RatFunc.X : RatFunc F) ^ j)′ =
      ∑ j ∈ J, RatFunc.C (α j) * RatFunc.X ^ j := by
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j hj => by rw [deriv_laurent_term hX, h j hj])

lemma deriv_laurent {s : F} (hX : (RatFunc.X : RatFunc F)′ = RatFunc.C s * RatFunc.X)
    (q : F[X]) (n : ℕ) :
    (ι q / RatFunc.X ^ n)′ =
      ι (implicitDeriv (affine 0 s) q - C ((n : F) * s) * q) / RatFunc.X ^ n := by
  have hx : (RatFunc.X : RatFunc F)′ = ι (affine 0 s) := by simpa [affine] using hX
  have hX0 : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  rw [Derivation.leibniz_div, deriv_poly_of_X hx, deriv_X_pow hX]
  simp only [smul_eq_mul, map_sub, map_mul, RatFunc.algebraMap_C, map_natCast]
  field_simp

section Criterion
variable [CharZero F] [ContainConstants F (RatFunc F)]

/-- Coefficientwise Risch equations from a Liouville representation of a Laurent
polynomial `a / tᵐ`: the coefficient of `tⁱ⁻ᵐ` is `y′ + (i - m) s y` for some `y` in the
base, whenever `i ≠ m`. -/
theorem laurent_risch_equations {s : F}
    (hX : (RatFunc.X : RatFunc F)′ = RatFunc.C s * RatFunc.X)
    {I : Type*} [Fintype I] (c : I → F) (u : I → RatFunc F) (v : RatFunc F) (a : F[X]) (m : ℕ)
    (h : ι a / RatFunc.X ^ m = ∑ i, RatFunc.C (c i) * logDeriv (u i) + v′)
    (i : ℕ) (hi : i ≠ m) : ∃ y : F, y′ + ((i : F) - m) * s * y = a.coeff i := by
  have hx : (RatFunc.X : RatFunc F)′ = ι (affine 0 s) := by simpa [affine] using hX
  obtain ⟨n, q, hv⟩ := exponential_laurent_of_laurent c u v a m h s hx
  have hL := log_sum_eq_base_laurent c u v a m s hx h
  generalize (∑ i, c i * (logDeriv (u i).num.leadingCoeff + s * (u i).intDegree)) = ℓ at hL
  rw [hL, hv, deriv_laurent hX] at h
  have hX0 : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  set E := implicitDeriv (affine 0 s) q - C ((n : F) * s) * q with hE
  have hpoly : a * X ^ n = C ℓ * X ^ (m + n) + E * X ^ m := by
    apply RatFunc.algebraMap_injective F
    simp only [map_mul, map_add, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    have h2 : ι a = (RatFunc.C ℓ + ι E / RatFunc.X ^ n) * RatFunc.X ^ m := by
      rw [← h]; field_simp
    rw [h2]
    field_simp
    ring
  have h1 : (a * X ^ n).coeff (i + n) = a.coeff i := coeff_mul_X_pow a n i
  have h2 : (C ℓ * X ^ (m + n)).coeff (i + n) = 0 := by
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
  have h3 : (E * X ^ m).coeff (i + n) = if m ≤ i + n then E.coeff (i + n - m) else 0 :=
    coeff_mul_X_pow' _ _ _
  have hc : a.coeff i = if m ≤ i + n then E.coeff (i + n - m) else 0 := by
    have := congrArg (fun r : F[X] => r.coeff (i + n)) hpoly
    simp only [coeff_add] at this
    rw [h1, h2, h3, zero_add] at this
    exact this
  by_cases hmi : m ≤ i + n
  · rw [ite_eq_left hmi, hE, coeff_sub, coeff_C_mul, coeff_affine] at hc
    refine ⟨q.coeff (i + n - m), ?_⟩
    have hk : ((i + n - m : ℕ) : F) = (i : F) + n - m := by
      rw [Nat.cast_sub hmi, Nat.cast_add]
    rw [hc, hk]
    ring
  · rw [ite_eq_right hmi] at hc
    exact ⟨0, by simp [hc]⟩

#assert_trust kernel laurent_risch_equations

/-- One unsolvable Risch equation at a nonzero exponent excludes an elementary primitive. -/
theorem no_elementary_of_laurent_risch {s : F}
    (hX : (RatFunc.X : RatFunc F)′ = RatFunc.C s * RatFunc.X) (a : F[X]) (m i : ℕ) (hi : i ≠ m)
    (obstruction : ¬ ∃ y : F, y′ + ((i : F) - m) * s * y = a.coeff i)
    {K : Type v} [Field K] [Differential K] [Algebra (RatFunc F) K]
    (tower : IsElementaryExtension (RatFunc F) K) :
    ¬ ∃ w : K, w′ = algebraMap (RatFunc F) K (ι a / RatFunc.X ^ m) := by
  rintro ⟨w, hw⟩
  obtain ⟨I, _, c, hc, u, v, h⟩ := tower.isLiouville.isLiouville
    (ι a / RatFunc.X ^ m) (Fin 0) (fun _ => 0) (by simp) (fun _ => 1) w (by simpa using hw.symm)
  have hbase (i : I) := mem_range_of_deriv_eq_zero F (hc i)
  choose d hd using hbase
  apply obstruction
  apply laurent_risch_equations hX d u v a m _ i hi
  simpa only [← RatFunc.algebraMap_eq_C, hd] using h

end Criterion

omit [Differential F] [Differential (RatFunc F)] [DifferentialAlgebra F (RatFunc F)] in
/-- A finite Laurent sum as a polynomial over a power of the generator. -/
lemma laurent_sum_eq (J : Finset ℤ) (α : ℤ → F) (m : ℕ) (hm : ∀ j ∈ J, 0 ≤ j + m) :
    ∑ j ∈ J, RatFunc.C (α j) * (RatFunc.X : RatFunc F) ^ j =
      ι (∑ j ∈ J, monomial (j + m).toNat (α j)) / RatFunc.X ^ m := by
  have hX0 : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  rw [map_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
    mul_div_assoc]
  congr 1
  rw [eq_div_iff (pow_ne_zero _ hX0)]
  have h1 : (RatFunc.X : RatFunc F) ^ (j + m).toNat = RatFunc.X ^ (j + m) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (hm j hj)]
  rw [h1, zpow_add₀ hX0, zpow_natCast]

omit [Differential F] [Differential (RatFunc F)] [DifferentialAlgebra F (RatFunc F)] in
lemma laurent_poly_coeff (J : Finset ℤ) (α : ℤ → F) (m : ℕ) (hm : ∀ j ∈ J, 0 ≤ j + m)
    {j₀ : ℤ} (h₀ : j₀ ∈ J) :
    (∑ j ∈ J, monomial (j + m).toNat (α j)).coeff (j₀ + m).toNat = α j₀ := by
  rw [finsetSum_coeff, Finset.sum_eq_single j₀]
  · rw [coeff_monomial, ite_eq_left rfl]
  · intro j hj hne
    rw [coeff_monomial, ite_eq_right]
    intro heq
    apply hne
    have h1 := Int.toNat_of_nonneg (hm j hj)
    have h2 := Int.toNat_of_nonneg (hm j₀ h₀)
    omega
  · intro h
    exact absurd h₀ h

/-- The criterion for a Laurent sum written with integer exponents: if for one nonzero
exponent `j₀` in the support the equation `y′ + j₀ s y = α j₀` has no solution in `F`,
then `∑ⱼ αⱼ tʲ` has no primitive in any constant-preserving elementary tower. -/
theorem no_elementary_of_laurent_sum [CharZero F] [ContainConstants F (RatFunc F)] {s : F}
    (hX : (RatFunc.X : RatFunc F)′ = RatFunc.C s * RatFunc.X)
    (J : Finset ℤ) (α : ℤ → F) (m : ℕ) (hm : ∀ j ∈ J, 0 ≤ j + m)
    {j₀ : ℤ} (h₀ : j₀ ∈ J) (hj₀ : j₀ ≠ 0)
    (obstruction : ¬ ∃ y : F, y′ + (j₀ : F) * s * y = α j₀)
    {K : Type v} [Field K] [Differential K] [Algebra (RatFunc F) K]
    (tower : IsElementaryExtension (RatFunc F) K) :
    ¬ ∃ w : K, w′ = algebraMap (RatFunc F) K
      (∑ j ∈ J, RatFunc.C (α j) * (RatFunc.X : RatFunc F) ^ j) := by
  rw [laurent_sum_eq J α m hm]
  have hnn := Int.toNat_of_nonneg (hm j₀ h₀)
  apply no_elementary_of_laurent_risch hX _ m (j₀ + m).toNat (by omega) _ tower
  rw [laurent_poly_coeff J α m hm h₀]
  have hcast : (((j₀ + m).toNat : ℕ) : F) - m = j₀ := by
    have h2 : (((j₀ + m).toNat : ℤ) : F) = ((j₀ + m : ℤ) : F) := by rw [hnn]
    push_cast at h2
    linear_combination h2
  rwa [hcast]

#assert_trust kernel no_elementary_of_laurent_sum
#assert_trust kernel laurent_sum_antiderivative

end CasAudit.Liouville
