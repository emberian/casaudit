import CasAudit.Liouville.Risch
import CasAudit.Liouville.PoleReduction
import Mathlib.Tactic.Linarith

/-! # The Risch differential equation `y′ + S y = A / D` over `k(x)`, `S` a polynomial

Three checkable certificates, each a set of polynomial identities and degree bounds:

* `rde_solution`: a solution `P / Q`;
* `rde_unsolvable_of_simple_pole`: the right side has a pole of order exactly one at
  some irreducible, which no `y′ + S y` has;
* `rde_unsolvable_of_degree`: every solution has the form `P / Q` with `Q` built from
  `gcd(D, D′)`, the polynomial `P` satisfies `R P′ + M P = A`, and the operator
  `P ↦ R P′ + M P` raises degrees by exactly `deg M`, so a remainder of smaller degree
  cannot be reached.

For `S ≠ 0` exactly one of the three applies to every `A / D` in lowest terms; the
decision procedure that selects and fills it in is `src/casaudit/risch_exp.py`. The
theorems here do not depend on that procedure: they only check what it emits. -/

noncomputable section
namespace CasAudit.Liouville
open Polynomial Differential
attribute [local instance 2000] Ring.toIntAlgebra

variable {k : Type*} [Field k]
local instance rdeOrdinary : Differential (RatFunc k) := ordinary k
local notation "ι" => algebraMap k[X] (RatFunc k)

lemma ne_zero_of_eval {p : k[X]} (r : k) (h : p.eval r ≠ 0) : p ≠ 0 :=
  fun e => h (by rw [e, eval_zero])

lemma isUnit_natCast_poly [CharZero k] {c : ℕ} (hc : c ≠ 0) : IsUnit (c : k[X]) := by
  rw [← map_natCast C]
  exact isUnit_C.mpr (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr hc))

private lemma implicit_ordinary (p : k[X]) :
    letI : Differential k := ⟨0⟩
    implicitDeriv (affine 1 0) p = derivative p := by
  let : Differential k := ⟨0⟩
  ext i
  simp [coeff_affine, coeff_derivative]
  ring

variable [CharZero k]

lemma ordinary_normal {p : k[X]} (hp : Prime p) : ¬ p ∣ derivative p := by
  intro h
  have hdeg : p.natDegree ≠ 0 := by
    intro h0
    have hc := eq_C_of_natDegree_eq_zero h0
    have hc0 : p.coeff 0 ≠ 0 := by
      intro e
      rw [e, C_0] at hc
      exact hp.ne_zero hc
    apply hp.not_isUnit
    rw [hc]
    exact isUnit_C.mpr (IsUnit.mk0 _ hc0)
  have h0 := eq_zero_of_dvd_of_natDegree_lt h (natDegree_derivative_lt hdeg)
  exact hdeg (derivative_eq_zero.mp h0)

theorem ordinary_rde_pole {p : k[X]} (hp : Prime p) (y : RatFunc k) (S : k[X]) (n : ℕ)
    (hy : p ^ (n+1) ∣ y.denom) : p ^ (n+2) ∣ (y′ + ι S * y).denom := by
  let : Differential k := ⟨0⟩
  let := ratDifferential_algebra (1 : k[X])
  have hx : (RatFunc.X : RatFunc k)′ = ι (affine 1 0) := by
    simpa [affine] using (ordinary_X (k := k))
  exact rde_pole hp hx (by rw [implicit_ordinary]; exact ordinary_normal hp) y S n hy

omit [CharZero k] in
theorem ordinary_rde_regular {p : k[X]} (hp : Prime p) (y : RatFunc k) (S : k[X])
    (hy : ¬p ∣ y.denom) : ¬p ∣ (y′ + ι S * y).denom := by
  let : Differential k := ⟨0⟩
  let := ratDifferential_algebra (1 : k[X])
  have hx : (RatFunc.X : RatFunc k)′ = ι (affine 1 0) := by
    simpa [affine] using (ordinary_X (k := k))
  exact rde_regular hp hx y S hy

omit [CharZero k] in
/-- A verified solution. -/
theorem rde_solution (S A Dn P Q : k[X]) (hQ : Q ≠ 0) (hDn : Dn ≠ 0)
    (h : Dn * (derivative P * Q - P * derivative Q + S * P * Q) = A * Q ^ 2) :
    (ι P / ι Q)′ + ι S * (ι P / ι Q) = ι A / ι Dn := by
  have hq := RatFunc.algebraMap_ne_zero hQ
  have hd := RatFunc.algebraMap_ne_zero hDn
  have h' := congrArg ι h
  simp only [map_mul, map_add, map_sub, map_pow] at h'
  rw [Derivation.leibniz_div, ordinary_polynomial, ordinary_polynomial]
  simp only [smul_eq_mul]
  field_simp
  linear_combination h'

/-- The denominator of any solution divides `Q`, where `c Q = u D + v D′`. -/
theorem rde_denom_dvd (y : RatFunc k) (S A Dn Q u v : k[X]) (c : ℕ) (hc : c ≠ 0)
    (hQ : (c : k[X]) * Q = u * Dn + v * derivative Dn)
    (h : y′ + ι S * y = ι A / ι Dn) : y.denom ∣ Q := by
  rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le y.denom_ne_zero]
  intro p hp
  have hfin := hp.finiteMultiplicity_iff_ne_zero.mpr y.denom_ne_zero
  rw [hfin.emultiplicity_eq_multiplicity]
  apply le_emultiplicity_of_pow_dvd
  rcases Nat.eq_zero_or_pos (multiplicity p y.denom) with h0 | hpos
  · rw [h0, pow_zero]
    exact one_dvd _
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have h1 : p ^ (n+1) ∣ y.denom := by
      have hm := pow_multiplicity_dvd p y.denom
      rwa [hn] at hm
    rw [hn]
    have h2 := ordinary_rde_pole hp y S n h1
    rw [h] at h2
    have h3 : p ^ (n+2) ∣ Dn := h2.trans (RatFunc.denom_div_dvd A Dn)
    have h4 : p ^ (n+1) ∣ derivative Dn := by
      simpa using pow_sub_one_dvd_derivative_of_pow_dvd h3
    have h5 : p ^ (n+1) ∣ (c : k[X]) * Q := by
      rw [hQ]
      exact dvd_add (((pow_dvd_pow p (Nat.le_succ _)).trans h3).mul_left u) (h4.mul_left v)
    exact (isUnit_natCast_poly hc).dvd_mul_left.mp h5

omit [CharZero k] in
/-- With the denominator bounded, the equation becomes a polynomial one. -/
theorem rde_poly_form (y : RatFunc k) (S A Dn Q R T : k[X]) (hD : Dn = Q * R)
    (hT : derivative Q * R = T * Q) (hDn : Dn ≠ 0) (hdvd : y.denom ∣ Q)
    (h : y′ + ι S * y = ι A / ι Dn) :
    ∃ P : k[X], R * derivative P + (S * R - T) * P = A := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact hDn (by rw [hD, zero_mul])
  have hR0 : R ≠ 0 := by
    rintro rfl
    exact hDn (by rw [hD, mul_zero])
  obtain ⟨w, hw⟩ := hdvd
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hQ0 (by rw [hw, mul_zero])
  refine ⟨y.num * w, ?_⟩
  have hq := RatFunc.algebraMap_ne_zero hQ0
  have hr := RatFunc.algebraMap_ne_zero hR0
  have hy : y = ι (y.num * w) / ι Q := by
    rw [hw, map_mul, map_mul, mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hw0),
      y.num_div_denom]
  generalize y.num * w = P at hy ⊢
  rw [hy, Derivation.leibniz_div, ordinary_polynomial, ordinary_polynomial, hD, map_mul] at h
  simp only [smul_eq_mul] at h
  have hT' := congrArg ι hT
  simp only [map_mul] at hT'
  have h' : (ι Q * ι (derivative P) - ι P * ι (derivative Q) + ι S * ι P * ι Q) * ι R =
      ι A * ι Q := by
    field_simp at h
    linear_combination h
  apply RatFunc.algebraMap_injective k
  simp only [map_add, map_mul, map_sub]
  apply mul_left_cancel₀ hq
  linear_combination h' + ι P * hT'

omit [CharZero k] in
/-- The operator `P ↦ R P′ + M P` raises degrees by exactly `deg M` when
`deg R ≤ deg M`, so a nonzero remainder of degree below `deg M` is out of its range. -/
theorem poly_ode_unsolvable (R M A P₀ ρ : k[X]) (c dM dρ : ℕ)
    (hM : M.natDegree = dM) (hR : R.natDegree ≤ dM) (hρ : ρ.natDegree ≤ dρ) (hlt : dρ < dM)
    (hρ0 : ρ ≠ 0) (hP : R * derivative P₀ + M * P₀ = (c : k[X]) * A + ρ) :
    ¬ ∃ P : k[X], R * derivative P + M * P = A := by
  rintro ⟨P, hP'⟩
  have hWeq : R * derivative ((c : k[X]) * P - P₀) + M * ((c : k[X]) * P - P₀) = -ρ := by
    simp only [derivative_sub, derivative_mul, derivative_natCast]
    linear_combination (c : k[X]) * hP' - hP
  generalize (c : k[X]) * P - P₀ = W at hWeq
  have hM0 : M ≠ 0 := by
    intro e
    rw [e, natDegree_zero] at hM
    omega
  have hW0 : W ≠ 0 := by
    intro e
    rw [e] at hWeq
    simp only [derivative_zero, mul_zero, add_zero] at hWeq
    exact hρ0 (neg_eq_zero.mp hWeq.symm)
  have hMW : (M * W).natDegree = dM + W.natDegree := by rw [natDegree_mul hM0 hW0, hM]
  by_cases hd : derivative W = 0
  · rw [hd, mul_zero, zero_add] at hWeq
    have := congrArg natDegree hWeq
    rw [hMW, natDegree_neg] at this
    omega
  · have hWd : W.natDegree ≠ 0 := fun h0 => hd (by
      rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
    have h1 : (R * derivative W).natDegree < (M * W).natDegree := by
      rw [hMW]
      have := natDegree_derivative_lt hWd
      have h2 : (R * derivative W).natDegree ≤ R.natDegree + (derivative W).natDegree :=
        natDegree_mul_le
      omega
    have := congrArg natDegree hWeq
    rw [natDegree_add_eq_right_of_natDegree_lt h1, hMW, natDegree_neg] at this
    omega

/-- Degree obstruction for the Risch equation. -/
theorem rde_unsolvable_of_degree (S A Dn Q R T M P₀ ρ u v : k[X]) (c₀ c dM dρ : ℕ)
    (hc₀ : c₀ ≠ 0) (hDn : Dn ≠ 0)
    (hQ : (c₀ : k[X]) * Q = u * Dn + v * derivative Dn) (hD : Dn = Q * R)
    (hT : derivative Q * R = T * Q) (hMdef : M = S * R - T)
    (hM : M.natDegree = dM) (hR : R.natDegree ≤ dM) (hρ : ρ.natDegree ≤ dρ) (hlt : dρ < dM)
    (hρ0 : ρ ≠ 0) (hP : R * derivative P₀ + M * P₀ = (c : k[X]) * A + ρ) :
    ¬ ∃ y : RatFunc k, y′ + ι S * y = ι A / ι Dn := by
  rintro ⟨y, h⟩
  obtain ⟨P, hPe⟩ := rde_poly_form y S A Dn Q R T hD hT hDn
    (rde_denom_dvd y S A Dn Q u v c₀ hc₀ hQ h) h
  rw [← hMdef] at hPe
  exact poly_ode_unsolvable R M A P₀ ρ c dM dρ hM hR hρ hlt hρ0 hP ⟨P, hPe⟩

/-- Simple-pole obstruction: `D = pₛ E` with `pₛ` nonconstant, squarefree and coprime
to both `E` and `A`. -/
theorem rde_unsolvable_of_simple_pole (S A Dn ps E u₁ v₁ u₂ v₂ u₃ v₃ : k[X]) (c₁ c₂ c₃ : ℕ)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (hDn : Dn ≠ 0) (hdeg : ps.natDegree ≠ 0)
    (hD : Dn = ps * E)
    (h₁ : u₁ * ps + v₁ * derivative ps = (c₁ : k[X]))
    (h₂ : u₂ * ps + v₂ * E = (c₂ : k[X]))
    (h₃ : u₃ * ps + v₃ * A = (c₃ : k[X])) :
    ¬ ∃ y : RatFunc k, y′ + ι S * y = ι A / ι Dn := by
  rintro ⟨y, h⟩
  have hnu : ¬ IsUnit ps := fun hu => hdeg (natDegree_eq_zero_of_isUnit hu)
  obtain ⟨π, -, hi, hπ⟩ := exists_monic_irreducible_factor ps hnu
  have hp := hi.prime
  have unitc (c : ℕ) (hc : c ≠ 0) : ¬ π ∣ (c : k[X]) := fun hd =>
    hp.not_isUnit (isUnit_of_dvd_unit hd (isUnit_natCast_poly hc))
  have hπE : ¬ π ∣ E := fun hd => unitc c₂ hc₂ (by
    rw [← h₂]
    exact dvd_add (hπ.mul_left u₂) (hd.mul_left v₂))
  have hπA : ¬ π ∣ A := fun hd => unitc c₃ hc₃ (by
    rw [← h₃]
    exact dvd_add (hπ.mul_left u₃) (hd.mul_left v₃))
  have hπ2 : ¬ π ^ 2 ∣ Dn := by
    intro hd
    rw [hD] at hd
    have hps : π ^ 2 ∣ ps := hp.pow_dvd_of_dvd_mul_right 2 hπE hd
    have hder : π ∣ derivative ps := by
      simpa using pow_sub_one_dvd_derivative_of_pow_dvd hps
    exact unitc c₁ hc₁ (by
      rw [← h₁]
      exact dvd_add (hπ.mul_left u₁) (hder.mul_left v₁))
  have hy : ¬ π ∣ y.denom := by
    intro hd
    have h2 := ordinary_rde_pole hp y S 0 (by simpa using hd)
    rw [h] at h2
    exact hπ2 (h2.trans (RatFunc.denom_div_dvd A Dn))
  have hreg := ordinary_rde_regular hp y S hy
  rw [h] at hreg
  apply hreg
  have hcross := (RatFunc.num_mul_eq_mul_denom_iff (x := ι A / ι Dn) hDn).mpr rfl
  have hπD : π ∣ Dn := by
    rw [hD]
    exact hπ.mul_right E
  have h4 : π ∣ A * (ι A / ι Dn).denom := by
    rw [← hcross]
    exact hπD.mul_left _
  exact (hp.dvd_or_dvd h4).resolve_left hπA

#assert_trust kernel rde_solution
#assert_trust kernel rde_unsolvable_of_degree
#assert_trust kernel rde_unsolvable_of_simple_pole

end CasAudit.Liouville
