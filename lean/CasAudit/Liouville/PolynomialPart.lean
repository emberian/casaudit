import CasAudit.Liouville.DeriveRatFunc
import Mathlib.FieldTheory.Differential.Basic

/-! # Polynomial part at infinity
The strictly proper rational functions form a complementary subspace to the polynomials.
An affine prescription for the derivative of the indeterminate preserves both subspaces. -/

noncomputable section
namespace CasAudit.Liouville
open Polynomial Differential
variable {F : Type*} [Field F]
attribute [local instance 2000] Ring.toIntAlgebra
local notation "ι" => algebraMap F[X] (RatFunc F)

/-- The rational functions vanishing at infinity. -/
def proper (F : Type*) [Field F] : Submodule F (RatFunc F) where
  carrier := {x | x = 0 ∨ x.intDegree < 0}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | hx) hy
    · simpa using hy
    rcases hy with rfl | hy
    · simpa using Or.inr hx
    by_cases he : x + y = 0
    · exact Or.inl he
    exact Or.inr ((RatFunc.intDegree_add_le (fun e => by simp [e] at hy) he).trans_lt
      (max_lt hx hy))
  smul_mem' := by
    intro c x hx
    rw [RatFunc.smul_eq_C_mul]
    rcases hx with rfl | hx
    · exact Or.inl (mul_zero _)
    by_cases hc : RatFunc.C c = 0
    · exact Or.inl (by rw [hc, zero_mul])
    exact Or.inr (by rw [RatFunc.intDegree_mul hc (fun e => by simp [e] at hx)]
                     simpa using hx)

lemma proper_div {p q : F[X]} (h : p.degree < q.degree) : ι p / ι q ∈ proper F := by
  by_cases hp : p = 0
  · simp [hp]
  have hq : q ≠ 0 := by rintro rfl; simp at h
  right
  rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq)]
  simpa using natDegree_lt_natDegree hp h

private lemma proper_polynomial {p : F[X]} (hp : ι p ∈ proper F) : p = 0 := by
  rcases hp with hp | hp
  · exact (map_eq_zero_iff _ (RatFunc.algebraMap_injective F)).mp hp
  · simp at hp
    omega

private def part (x : RatFunc F) := x.num / x.denom

private lemma sub_part_mem (x : RatFunc F) : x - ι (part x) ∈ proper F := by
  have he : x - ι (part x) = ι (x.num % x.denom) / ι x.denom := by
    apply (eq_div_iff (RatFunc.algebraMap_ne_zero x.denom_ne_zero)).2
    rw [sub_mul, ← map_mul, sub_eq_iff_eq_add, ← map_add]
    change x * ι x.denom = ι (x.num % x.denom + x.num / x.denom * x.denom)
    rw [EuclideanDomain.mod_add_div']
    exact (div_eq_iff (RatFunc.algebraMap_ne_zero x.denom_ne_zero)).mp x.num_div_denom |>.symm
  rw [he]
  exact proper_div (degree_mod_lt _ x.denom_ne_zero)

private lemma part_unique {x : RatFunc F} {p : F[X]} (h : x - ι p ∈ proper F) : part x = p := by
  apply sub_eq_zero.mp
  apply proper_polynomial
  simpa only [map_sub, sub_sub_sub_cancel_left] using (proper F).sub_mem h (sub_part_mem x)

/-- Euclidean quotient of the reduced numerator by the denominator. -/
def polynomialPart : RatFunc F →ₗ[F] F[X] where
  toFun := part
  map_add' x y := part_unique (by
    simpa only [map_add, add_sub_add_comm] using (proper F).add_mem (sub_part_mem x) (sub_part_mem y))
  map_smul' c x := part_unique (by
    simpa only [RingHom.id_apply, Algebra.smul_def, RatFunc.smul_eq_C_mul, map_mul,
      algebraMap_eq, RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C, mul_sub] using (proper F).smul_mem c (sub_part_mem x))

@[simp] lemma polynomialPart_polynomial (p : F[X]) : polynomialPart (ι p) = p :=
  part_unique (by simp)

lemma polynomialPart_eq_of_proper {x : RatFunc F} {p : F[X]} (h : x - ι p ∈ proper F) :
    polynomialPart x = p := part_unique h

variable [Differential F]

/-- An affine prescription for the derivative of the indeterminate. -/
def affine (b s : F) : F[X] := C b + C s * X

lemma coeff_affine (b s : F) (p : F[X]) (n : ℕ) :
    (implicitDeriv (affine b s) p).coeff n =
      (p.coeff n)′ + b * ((n + 1 : ℕ) * p.coeff (n+1)) + s * (n * p.coeff n) := by
  simp only [implicitDeriv, Derivation.coe_add, Pi.add_apply, Derivation.coe_smul,
    Pi.smul_apply, smul_eq_mul, Derivation.restrictScalars_apply, derivative'_apply,
    affine, add_mul, mul_assoc, coeff_add, coeff_mapCoeffs, coeff_C_mul, coeff_derivative]
  cases n with
  | zero => simp
  | succ n => simp [coeff_X_mul, coeff_derivative]; ring

lemma natDegree_affine_le (b s : F) (p : F[X]) :
    (implicitDeriv (affine b s) p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp [coeff_affine, coeff_eq_zero_of_natDegree_lt hn,
    coeff_eq_zero_of_natDegree_lt (show p.natDegree < n+1 by omega)]

lemma top_affine (b s : F) (p : F[X]) :
    (implicitDeriv (affine b s) p).coeff p.natDegree =
      p.leadingCoeff′ + s * (p.natDegree * p.leadingCoeff) := by
  simp [coeff_affine, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]


variable [Differential (RatFunc F)] [DifferentialAlgebra F (RatFunc F)]
variable {b s : F}

lemma deriv_poly_of_X (hX : (RatFunc.X : RatFunc F)′ = ι (affine b s)) (p : F[X]) :
    (ι p)′ = ι (implicitDeriv (affine b s) p) := by
  simpa using deriv_aeval_eq_implicitDeriv (RatFunc.X : RatFunc F) (affine b s) (by simpa) p

omit [Differential (RatFunc F)] [DifferentialAlgebra F (RatFunc F)] in
lemma degree_affine_le (b s : F) (p : F[X]) :
    (implicitDeriv (affine b s) p).degree ≤ p.degree := by
  by_cases hp : p = 0
  · subst p
    rw [map_zero]
  rw [degree_eq_natDegree hp]
  exact degree_le_natDegree.trans (by exact_mod_cast natDegree_affine_le b s p)

lemma deriv_mem_proper (hX : (RatFunc.X : RatFunc F)′ = ι (affine b s))
    {x : RatFunc F} (hx : x ∈ proper F) : x′ ∈ proper F := by
  rcases hx with rfl | hx
  · simp
  by_cases hz : x = 0
  · simp [hz]
  have hp : x.num.degree < x.denom.degree := by
    rw [degree_eq_natDegree (RatFunc.num_ne_zero hz), degree_eq_natDegree x.denom_ne_zero]
    unfold RatFunc.intDegree at hx
    exact_mod_cast (show x.num.natDegree < x.denom.natDegree by omega)
  let D := implicitDeriv (affine b s)
  have hd : (D x.num * x.denom - x.num * D x.denom).degree < (x.denom ^ 2).degree := by
    apply (degree_sub_le _ _).trans_lt
    rw [pow_two, degree_mul, degree_mul, degree_mul]
    have h1 := degree_affine_le b s x.num
    have h2 := degree_affine_le b s x.denom
    exact max_lt (WithBot.add_lt_add_right (degree_ne_bot.mpr x.denom_ne_zero) (h1.trans_lt hp))
      ((add_le_add (le_refl x.num.degree) h2).trans_lt (WithBot.add_lt_add_right (degree_ne_bot.mpr x.denom_ne_zero) hp))
  convert proper_div hd using 1
  conv_lhs => rw [← x.num_div_denom, Derivation.leibniz_div]
  simp only [smul_eq_mul, deriv_poly_of_X hX, map_sub, map_mul, map_pow]
  dsimp [D]
  ring

lemma polynomialPart_deriv (hX : (RatFunc.X : RatFunc F)′ = ι (affine b s)) (x : RatFunc F) :
    polynomialPart x′ = implicitDeriv (affine b s) (polynomialPart x) := by
  change part x′ = implicitDeriv (affine b s) (part x)
  apply part_unique
  simpa only [map_sub, deriv_poly_of_X hX] using deriv_mem_proper hX (sub_part_mem x)


private lemma part_log_poly (hX : (RatFunc.X : RatFunc F)′ = ι (affine b s))
    {p : F[X]} (hp : p ≠ 0) :
    polynomialPart (logDeriv (ι p)) = C (logDeriv p.leadingCoeff + s * p.natDegree) := by
  let a := logDeriv p.leadingCoeff + s * p.natDegree
  let D := implicitDeriv (affine b s)
  have hlt : (D p - C a * p).degree < p.degree := by
    rw [degree_eq_natDegree hp, degree_lt_iff_coeff_zero]
    intro n hn
    rcases eq_or_lt_of_le hn with rfl | hn
    · simp only [coeff_sub, coeff_C_mul, coeff_natDegree, D, top_affine, a, logDeriv]
      field_simp [leadingCoeff_ne_zero.mpr hp]
      ring
    · simp [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hn,
        coeff_eq_zero_of_natDegree_lt ((natDegree_affine_le b s p).trans_lt hn), D]
  apply part_unique
  convert proper_div hlt using 1
  rw [logDeriv, deriv_poly_of_X hX, map_sub, map_mul]
  dsimp [D, a]
  field_simp [RatFunc.algebraMap_ne_zero hp]

/-- The logarithmic derivative has constant polynomial part, determined by the leading
coefficient ratio and the signed degree at infinity. The reduced denominator is monic. -/
lemma polynomialPart_logDeriv (hX : (RatFunc.X : RatFunc F)′ = ι (affine b s)) (x : RatFunc F) :
    polynomialPart (logDeriv x) = C (logDeriv x.num.leadingCoeff + s * x.intDegree) := by
  by_cases hx : x = 0
  · simp [hx]
  conv_lhs => rw [← x.num_div_denom, logDeriv_div _ _ (RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hx))
    (RatFunc.algebraMap_ne_zero x.denom_ne_zero)]
  rw [map_sub, part_log_poly hX (RatFunc.num_ne_zero hx), part_log_poly hX x.denom_ne_zero,
    x.monic_denom.leadingCoeff, logDeriv_one, zero_add, ← map_sub]
  congr 1
  simp [RatFunc.intDegree, mul_sub, add_sub_assoc]

end CasAudit.Liouville
