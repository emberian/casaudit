import CasAudit.Maxima.Power

/-!
# Maxima 5.50.0 `rpart.lisp`: `carg`, `cabs`, `absarg` and the `%log` clause of `risplit`

Reading of the heads: `carg(z)` is `Complex.arg z` (the manual gives the range
`(-%pi, %pi]`), `cabs(z)` and `abs(z)` are the norm `‖z‖`, `realpart`/`imagpart` are
`Complex.re`/`Complex.im`, `atan2(y, x)` is `Complex.arg (x + y*I)`, `atan` is `Real.arctan`,
and powers and logarithms are read as in `CasAudit.Maxima.Log`.
-/

namespace CasAudit.Maxima

open Complex
open scoped Real

/-! ## The `carg` and `cabs` simplifiers (rpart.lisp 106-141) -/

theorem carg_I_rule : arg I = π / 2 := arg_I

theorem carg_nonneg_rule {x : ℝ} (hx : 0 ≤ x) : arg (x : ℂ) = 0 := arg_ofReal_of_nonneg hx

theorem carg_neg_rule {x : ℝ} (hx : x < 0) : arg (x : ℂ) = π := arg_ofReal_of_neg hx

theorem cabs_abs_rule (z : ℂ) : ‖((‖z‖ : ℝ) : ℂ)‖ = ‖z‖ := by
  rw [norm_real, norm_norm]

theorem cabs_nonneg_rule {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ = x := by
  rw [norm_real, Real.norm_of_nonneg hx]

theorem cabs_neg_rule {x : ℝ} (hx : x < 0) : ‖(x : ℂ)‖ = -x := by
  rw [norm_real, Real.norm_eq_abs, abs_of_neg hx]

/-! ## `absarg` on a product (703-711) -/

theorem cabs_mul_rule (z w : ℂ) : ‖z * w‖ = ‖z‖ * ‖w‖ := norm_mul z w

/-- `carg(%i*z) -> carg(z) + %pi/2`: the exact locus. The general product is
`CasAudit.Loci.f11_arg_mul_locus` (F11). -/
theorem carg_I_mul_iff {z : ℂ} (hz : z ≠ 0) : arg (I * z) = arg z + π / 2 ↔ arg z ≤ π / 2 := by
  rw [add_comm (arg z), ← arg_I, arg_mul_eq_add_arg_iff I_ne_zero hz, Set.mem_Ioc, arg_I]
  constructor
  · rintro ⟨_, h⟩
    linarith
  · intro h
    exact ⟨by linarith [neg_pi_lt_arg z, Real.pi_pos], by linarith⟩

/-- Live: `carg(-z) -> carg(z) + %pi`. At `z = %i` the right side is `3*%pi/2`. -/
theorem carg_neg_I_witness : arg (-I) ≠ arg I + π := by
  rw [arg_neg_I, arg_I]
  intro h
  linarith [Real.pi_pos]

/-! ## `absarg` on a power (712-734) -/

/-- First branch, real exponent with `|a| < 1`: `carg(z^a) -> a*carg(z)` is sound. -/
theorem carg_cpow_small_rule {z : ℂ} (hz : z ≠ 0) {a : ℝ} (ha : |a| < 1) :
    arg (z ^ (a : ℂ)) = a * arg z := by
  obtain ⟨him, g1, g2⟩ := im_log_mul_small z ha
  rw [cpow_def_of_ne_zero hz, ← log_im, log_exp (by rw [him]; exact g1) (by
    rw [him]; exact g2.le), him]

theorem cabs_cpow_real_rule (z : ℂ) (a : ℝ) : ‖z ^ (a : ℂ)‖ = ‖z‖ ^ a := norm_cpow_real z a

/-- The same branch against the `domain:real` simplifier, which reads `x^(1/3)` as the real
cube root: `carg(x^(1/3)) -> atan2(0,x)/3` agrees with it exactly for `0 ≤ x`. -/
theorem carg_realOddRoot_iff (x : ℝ) :
    arg ((realOddPow x 1 3 : ℝ) : ℂ) = arg (x : ℂ) / 3 ↔ 0 ≤ x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [arg_ofReal_of_neg (realOddPow_one_three_neg h), arg_ofReal_of_neg h]
    exact ⟨fun hh => by exfalso; linarith [Real.pi_pos], fun hh => absurd hh (not_le.mpr h)⟩
  · simp [realOddPow]
  · rw [arg_ofReal_of_nonneg (realOddPow_one_three_pos h).2.le, arg_ofReal_of_nonneg h.le]
    exact ⟨fun _ => h.le, fun _ => by norm_num⟩

/-- General branch, modulus. -/
theorem cabs_cpow_rule {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ‖z ^ w‖ = ‖z‖ ^ w.re / Real.exp (arg z * w.im) := norm_cpow_of_ne_zero hz w

/-- General branch, argument: `atan2(sin(t), cos(t))` with
`t = imagpart(w)*log(abs(z)) + realpart(w)*carg(z)`. -/
theorem carg_cpow_rule {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    arg (z ^ w) =
      arg (cos ((w.im * Real.log ‖z‖ + w.re * arg z : ℝ) : ℂ) +
        sin ((w.im * Real.log ‖z‖ + w.re * arg z : ℝ) : ℂ) * I) := by
  have ht : (log z * w).im = w.im * Real.log ‖z‖ + w.re * arg z := by
    rw [mul_im, log_re, log_im]
    ring
  rw [cpow_def_of_ne_zero hz, exp_eq_exp_re_mul_sin_add_cos, ← ofReal_exp,
    arg_real_mul _ (Real.exp_pos _), ht]

/-! ## `absarg` on `tan` and `tanh` of a non-real argument (735-750) -/

theorem arg_re_add_im_eq_arctan_iff (a b : ℝ) (ha : a ≠ 0) :
    Real.arctan (b / a) = arg ((a : ℂ) + (b : ℂ) * I) ↔ 0 < a := by
  have hre : ((a : ℂ) + (b : ℂ) * I).re = a := by simp
  have him : ((a : ℂ) + (b : ℂ) * I).im = b := by simp
  constructor
  · intro h
    have hlt : |arg ((a : ℂ) + (b : ℂ) * I)| < π / 2 := by
      rw [← h, abs_lt]
      exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    rcases abs_arg_lt_pi_div_two_iff.mp hlt with h1 | h1
    · rwa [hre] at h1
    · exact absurd (by rw [← hre, h1, zero_re]) ha
  · intro hpos
    have hlt : |arg ((a : ℂ) + (b : ℂ) * I)| < π / 2 :=
      abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hre]; exact hpos))
    obtain ⟨g1, g2⟩ := abs_lt.mp hlt
    have ht := tan_arg ((a : ℂ) + (b : ℂ) * I)
    rw [hre, him] at ht
    rw [← ht, Real.arctan_tan g1 g2]

theorem mul_conj_rect (p q r t : ℝ) :
    ((p : ℂ) + (q : ℂ) * I) * (starRingEnd ℂ) ((r : ℂ) - (t : ℂ) * I) =
      ((p * r - q * t : ℝ) : ℂ) + ((p * t + q * r : ℝ) : ℂ) * I := by
  have hc : (starRingEnd ℂ) ((r : ℂ) - (t : ℂ) * I) = (r : ℂ) + (t : ℂ) * I := by
    rw [map_sub, map_mul, conj_ofReal, conj_ofReal, conj_I]
    ring
  rw [hc]
  push_cast
  linear_combination ((q : ℂ) * t) * I_sq

/-- Rectangular form of `tan(x + %i*y)` over the positive real `1/|cos|^2`. -/
theorem tan_rect (x y : ℝ) :
    tan ((x : ℂ) + (y : ℂ) * I) =
      (((normSq (cos ((x : ℂ) + (y : ℂ) * I)))⁻¹ : ℝ) : ℂ) *
        (((Real.sin (2 * x) / 2 : ℝ) : ℂ) + ((Real.sinh (2 * y) / 2 : ℝ) : ℂ) * I) := by
  have hsin : sin ((x : ℂ) + (y : ℂ) * I) =
      ((Real.sin x * Real.cosh y : ℝ) : ℂ) + ((Real.cos x * Real.sinh y : ℝ) : ℂ) * I := by
    rw [sin_add_mul_I]
    simp only [ofReal_mul, ofReal_sin, ofReal_cos, ofReal_sinh, ofReal_cosh]
  have hcos : cos ((x : ℂ) + (y : ℂ) * I) =
      ((Real.cos x * Real.cosh y : ℝ) : ℂ) - ((Real.sin x * Real.sinh y : ℝ) : ℂ) * I := by
    rw [cos_add_mul_I]
    simp only [ofReal_mul, ofReal_sin, ofReal_cos, ofReal_sinh, ofReal_cosh]
  have e1 : Real.sin x * Real.cosh y * (Real.cos x * Real.cosh y) -
      Real.cos x * Real.sinh y * (Real.sin x * Real.sinh y) = Real.sin (2 * x) / 2 := by
    rw [Real.sin_two_mul]
    linear_combination (Real.sin x * Real.cos x) * Real.cosh_sq y
  have e2 : Real.sin x * Real.cosh y * (Real.sin x * Real.sinh y) +
      Real.cos x * Real.sinh y * (Real.cos x * Real.cosh y) = Real.sinh (2 * y) / 2 := by
    rw [Real.sinh_two_mul]
    linear_combination (Real.sinh y * Real.cosh y) * Real.sin_sq_add_cos_sq x
  have key : sin ((x : ℂ) + (y : ℂ) * I) * (starRingEnd ℂ) (cos ((x : ℂ) + (y : ℂ) * I)) =
      ((Real.sin (2 * x) / 2 : ℝ) : ℂ) + ((Real.sinh (2 * y) / 2 : ℝ) : ℂ) * I := by
    rw [hsin, hcos, mul_conj_rect, e1, e2]
  rw [tan_eq_sin_div_cos, div_eq_mul_inv, inv_def, ← mul_assoc, key, mul_comm]

theorem cos_add_mul_I_ne_zero (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    cos ((x : ℂ) + (y : ℂ) * I) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := cos_eq_zero_iff.mp h
  have him := congrArg Complex.im hk
  have e : ((2 * (k : ℂ) + 1) * (π : ℂ) / 2) = (((2 * (k : ℝ) + 1) * π / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, ofReal_im] at him
  have e2 : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  rw [e2] at him
  exact hy him

/-- `carg(tan(x + %i*y)) -> atan(sinh(2*y)/sin(2*x))` (rpart.lisp 747-750): the emitted
arctangent is the argument exactly when `sin(2*x) > 0`. -/
theorem carg_tan_iff (x y : ℝ) (hs : Real.sin (2 * x) ≠ 0) (hy : y ≠ 0) :
    Real.arctan (Real.sinh (2 * y) / Real.sin (2 * x)) = arg (tan ((x : ℂ) + (y : ℂ) * I)) ↔
      0 < Real.sin (2 * x) := by
  have hD : 0 < (normSq (cos ((x : ℂ) + (y : ℂ) * I)))⁻¹ :=
    inv_pos.mpr (normSq_pos.mpr (cos_add_mul_I_ne_zero x hy))
  have h := arg_re_add_im_eq_arctan_iff (Real.sin (2 * x) / 2) (Real.sinh (2 * y) / 2)
    (div_ne_zero hs two_ne_zero)
  have e : Real.sinh (2 * y) / 2 / (Real.sin (2 * x) / 2) =
      Real.sinh (2 * y) / Real.sin (2 * x) := by
    field_simp
  rw [e] at h
  rw [tan_rect, arg_real_mul _ hD, h]
  constructor <;> intro h' <;> linarith

/-- Live: `carg(tan(2+%i))` returns `atan(sinh(2)/sin(4))`, about `-1.365`; the ground value
is about `1.777`, and `polarform(tan(2+%i))` evaluates to `-tan(2+%i)`. -/
theorem carg_tan_witness :
    Real.arctan (Real.sinh (2 * 1) / Real.sin (2 * 2)) ≠
      arg (tan (((2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I)) := by
  have hsin : Real.sin (2 * 2) < 0 := by
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_lt_d2])
  intro h
  have := (carg_tan_iff 2 1 hsin.ne one_ne_zero).mp h
  linarith

theorem rot_neg_I (d a b : ℂ) : d * (a + b * I) * (-I) = d * (b + (-a) * I) := by
  linear_combination (-d * b) * I_sq

/-- `carg(tanh(x + %i*y)) -> atan(sin(2*y)/sinh(2*x))`: correct exactly when `x > 0`. -/
theorem carg_tanh_iff (x y : ℝ) (hx : x ≠ 0) :
    Real.arctan (Real.sin (2 * y) / Real.sinh (2 * x)) = arg (tanh ((x : ℂ) + (y : ℂ) * I)) ↔
      0 < x := by
  have ht : tanh ((x : ℂ) + (y : ℂ) * I) = tan (((-y : ℝ) : ℂ) + (x : ℂ) * I) * (-I) := by
    have h := tan_mul_I ((x : ℂ) + (y : ℂ) * I)
    have e : ((x : ℂ) + (y : ℂ) * I) * I = ((-y : ℝ) : ℂ) + (x : ℂ) * I := by
      push_cast
      linear_combination (y : ℂ) * I_sq
    rw [← e, h, mul_assoc, mul_neg, I_mul_I, neg_neg, mul_one]
  have hD : 0 < (normSq (cos (((-y : ℝ) : ℂ) + (x : ℂ) * I)))⁻¹ :=
    inv_pos.mpr (normSq_pos.mpr (cos_add_mul_I_ne_zero (-y) hx))
  have hsh : Real.sinh (2 * x) ≠ 0 := by
    intro h0
    exact hx (by have := Real.sinh_eq_zero.mp h0; linarith)
  have h := arg_re_add_im_eq_arctan_iff (Real.sinh (2 * x) / 2) (-(Real.sin (2 * -y) / 2))
    (div_ne_zero hsh two_ne_zero)
  have e : -(Real.sin (2 * -y) / 2) / (Real.sinh (2 * x) / 2) =
      Real.sin (2 * y) / Real.sinh (2 * x) := by
    rw [mul_neg, Real.sin_neg]
    field_simp
  rw [e] at h
  rw [ht, tan_rect, rot_neg_I, ← ofReal_neg, arg_real_mul _ hD, h]
  constructor
  · intro h'
    by_contra hc
    have hx' : x < 0 := lt_of_le_of_ne (not_lt.mp hc) hx
    have : Real.sinh (2 * x) < 0 := Real.sinh_neg_iff.mpr (by linarith)
    linarith
  · intro h'
    have : 0 < Real.sinh (2 * x) := Real.sinh_pos_iff.mpr (by linarith)
    linarith

/-! ## `absarg` default clause (754-763) and `risplit` on `%log` (395-397) -/

theorem cabs_rect_rule (z : ℂ) : ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm, normSq_apply]
  congr 1
  ring

theorem realpart_log_rule (z : ℂ) : (log z).re = Real.log ‖z‖ := log_re z

theorem imagpart_log_rule (z : ℂ) : (log z).im = arg z := log_im z

#print axioms carg_tan_iff
#print axioms carg_tan_witness
#print axioms carg_tanh_iff
#print axioms carg_cpow_rule
#print axioms carg_realOddRoot_iff

end CasAudit.Maxima
