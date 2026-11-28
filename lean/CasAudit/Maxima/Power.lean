import CasAudit.Maxima.Log
import CasAudit.FriCAS.Principal

/-!
# Maxima 5.50.0 `simpexpt` (`simp.lisp` 2019-2396): the symbolic power rules

Covered blocks: the `mabs` clauses (2117-2134), the product block `opp`/`start`
(2190-2259) and the nested-power block `e1` (2345-2396).

Reading of the heads is the one stated in `CasAudit.Maxima.Log`: `z^a` is `Complex.cpow`,
an integer power is the monoid power, `sqrt(z)` is `z ^ (1/2 : ℂ)` (Maxima represents it
that way), `abs` on a real is `|x|`, and a rational power with odd denominator of a
negative real under `domain:real` is `CasAudit.realOddPow`.
-/

namespace CasAudit.Maxima

open Complex
open scoped Real

/-- Multiplying an exponent's logarithm by a full turn changes the power exactly when the
exponent is not an integer. -/
theorem exp_add_period_iff (A b : ℂ) :
    exp (A + b * (2 * π * I)) = exp A ↔ ∃ n : ℤ, b = n := by
  have h2 : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
  have hA := exp_ne_zero A
  rw [exp_add]
  constructor
  · intro h
    have h1 : exp (b * (2 * π * I)) = 1 := by
      apply mul_left_cancel₀ hA
      rw [h, mul_one]
    obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h1
    exact ⟨n, mul_right_cancel₀ h2 hn⟩
  · rintro ⟨n, rfl⟩
    rw [exp_eq_one_iff.mpr ⟨n, rfl⟩, mul_one]

theorem half_ne_int : ¬ ∃ n : ℤ, ((1 : ℂ) / 2) = n := by
  rintro ⟨n, hn⟩
  have h1 : ((1 : ℤ) : ℂ) = ((2 * n : ℤ) : ℂ) := by
    push_cast
    rw [← hn]
    norm_num
  have h2 : (1 : ℤ) = 2 * n := by exact_mod_cast h1
  omega

theorem log_ofReal_neg {x : ℝ} (hx : x < 0) :
    log (x : ℂ) = (Real.log x : ℂ) + π * I := by
  have h : (x : ℂ) = ((-x : ℝ) : ℂ) * (-1) := by push_cast; ring
  rw [h, log_ofReal_mul (neg_pos.mpr hx) (by norm_num), log_neg_one, Real.log_neg_eq_log]

/-! ## `(1/z)^b -> 1/z^b` (e1 disjuncts with inner exponent `-1`; F04) -/

/-- The exact locus of `(1/z)^b = 1/z^b` for every complex exponent. -/
theorem inv_cpow_iff {z : ℂ} (hz : z ≠ 0) (b : ℂ) :
    z⁻¹ ^ b = (z ^ b)⁻¹ ↔ arg z ≠ π ∨ ∃ n : ℤ, b = n := by
  by_cases h : arg z = π
  · have hlog : log z⁻¹ = -log z + 2 * π * I := by
      rw [log_inv_eq_ite]
      simp only [h, ↓reduceIte]
      have h2re : (2 * (π : ℂ) * I).re = 0 := by simp
      have h2im : (2 * (π : ℂ) * I).im = 2 * π := by simp
      apply Complex.ext
      · simp only [neg_re, conj_re, add_re, h2re, add_zero]
      · simp only [neg_im, conj_im, add_im, log_im, h, h2im]
        ring
    rw [cpow_def_of_ne_zero (inv_ne_zero hz), cpow_def_of_ne_zero hz, hlog, ← exp_neg,
      show (-log z + 2 * π * I) * b = -(log z * b) + b * (2 * π * I) by ring,
      exp_add_period_iff]
    exact ⟨fun hn => Or.inr hn, fun hn => hn.resolve_left (fun h' => h' h)⟩
  · exact ⟨fun _ => Or.inl h, fun _ => inv_cpow z b h⟩

theorem arg_ofReal_ne_pi_iff (x : ℝ) (hx : x ≠ 0) : arg (x : ℂ) ≠ π ↔ 0 < x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨fun hh => absurd (arg_ofReal_of_neg h) hh, fun h0 => absurd h0 (not_lt.mpr h.le)⟩
  · exact ⟨fun _ => h, fun _ => by rw [arg_ofReal_of_nonneg h.le]; exact Real.pi_pos.ne⟩

theorem inv_cpow_real_iff (x : ℝ) (hx : x ≠ 0) (b : ℂ) :
    (x : ℂ)⁻¹ ^ b = ((x : ℂ) ^ b)⁻¹ ↔ 0 < x ∨ ∃ n : ℤ, b = n := by
  rw [inv_cpow_iff (ofReal_ne_zero.mpr hx), arg_ofReal_ne_pi_iff x hx]

/-- `sqrt(1/x) -> 1/sqrt(x)` at `x = -1`. -/
theorem inv_sqrt_neg_one_witness :
    ((-1 : ℝ) : ℂ)⁻¹ ^ ((1 : ℂ) / 2) ≠ (((-1 : ℝ) : ℂ) ^ ((1 : ℂ) / 2))⁻¹ := by
  intro h
  rcases (inv_cpow_real_iff (-1) (by norm_num) _).mp h with h1 | h1
  · norm_num at h1
  · exact half_ne_int h1

/-- e1, third clause: `(z^(-a))^b -> 1/(z^a)^b`. -/
theorem neg_exponent_cpow_iff {z : ℂ} (hz : z ≠ 0) (a b : ℂ) :
    (z ^ (-a)) ^ b = ((z ^ a) ^ b)⁻¹ ↔ arg (z ^ a) ≠ π ∨ ∃ n : ℤ, b = n := by
  rw [cpow_neg]
  exact inv_cpow_iff (by rw [cpow_def_of_ne_zero hz]; exact exp_ne_zero _) b

/-! ## Factors of known sign (the `opp` loop, 2212-2243) -/

/-- A positive factor comes out of any power. -/
theorem pos_mul_cpow_rule {p : ℝ} (hp : 0 < p) (z b : ℂ) :
    ((p : ℂ) * z) ^ b = (p : ℂ) ^ b * z ^ b := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · simp [zero_cpow hb]
  · have hp' : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
    rw [cpow_def_of_ne_zero (mul_ne_zero hp' hz), cpow_def_of_ne_zero hp',
      cpow_def_of_ne_zero hz, log_ofReal_mul hp hz, ofReal_log hp.le, ← exp_add]
    congr 1
    ring

/-- A negative factor comes out as its absolute value, negating the rest. -/
theorem neg_mul_cpow_rule {n : ℝ} (hn : n < 0) (z b : ℂ) :
    ((n : ℂ) * z) ^ b = ((-n : ℝ) : ℂ) ^ b * (-z) ^ b := by
  rw [← pos_mul_cpow_rule (neg_pos.mpr hn)]
  congr 1
  push_cast
  ring

/-- `(n/d)^b -> n^b * d^(-b)` for an integer `n` of either sign and a positive `d`. -/
theorem rat_cpow_rule (n : ℤ) (d : ℕ) (hd : 0 < d) (b : ℂ) :
    ((n : ℂ) / (d : ℂ)) ^ b = (n : ℂ) ^ b * ((d : ℂ) ^ b)⁻¹ := by
  have hdr : (0 : ℝ) < ((d : ℝ))⁻¹ := by positivity
  have h1 : (n : ℂ) / (d : ℂ) = (((d : ℝ)⁻¹ : ℝ) : ℂ) * (n : ℂ) := by push_cast; ring
  rw [h1, pos_mul_cpow_rule hdr, mul_comm, ofReal_inv, ofReal_natCast,
    inv_cpow _ _ (by rw [arg_natCast]; exact Real.pi_pos.ne)]

/-- `(-1/x)^b -> 1/(-x)^b` when `x` is known negative (2207-2208). -/
theorem neg_inv_cpow_neg_rule {x : ℝ} (hx : x < 0) (b : ℂ) :
    ((-1 : ℂ) / (x : ℂ)) ^ b = (((-x : ℝ) : ℂ) ^ b)⁻¹ := by
  have hl : (-1 : ℂ) / (x : ℂ) = (((-x : ℝ) : ℂ))⁻¹ := by
    rw [ofReal_neg, inv_neg, div_eq_mul_inv, neg_one_mul]
  rw [hl, inv_cpow _ _ (by
    rw [arg_ofReal_of_nonneg (neg_pos.mpr hx).le]; exact Real.pi_pos.ne)]

/-- `(-1/x)^b -> (-1)^b/x^b` (2209-2210): sound for every nonzero real `x`. -/
theorem neg_inv_cpow_rule (x : ℝ) (hx : x ≠ 0) (b : ℂ) :
    ((-1 : ℂ) / (x : ℂ)) ^ b = (-1 : ℂ) ^ b / (x : ℂ) ^ b := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hpos : 0 < -x := neg_pos.mpr h
    have hx1 : (x : ℂ) ^ b = ((-x : ℝ) : ℂ) ^ b * (-1 : ℂ) ^ b := by
      rw [← pos_mul_cpow_rule hpos]
      congr 1
      push_cast
      ring
    have hne : (-1 : ℂ) ^ b ≠ 0 := by
      rw [cpow_def_of_ne_zero (by norm_num)]; exact exp_ne_zero _
    have hne2 : ((-x : ℝ) : ℂ) ^ b ≠ 0 := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos.ne')]; exact exp_ne_zero _
    rw [neg_inv_cpow_neg_rule h, hx1, eq_div_iff (mul_ne_zero hne2 hne), ← mul_assoc,
      inv_mul_cancel₀ hne2, one_mul]
  · have hl : (-1 : ℂ) / (x : ℂ) = ((x⁻¹ : ℝ) : ℂ) * (-1) := by push_cast; ring
    rw [hl, pos_mul_cpow_rule (inv_pos.mpr h), ofReal_inv,
      inv_cpow _ _ (by rw [arg_ofReal_of_nonneg h.le]; exact Real.pi_pos.ne)]
    ring

/-- `%i^b -> (-1)^(b/2)` (`%itopot`, called from 2252-2253). -/
theorem I_cpow_rule (b : ℂ) : I ^ b = (-1 : ℂ) ^ (b / 2) := by
  rw [cpow_def_of_ne_zero I_ne_zero, cpow_def_of_ne_zero (by norm_num), log_I, log_neg_one]
  congr 1
  ring

/-! ## `(x*y)^b -> x^b*y^b` (2196-2198, `radexpand:all` or a `simplexpon` exponent) -/

/-- The exact locus for every complex exponent. -/
theorem mul_cpow_iff {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (b : ℂ) :
    (x * y) ^ b = x ^ b * y ^ b ↔
      (-π < arg x + arg y ∧ arg x + arg y ≤ π) ∨ ∃ n : ℤ, b = n := by
  have hxy := mul_ne_zero hx hy
  have hd : exp (log x + log y - log (x * y)) = 1 := by
    rw [exp_sub, exp_add, exp_log hx, exp_log hy, exp_log hxy, div_self hxy]
  obtain ⟨k, hk⟩ := exp_eq_one_iff.mp hd
  have hlog : log x + log y = log (x * y) + k * (2 * π * I) := by rw [← hk]; ring
  have him : arg x + arg y = arg (x * y) + k * (2 * π) := by
    have h := congrArg Complex.im hlog
    have e : ((k : ℂ) * (2 * π * I)).im = k * (2 * π) := by simp
    rw [add_im, add_im, log_im, log_im, log_im, e] at h
    exact h
  have h1 := neg_pi_lt_arg x
  have h2 := arg_le_pi x
  have h3 := neg_pi_lt_arg y
  have h4 := arg_le_pi y
  have h5 := neg_pi_lt_arg (x * y)
  have h6 := arg_le_pi (x * y)
  have hp := Real.pi_pos
  have hkey : x ^ b * y ^ b = exp (log (x * y) * b + (b * k) * (2 * π * I)) := by
    rw [cpow_def_of_ne_zero hx, cpow_def_of_ne_zero hy, ← exp_add, ← add_mul, hlog]
    congr 1
    ring
  rw [hkey, cpow_def_of_ne_zero hxy, eq_comm, exp_add_period_iff]
  constructor
  · rintro ⟨m, hm⟩
    by_cases hk0 : k = 0
    · left
      rw [him, hk0]
      simp only [Int.cast_zero, zero_mul, add_zero]
      exact ⟨h5, h6⟩
    · right
      have hlt : (k : ℝ) < 2 := by
        by_contra hc
        nlinarith [mul_nonneg hp.le (by linarith : (0 : ℝ) ≤ (k : ℝ) - 2)]
      have hgt : (-2 : ℝ) < (k : ℝ) := by
        by_contra hc
        nlinarith [mul_nonneg hp.le (by linarith : (0 : ℝ) ≤ -(k : ℝ) - 2)]
      have hlt' : k < 2 := by exact_mod_cast hlt
      have hgt' : -2 < k := by exact_mod_cast hgt
      have hk1 : k = 1 ∨ k = -1 := by omega
      rcases hk1 with rfl | rfl
      · exact ⟨m, by simpa using hm⟩
      · refine ⟨-m, ?_⟩
        have hm' : b * ((-1 : ℤ) : ℂ) = m := hm
        push_cast at hm' ⊢
        linear_combination -hm'
  · rintro (hr | ⟨n, rfl⟩)
    · have hlt : (k : ℝ) < 1 := by
        by_contra hc
        nlinarith [mul_nonneg hp.le (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)]
      have hgt : (-1 : ℝ) < (k : ℝ) := by
        by_contra hc
        nlinarith [mul_nonneg hp.le (by linarith : (0 : ℝ) ≤ -(k : ℝ) - 1)]
      have hlt' : k < 1 := by exact_mod_cast hlt
      have hgt' : -1 < k := by exact_mod_cast hgt
      have hk0 : k = 0 := by omega
      exact ⟨0, by rw [hk0]; simp⟩
    · exact ⟨n * k, by push_cast; ring⟩

theorem mul_cpow_real_iff (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (b : ℂ) :
    ((x : ℂ) * (y : ℂ)) ^ b = (x : ℂ) ^ b * (y : ℂ) ^ b ↔
      (0 < x ∨ 0 < y) ∨ ∃ n : ℤ, b = n := by
  rw [mul_cpow_iff (ofReal_ne_zero.mpr hx) (ofReal_ne_zero.mpr hy),
    arg_add_real_range_iff x y hx hy]

/-- `sqrt(x*y) -> sqrt(x)*sqrt(y)` under `radexpand:all`, at `x = y = -1`. -/
theorem mul_sqrt_neg_witness :
    (((-1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ)) ^ ((1 : ℂ) / 2) ≠
      ((-1 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * ((-1 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) := by
  intro h
  rcases (mul_cpow_real_iff (-1) (-1) (by norm_num) (by norm_num) _).mp h with h1 | h1
  · norm_num at h1
  · exact half_ne_int h1

/-- Integer exponent: sound for every pair of factors. -/
theorem mul_cpow_int_rule (x y : ℂ) (n : ℤ) :
    (x * y) ^ (n : ℂ) = x ^ (n : ℂ) * y ^ (n : ℂ) := by
  simp only [cpow_intCast, mul_zpow]

/-- Odd-denominator exponent under `domain:real`, real cube root reading: sound on reals. -/
theorem realOddRoot_mul_rule (x y : ℝ) :
    realOddPow (x * y) 1 3 = realOddPow x 1 3 * realOddPow y 1 3 := by
  have hs : Real.sign (x * y) = Real.sign x * Real.sign y := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rcases lt_trichotomy y 0 with hy | rfl | hy
      · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hx hy), Real.sign_of_neg hx,
          Real.sign_of_neg hy]
        norm_num
      · simp
      · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hx hy), Real.sign_of_neg hx,
          Real.sign_of_pos hy]
        norm_num
    · simp
    · rcases lt_trichotomy y 0 with hy | rfl | hy
      · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hx hy), Real.sign_of_pos hx,
          Real.sign_of_neg hy]
        norm_num
      · simp
      · rw [Real.sign_of_pos (mul_pos hx hy), Real.sign_of_pos hx, Real.sign_of_pos hy]
        norm_num
  unfold realOddPow
  rw [hs, abs_mul, Real.mul_rpow (abs_nonneg x) (abs_nonneg y)]
  simp only [zpow_one]
  ring

/-! ## `(z^a)^b -> z^(a*b)` (the first clause of `e1`, 2349-2380) -/

/-- Integer outer exponent (`simplexpon`): sound. -/
theorem cpow_cpow_int_rule (z a : ℂ) (n : ℤ) : (z ^ a) ^ (n : ℂ) = z ^ (a * n) := by
  rw [cpow_intCast, mul_comm, cpow_int_mul]

/-- Positive base and real inner exponent (`domain:complex` disjunct, 2352-2355): sound. -/
theorem cpow_cpow_pos_base_rule {x : ℝ} (hx : 0 < x) (a : ℝ) (b : ℂ) :
    ((x : ℂ) ^ (a : ℂ)) ^ b = (x : ℂ) ^ ((a : ℂ) * b) := by
  have him : (log (x : ℂ) * (a : ℂ)).im = 0 := by
    rw [← ofReal_log hx.le, ← ofReal_mul, ofReal_im]
  exact (cpow_mul b (by rw [him]; linarith [Real.pi_pos]) (by
    rw [him]; exact Real.pi_pos.le)).symm

theorem im_log_mul_small (z : ℂ) {a : ℝ} (ha : |a| < 1) :
    (log z * (a : ℂ)).im = a * arg z ∧ -π < a * arg z ∧ a * arg z < π := by
  have him : (log z * (a : ℂ)).im = a * arg z := by rw [mul_comm, im_ofReal_mul, log_im]
  have habs : |a * arg z| < π := by
    rw [abs_mul]
    calc |a| * |arg z| ≤ |a| * π :=
          mul_le_mul_of_nonneg_left (abs_arg_le_pi z) (abs_nonneg a)
      _ < 1 * π := mul_lt_mul_of_pos_right ha Real.pi_pos
      _ = π := one_mul π
  exact ⟨him, (abs_lt.mp habs).1, (abs_lt.mp habs).2⟩

/-- Numeric inner exponent with `|a| < 1` (`domain:complex` disjunct, 2356-2359): sound for
every complex base. -/
theorem cpow_cpow_small_exponent_rule (z : ℂ) {a : ℝ} (ha : |a| < 1) (b : ℂ) :
    (z ^ (a : ℂ)) ^ b = z ^ ((a : ℂ) * b) := by
  obtain ⟨him, g1, g2⟩ := im_log_mul_small z ha
  exact (cpow_mul b (by rw [him]; exact g1) (by rw [him]; exact g2.le)).symm

/-- `domain:real` disjunct 2360-2361 with a non-real inner exponent, which the code does not
exclude: `sqrt(%e^(%i*y)) -> %e^(%i*y/2)` holds exactly on this set. -/
theorem sqrt_exp_I_iff (y : ℝ) :
    (exp (I * y)) ^ ((1 : ℂ) / 2) = exp (I * y / 2) ↔
      0 < Real.cos (y / 2) ∨ (Real.cos (y / 2) = 0 ∧ 0 ≤ Real.sin (y / 2)) := by
  have hv : exp (I * y / 2) ^ 2 = exp (I * y) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have h := FriCAS.root_eq_iff hv
  have harg : I * (y : ℂ) / 2 = ((y / 2 : ℝ) : ℂ) * I := by push_cast; ring
  have hre : (exp (I * y / 2)).re = Real.cos (y / 2) := by rw [harg, exp_ofReal_mul_I_re]
  have him : (exp (I * y / 2)).im = Real.sin (y / 2) := by rw [harg, exp_ofReal_mul_I_im]
  unfold FriCAS.RootSide at h
  rw [hre, him] at h
  rw [eq_comm]
  exact h

/-- Live under default flags: `sqrt(exp(4*%i))` returns `%e^(2*%i)`. -/
theorem sqrt_exp_four_I_witness :
    (exp (I * ((4 : ℝ) : ℂ))) ^ ((1 : ℂ) / 2) ≠ exp (I * ((4 : ℝ) : ℂ) / 2) := by
  intro h
  have hc : Real.cos ((4 : ℝ) / 2) < 0 := by
    rw [show (4 : ℝ) / 2 = 2 by norm_num]
    exact Real.cos_two_neg
  rcases (sqrt_exp_I_iff 4).mp h with h1 | ⟨h1, _⟩ <;> linarith

/-- Odd inner exponent under `radexpand:true, domain:real` (2375-2377), stated for the
cube: on a nonzero real base the rewrite holds exactly for positive `x` or integer `b`. -/
theorem cube_cpow_real_iff (x : ℝ) (hx : x ≠ 0) (b : ℂ) :
    ((x : ℂ) ^ 3) ^ b = (x : ℂ) ^ (3 * b) ↔ 0 < x ∨ ∃ n : ℤ, b = n := by
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  have hsq : 0 < x ^ 2 := by positivity
  have h3 : (x : ℂ) ^ 3 = ((x ^ 2 : ℝ) : ℂ) * (x : ℂ) := by push_cast; ring
  have hxb : (x : ℂ) ^ b ≠ 0 := by rw [cpow_def_of_ne_zero hxc]; exact exp_ne_zero _
  rw [h3, pos_mul_cpow_rule hsq, show (3 : ℂ) * b = 2 * b + b by ring, cpow_add _ _ hxc,
    mul_left_inj' hxb]
  rcases lt_or_gt_of_ne hx with h | h
  · have hl2 : log ((x ^ 2 : ℝ) : ℂ) = 2 * (Real.log x : ℂ) := by
      rw [← ofReal_log hsq.le, Real.log_pow]
      push_cast
      ring
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hsq.ne'), cpow_def_of_ne_zero hxc, hl2,
      log_ofReal_neg h, eq_comm,
      show ((Real.log x : ℂ) + π * I) * (2 * b) = 2 * (Real.log x : ℂ) * b + b * (2 * π * I)
        by ring, exp_add_period_iff]
    exact ⟨fun hn => Or.inr hn, fun hn => hn.resolve_left (fun h' => absurd h' (not_lt.mpr h.le))⟩
  · refine ⟨fun _ => Or.inl h, fun _ => ?_⟩
    have e : ((x ^ 2 : ℝ) : ℂ) = (x : ℂ) ^ (2 : ℂ) := by rw [cpow_two]; push_cast; ring
    have him : (log (x : ℂ) * 2).im = 0 := by
      rw [← ofReal_log h.le]
      simp
    rw [e]
    exact (cpow_mul b (by rw [him]; linarith [Real.pi_pos]) (by
      rw [him]; exact Real.pi_pos.le)).symm

/-- Live default-mode output `sqrt(x^3) -> x^(3/2)` at `x = -2`. -/
theorem cube_sqrt_neg_two_witness :
    (((-2 : ℝ) : ℂ) ^ 3) ^ ((1 : ℂ) / 2) ≠ ((-2 : ℝ) : ℂ) ^ (3 * ((1 : ℂ) / 2)) := by
  intro h
  rcases (cube_cpow_real_iff (-2) (by norm_num) _).mp h with h1 | h1
  · norm_num at h1
  · exact half_ne_int h1

/-- `radexpand:all`, `sqrt(z^2) -> z`: the exact locus is the principal half-plane. -/
theorem sqrt_sq_iff (z : ℂ) : (z ^ 2) ^ ((1 : ℂ) / 2) = z ↔ FriCAS.RootSide z := by
  rw [eq_comm]
  exact FriCAS.root_eq_iff rfl

/-- Odd-denominator outer exponent under `domain:real`, real cube root reading: sound. -/
theorem realOddRoot_cube_rule (x : ℝ) : realOddPow (x ^ 3) 1 3 = x := by
  have key : ∀ y : ℝ, 0 ≤ y → (y ^ 3) ^ (((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) = y := by
    intro y hy
    rw [Int.cast_one, one_div]
    exact Real.pow_rpow_inv_natCast hy (by norm_num)
  unfold realOddPow
  rcases lt_trichotomy x 0 with h | rfl | h
  · have h3 : x ^ 3 < 0 := Odd.pow_neg (by decide) h
    rw [Real.sign_of_neg h3, abs_of_neg h3, zpow_one, show -x ^ 3 = (-x) ^ 3 by ring,
      key (-x) (by linarith)]
    ring
  · simp
  · have h3 : 0 < x ^ 3 := pow_pos h 3
    rw [Real.sign_of_pos h3, abs_of_pos h3, zpow_one, one_mul, key x h.le]

/-! ## `(x^a)^b -> abs(x)^(a*b)` for even `a` (second clause of `e1`, 2381-2388) -/

/-- On a real `x`: sound. -/
theorem sq_cpow_abs_rule (x : ℝ) (b : ℂ) :
    ((x : ℂ) ^ 2) ^ b = ((|x| : ℝ) : ℂ) ^ (2 * b) := by
  have h : (x : ℂ) ^ 2 = ((|x| : ℝ) : ℂ) ^ (2 : ℂ) := by
    rw [cpow_two]
    norm_cast
    exact (sq_abs x).symm
  have him : (log ((|x| : ℝ) : ℂ) * 2).im = 0 := by
    rw [← ofReal_log (abs_nonneg x)]
    simp
  rw [h]
  exact (cpow_mul b (by rw [him]; linarith [Real.pi_pos]) (by
    rw [him]; exact Real.pi_pos.le)).symm

/-- On a complex `z`, `sqrt(z^2) = abs(z)` exactly when `z` is real. -/
theorem sqrt_sq_eq_norm_iff (z : ℂ) : (z ^ 2) ^ ((1 : ℂ) / 2) = ((‖z‖ : ℝ) : ℂ) ↔ z.im = 0 := by
  constructor
  · intro h
    have hsq : z ^ 2 = ((‖z‖ : ℝ) : ℂ) ^ 2 := by rw [← h]; exact (FriCAS.root_sq _).symm
    have hprod : (z - ((‖z‖ : ℝ) : ℂ)) * (z + ((‖z‖ : ℝ) : ℂ)) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hprod with h1 | h1
    · have := congrArg Complex.im (sub_eq_zero.mp h1)
      simpa using this
    · have := congrArg Complex.im (eq_neg_of_add_eq_zero_left h1)
      simpa using this
  · intro h
    have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [h])
    have hsq : ((‖z‖ : ℝ) : ℂ) ^ 2 = z ^ 2 := by
      rw [hz, norm_real, Real.norm_eq_abs]
      norm_cast
      exact sq_abs _
    have hside : FriCAS.RootSide ((‖z‖ : ℝ) : ℂ) := by
      unfold FriCAS.RootSide
      rw [ofReal_re, ofReal_im]
      rcases (norm_nonneg z).lt_or_eq with hpos | h0
      · exact Or.inl hpos
      · exact Or.inr ⟨h0.symm, le_refl 0⟩
    rw [eq_comm]
    exact (FriCAS.root_eq_iff hsq).mpr hside

theorem sqrt_sq_I_witness : (I ^ 2) ^ ((1 : ℂ) / 2) ≠ ((‖I‖ : ℝ) : ℂ) := by
  intro h
  have := (sqrt_sq_eq_norm_iff I).mp h
  simp at this

/-! ## `abs(x)^n` (2117-2134) -/

theorem abs_pow_even_rule (x : ℝ) (n : ℕ) : |x| ^ (2 * n) = x ^ (2 * n) := by
  rw [pow_mul, pow_mul, sq_abs]

theorem abs_pow_odd_rule (x : ℝ) (n : ℕ) : |x| ^ (2 * n + 1) = x ^ (2 * n) * |x| := by
  rw [pow_succ, pow_mul, pow_mul, sq_abs]

/-- `abs(x)^(2/3) -> x^(2/3)` under `domain:real`, real cube root reading: sound. -/
theorem abs_realOddPow_two_thirds_rule (x : ℝ) : realOddPow |x| 2 3 = realOddPow x 2 3 := by
  unfold realOddPow
  rw [abs_abs]
  congr 1
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_pos (abs_pos.mpr h.ne), Real.sign_of_neg h]
    norm_num
  · simp
  · rw [abs_of_pos h]

/-- The same rewrite under `domain:complex` (guard 2121), where `x^(2/3)` is the principal
power: it holds exactly for `0 ≤ x`. This is the `simp.lisp` half of F25. -/
theorem abs_cpow_two_thirds_iff (x : ℝ) :
    ((|x| : ℝ) : ℂ) ^ (((2 / 3 : ℝ)) : ℂ) = (x : ℂ) ^ (((2 / 3 : ℝ)) : ℂ) ↔ 0 ≤ x := by
  constructor
  · intro h
    by_contra hx
    have hx' : x < 0 := not_le.mp hx
    have h1 := (log_cpow_neg_real_iff x (2 / 3) hx').mpr ⟨by norm_num, by norm_num⟩
    have hL : (log (((|x| : ℝ) : ℂ) ^ (((2 / 3 : ℝ)) : ℂ))).im = 0 := by
      rw [← ofReal_cpow (abs_nonneg x), log_im,
        arg_ofReal_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
    have hR : (log ((x : ℂ) ^ (((2 / 3 : ℝ)) : ℂ))).im = 2 / 3 * π := by
      rw [h1, im_ofReal_mul, log_im, arg_ofReal_of_neg hx']
    rw [h, hR] at hL
    linarith [Real.pi_pos]
  · intro h
    rw [abs_of_nonneg h]

theorem abs_cpow_two_thirds_neg_eight_witness :
    ((|(-8 : ℝ)| : ℝ) : ℂ) ^ (((2 / 3 : ℝ)) : ℂ) ≠ ((-8 : ℝ) : ℂ) ^ (((2 / 3 : ℝ)) : ℂ) := by
  intro h
  have := (abs_cpow_two_thirds_iff (-8)).mp h
  norm_num at this

#print axioms inv_cpow_iff
#print axioms mul_cpow_iff
#print axioms cube_cpow_real_iff
#print axioms sqrt_exp_I_iff
#print axioms sqrt_sq_eq_norm_iff
#print axioms abs_cpow_two_thirds_iff

end CasAudit.Maxima
