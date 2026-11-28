import CasAudit.Loci
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Maxima 5.50.0 `def-simplifier log` (`simp.lisp` 1188-1247): rule theorems

Reading of the Maxima heads, fixed once for this file.

* `log(z)` is `Complex.log z`. The binary agrees on ground input:
  `float(rectform(log(-2.0)))` is `0.693... + 3.14159...*%i`, and `carg` is documented
  with range `(-%pi, %pi]`.
* `z^a` with a symbolic or non-rational exponent, and every power under `domain:complex`,
  is `Complex.cpow` (`z ^ a = exp (log z * a)`).
* Under `domain:real` a rational power with odd denominator of a negative real is the real
  odd root: the binary returns `-2` for `(-8)^(1/3)` and `-1.9999999999999998` for
  `(-8.0)^(1/3)`. That head is `CasAudit.realOddPow` from `CasAudit.Expr`.
* `%e^x` is `Complex.exp x`; an integer `n` is the cast `(n : ℂ)`.
* The principal reading (P) takes symbols in `ℂ`. The real reading (R) takes them in `ℝ`
  under the sign facts the clause queried.
-/

namespace CasAudit.Maxima

open Complex
open scoped Real

/-- The one fact every clause of the log simplifier reduces to. -/
theorem log_exp_iff (w : ℂ) : log (exp w) = w ↔ -π < w.im ∧ w.im ≤ π := by
  constructor
  · intro h
    rw [← h, log_im]
    exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩
  · exact fun ⟨h1, h2⟩ => log_exp h1 h2

/-- Clause 6 (`log(z^a) -> a*log(z)`), principal reading: the exact locus. -/
theorem log_cpow_iff {z : ℂ} (hz : z ≠ 0) (a : ℂ) :
    log (z ^ a) = a * log z ↔ -π < (a * log z).im ∧ (a * log z).im ≤ π := by
  rw [cpow_def_of_ne_zero hz, mul_comm (log z) a]
  exact log_exp_iff _

/-- Sum of two real arguments stays in `(-π, π]` exactly when one of them is positive. -/
theorem arg_add_real_range_iff (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (-π < arg (x : ℂ) + arg (y : ℂ) ∧ arg (x : ℂ) + arg (y : ℂ) ≤ π) ↔ 0 < x ∨ 0 < y := by
  have hp := Real.pi_pos
  rcases lt_or_gt_of_ne hx with h1 | h1 <;> rcases lt_or_gt_of_ne hy with h2 | h2
  · rw [arg_ofReal_of_neg h1, arg_ofReal_of_neg h2]
    exact ⟨fun ⟨_, h⟩ => by exfalso; linarith,
      fun h => by exfalso; rcases h with h | h <;> linarith⟩
  · rw [arg_ofReal_of_neg h1, arg_ofReal_of_nonneg h2.le]
    exact ⟨fun _ => Or.inr h2, fun _ => ⟨by linarith, by linarith⟩⟩
  · rw [arg_ofReal_of_nonneg h1.le, arg_ofReal_of_neg h2]
    exact ⟨fun _ => Or.inl h1, fun _ => ⟨by linarith, by linarith⟩⟩
  · rw [arg_ofReal_of_nonneg h1.le, arg_ofReal_of_nonneg h2.le]
    exact ⟨fun _ => Or.inl h1, fun _ => ⟨by linarith, by linarith⟩⟩

/-! ## Clauses 1 and 5 -/

theorem log_one_rule : log (1 : ℂ) = 0 := log_one

theorem log_e_rule : log ((Real.exp 1 : ℝ) : ℂ) = 1 := by
  rw [← ofReal_log (Real.exp_pos 1).le, Real.log_exp, ofReal_one]

/-! ## Clause 6: `log(x^a) -> a*log(x)` -/

/-- Clause 6c, the guard `csign(x) = pos` with a real exponent: sound. -/
theorem log_rpow_pos_rule (x a : ℝ) (hx : 0 < x) :
    log ((x : ℂ) ^ (a : ℂ)) = a * log (x : ℂ) := by
  rw [log_cpow_iff (ofReal_ne_zero.mpr hx.ne')]
  have him : ((a : ℂ) * log (x : ℂ)).im = 0 := by
    rw [im_ofReal_mul, log_im, arg_ofReal_of_nonneg hx.le, mul_zero]
  rw [him]
  exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩

/-- Clauses 6a and 6b on a negative real base: sound exactly for exponents in `(-1, 1]`. -/
theorem log_cpow_neg_real_iff (x a : ℝ) (hx : x < 0) :
    log ((x : ℂ) ^ (a : ℂ)) = a * log (x : ℂ) ↔ -1 < a ∧ a ≤ 1 := by
  rw [log_cpow_iff (ofReal_ne_zero.mpr hx.ne)]
  have him : ((a : ℂ) * log (x : ℂ)).im = a * π := by
    rw [im_ofReal_mul, log_im, arg_ofReal_of_neg hx]
  rw [him]
  have hp := Real.pi_pos
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hc
      nlinarith [mul_nonneg hp.le (by linarith : (0 : ℝ) ≤ -1 - a)]
    · by_contra hc
      nlinarith [mul_pos hp (by linarith : (0 : ℝ) < a - 1)]
  · rintro ⟨h1, h2⟩
    constructor
    · nlinarith [mul_pos hp (by linarith : (0 : ℝ) < a + 1)]
    · nlinarith [mul_nonneg hp.le (by linarith : (0 : ℝ) ≤ 1 - a)]

/-- Live default-mode output `log(x^2) -> 2*log(x)` at `x = -2`. -/
theorem log_sq_neg_two_witness :
    log (((-2 : ℝ) : ℂ) ^ ((2 : ℝ) : ℂ)) ≠ (2 : ℝ) * log ((-2 : ℝ) : ℂ) := by
  intro h
  have := (log_cpow_neg_real_iff (-2) 2 (by norm_num)).mp h
  norm_num at this

/-! ## Clause 7: `log(z^(1/n)) -> log(z)/n`, no flag consulted -/

theorem im_inv_int_mul_log (z : ℂ) (k : ℤ) :
    ((1 / (k : ℂ)) * log z).im = arg z / (k : ℝ) := by
  rw [show (1 / (k : ℂ)) = (((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) by simp, im_ofReal_mul, log_im]
  ring

/-- Clause 7 for a nonzero integer `k`: the only failure is `k = -1` on the negative real
axis. That case is `CasAudit.Loci.f12_log_inv_locus` (F12). -/
theorem log_cpow_inv_int_iff (z : ℂ) (hz : z ≠ 0) (k : ℤ) (hk : k ≠ 0) :
    log (z ^ (1 / (k : ℂ))) = (1 / (k : ℂ)) * log z ↔ k ≠ -1 ∨ arg z ≠ π := by
  rw [log_cpow_iff hz, im_inv_int_mul_log]
  have h1 := neg_pi_lt_arg z
  have h2 := arg_le_pi z
  have hp := Real.pi_pos
  rcases lt_trichotomy k (-1) with h | h | h
  · have hk2 : (k : ℝ) ≤ -2 := by exact_mod_cast (by omega : k ≤ -2)
    have hpos : (0 : ℝ) < -(k : ℝ) := by linarith
    have hq : arg z / (k : ℝ) = -arg z / -(k : ℝ) := (neg_div_neg_eq _ _).symm
    refine ⟨fun _ => Or.inl h.ne, fun _ => ?_⟩
    rw [hq]
    constructor
    · rw [lt_div_iff₀ hpos]
      nlinarith [mul_nonneg hp.le (by linarith : (0 : ℝ) ≤ -(k : ℝ) - 2)]
    · rw [div_le_iff₀ hpos]
      nlinarith [mul_nonneg hp.le (by linarith : (0 : ℝ) ≤ -(k : ℝ) - 2)]
  · subst h
    have hq : arg z / (((-1 : ℤ) : ℝ)) = -arg z := by
      rw [Int.cast_neg, Int.cast_one, div_neg, div_one]
    rw [hq]
    constructor
    · rintro ⟨h3, _⟩
      exact Or.inr (fun h4 => by linarith)
    · rintro (h3 | h3)
      · exact absurd rfl h3
      · have := lt_of_le_of_ne h2 h3
        exact ⟨by linarith, by linarith⟩
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hpos : (0 : ℝ) < (k : ℝ) := by linarith
    refine ⟨fun _ => Or.inl (by omega), fun _ => ?_⟩
    constructor
    · rw [lt_div_iff₀ hpos]
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hk1)]
    · rw [div_le_iff₀ hpos]
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hk1)]

/-- Clause 7a, exponent `1/n` with `n ≥ 1`: sound for every nonzero complex base. -/
theorem log_cpow_inv_nat_rule (z : ℂ) (hz : z ≠ 0) (n : ℕ) (hn : 0 < n) :
    log (z ^ (1 / (n : ℂ))) = (1 / (n : ℂ)) * log z := by
  have := (log_cpow_inv_int_iff z hz (n : ℤ) (by omega)).mpr (Or.inl (by omega))
  simpa using this

/-- Clause 7b, exponent `-1/n` with `n ≥ 2`: sound for every nonzero complex base. -/
theorem log_cpow_neg_inv_nat_rule (z : ℂ) (hz : z ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    log (z ^ (1 / ((-(n : ℤ) : ℤ) : ℂ))) = (1 / ((-(n : ℤ) : ℤ) : ℂ)) * log z :=
  (log_cpow_inv_int_iff z hz (-(n : ℤ)) (by omega)).mpr (Or.inl (by omega))

/-- Clause 7c (`log(1/x) -> -log(x)`, F12) on a real variable, derived from the F12 locus. -/
theorem log_inv_real_iff (x : ℝ) (hx : x ≠ 0) :
    log (1 / (x : ℂ)) = -log (x : ℂ) ↔ 0 < x := by
  have h := Loci.f12_log_inv_locus (x : ℂ) (ofReal_ne_zero.mpr hx)
  simp only [CasExpr.eval, CasExpr.evalWith, Int.cast_one] at h
  change (log (1 / (x : ℂ)) = -log (x : ℂ) ↔ _) at h
  rw [h]
  rcases lt_or_gt_of_ne hx with h0 | h0
  · exact ⟨fun hh => absurd (arg_ofReal_of_neg h0) hh, fun h1 => absurd h1 (not_lt.mpr h0.le)⟩
  · exact ⟨fun _ => h0, fun _ => by rw [arg_ofReal_of_nonneg h0.le]; exact Real.pi_pos.ne⟩

theorem realOddPow_one_three_neg {x : ℝ} (hx : x < 0) : realOddPow x 1 3 < 0 := by
  unfold realOddPow
  rw [Real.sign_of_neg hx, zpow_one]
  have := Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) (((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ))
  linarith

theorem realOddPow_one_three_pos {x : ℝ} (hx : 0 < x) :
    realOddPow x 1 3 = x ^ ((1 : ℝ) / 3) ∧ 0 < realOddPow x 1 3 := by
  unfold realOddPow
  rw [Real.sign_of_pos hx, zpow_one, one_mul, abs_of_pos hx]
  have e : ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) = (1 : ℝ) / 3 := by norm_num
  rw [e]
  exact ⟨rfl, Real.rpow_pos_of_pos hx _⟩

/-- Clause 7a under `domain:real` with the real cube root the binary uses: the rewrite
`log(x^(1/3)) -> log(x)/3` holds exactly for positive `x`. -/
theorem log_realOddRoot_iff (x : ℝ) (hx : x ≠ 0) :
    log ((realOddPow x 1 3 : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) * log (x : ℂ) ↔ 0 < x := by
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨fun heq => ?_, fun h0 => absurd h0 (not_lt.mpr h.le)⟩
    have him := congrArg Complex.im heq
    rw [log_im, arg_ofReal_of_neg (realOddPow_one_three_neg h), im_ofReal_mul, log_im,
      arg_ofReal_of_neg h] at him
    exfalso
    linarith [Real.pi_pos]
  · refine ⟨fun _ => h, fun _ => ?_⟩
    obtain ⟨e, hpos⟩ := realOddPow_one_three_pos h
    rw [e, ← ofReal_log (Real.rpow_nonneg h.le _), Real.log_rpow h, ← ofReal_log h.le]
    push_cast
    ring

/-- Live: `log((-8)^(1/3))` is `log(-2)`, while `log(x^(1/3))` became `log(x)/3`. -/
theorem log_realOddRoot_neg_eight_witness :
    log ((realOddPow (-8) 1 3 : ℝ) : ℂ) ≠ ((1 / 3 : ℝ) : ℂ) * log ((-8 : ℝ) : ℂ) := by
  intro h
  have := (log_realOddRoot_iff (-8) (by norm_num)).mp h
  norm_num at this

/-! ## Clause 8: `log(%e^x) -> x` -/

/-- Clause 8a, exponent known real: sound. -/
theorem log_exp_real_rule (x : ℝ) : log (exp (x : ℂ)) = x :=
  (log_exp_iff _).mpr ⟨by rw [ofReal_im]; linarith [Real.pi_pos], by
    rw [ofReal_im]; exact Real.pi_pos.le⟩

/-- Clause 8b, exponent `%i*y` with `y` real (simp.lisp 1219-1222): the exact locus. -/
theorem log_exp_I_mul_iff (y : ℝ) : log (exp (I * y)) = I * y ↔ -π < y ∧ y ≤ π := by
  have him : (I * (y : ℂ)).im = y := by simp
  rw [log_exp_iff, him]

/-- Live, with `logexpand:false` and `domain:complex`: `log(exp(4*%i))` returns `4*%i`. -/
theorem log_exp_four_I_witness : log (exp (I * ((4 : ℝ) : ℂ))) ≠ I * ((4 : ℝ) : ℂ) := by
  intro h
  have h2 := ((log_exp_I_mul_iff 4).mp h).2
  linarith [Real.pi_lt_d2]

/-- The value the same session's `carg(exp(4*%i))` reports: `4 - 2*%pi`. -/
theorem log_exp_four_I_value :
    log (exp (I * ((4 : ℝ) : ℂ))) = I * ((4 - 2 * π : ℝ) : ℂ) := by
  have hper : exp (I * ((4 : ℝ) : ℂ)) = exp (I * ((4 - 2 * π : ℝ) : ℂ)) := by
    rw [show I * ((4 : ℝ) : ℂ) = I * ((4 - 2 * π : ℝ) : ℂ) + 2 * π * I by push_cast; ring,
      exp_add, exp_two_pi_mul_I, mul_one]
  rw [hper]
  exact (log_exp_I_mul_iff _).mpr
    ⟨by linarith [Real.pi_lt_d2], by linarith [Real.pi_gt_three]⟩

/-! ## Clauses 10, 11, 12, 13, 14 -/

theorem arg_natCast (d : ℕ) : arg (d : ℂ) = 0 := by
  rw [← ofReal_natCast, arg_ofReal_of_nonneg (Nat.cast_nonneg d)]

/-- Clause 10, `log(1/d) -> -log(d)` for a positive integer `d`. -/
theorem log_inv_nat_rule (d : ℕ) : log ((d : ℂ)⁻¹) = -log (d : ℂ) :=
  log_inv _ (by rw [arg_natCast]; exact Real.pi_pos.ne)

/-- Clause 11, `log(n/d) -> log(n) - log(d)` under `logexpand:super`; `n` may be negative. -/
theorem log_rat_rule (n : ℤ) (hn : n ≠ 0) (d : ℕ) (hd : 0 < d) :
    log ((n : ℂ) / (d : ℂ)) = log (n : ℂ) - log (d : ℂ) := by
  have hdr : (0 : ℝ) < ((d : ℝ))⁻¹ := by positivity
  have h1 : (n : ℂ) / (d : ℂ) = (((d : ℝ)⁻¹ : ℝ) : ℂ) * (n : ℂ) := by push_cast; ring
  have h2 : ((Real.log (d : ℝ) : ℝ) : ℂ) = log (d : ℂ) := by
    rw [ofReal_log (Nat.cast_nonneg d), ofReal_natCast]
  rw [h1, log_ofReal_mul hdr (by exact_mod_cast hn), Real.log_inv, ofReal_neg, h2]
  ring

/-- Clause 12, `log(x*y) -> log(x) + log(y)` under `logexpand:all`: the exact locus. -/
theorem log_mul_rule_iff {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log (x * y) = log x + log y ↔ -π < arg x + arg y ∧ arg x + arg y ≤ π := by
  rw [log_mul_eq_add_log_iff hx hy, Set.mem_Ioc]

theorem log_mul_real_iff (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    log ((x : ℂ) * (y : ℂ)) = log (x : ℂ) + log (y : ℂ) ↔ 0 < x ∨ 0 < y := by
  rw [log_mul_rule_iff (ofReal_ne_zero.mpr hx) (ofReal_ne_zero.mpr hy),
    arg_add_real_range_iff x y hx hy]

theorem log_mul_neg_witness :
    log (((-2 : ℝ) : ℂ) * ((-2 : ℝ) : ℂ)) ≠ log ((-2 : ℝ) : ℂ) + log ((-2 : ℝ) : ℂ) := by
  intro h
  have := (log_mul_real_iff (-2) (-2) (by norm_num) (by norm_num)).mp h
  norm_num at this

/-- Clause 13, `log(product(f(i), i, ...)) -> sum(log(f(i)), i, ...)`: the exact locus. -/
theorem log_prod_iff {ι : Type*} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, f i ≠ 0) :
    log (∏ i ∈ s, f i) = ∑ i ∈ s, log (f i) ↔
      -π < ∑ i ∈ s, arg (f i) ∧ ∑ i ∈ s, arg (f i) ≤ π := by
  have hexp : exp (∑ i ∈ s, log (f i)) = ∏ i ∈ s, f i := by
    rw [exp_sum]
    exact Finset.prod_congr rfl (fun i hi => exp_log (hf i hi))
  have him : (∑ i ∈ s, log (f i)).im = ∑ i ∈ s, arg (f i) := by
    rw [im_sum]
    simp only [log_im]
  rw [← hexp, ← him]
  exact log_exp_iff _

/-- Clause 14, `lognegint`: `log(-n) -> log(n) + %i*%pi` for a positive `n`. -/
theorem log_neg_pos_rule (x : ℝ) (hx : 0 < x) : log (-(x : ℂ)) = log (x : ℂ) + π * I := by
  rw [show -(x : ℂ) = (x : ℂ) * (-1) by ring, log_ofReal_mul hx (by norm_num), log_neg_one,
    ofReal_log hx.le]

#print axioms log_exp_I_mul_iff
#print axioms log_exp_four_I_witness
#print axioms log_cpow_inv_int_iff
#print axioms log_realOddRoot_iff
#print axioms log_prod_iff

end CasAudit.Maxima
