import CasAudit.Expr
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
import LeanCert.Tactic

set_option leancert.trust "kernel"

/-!
# Four leads named in the wave-one handoff (`F26`–`F28`, and one recorded rejection)

Each section fixes the denotation of the CAS heads it uses, says where that denotation comes
from, and proves both sides: the refutation at a named point and the region where the system's
rule is right.

## What each theorem says, with the domain names removed

**`F26`, Giac `asin(sin(z))` in complex mode.** Giac prints
`(-1)^n*(z-n*pi)` with `n = floor(z/pi+1/2+i/2)`.

* `principalArcsin_sin_strip`: if `Re z` is within `π/2` of `kπ` (strictly), then the principal
  arcsine of `sin z` is `(-1)^k (z - kπ)`. This is the true period-index formula. The index is
  the real integer `k`, and the imaginary part of `z` plays no role.
* `giacAsinSin_eq`: Giac's expression equals `(-1)^k e^(-πm) (z - kπ - mπi)` with
  `k = ⌊Re z/π + 1/2⌋` and `m = ⌊Im z/π + 1/2⌋`.
* `giac_asin_sin_agrees_iff`: on the open strips, Giac's expression equals the principal value
  exactly when `e^(-πm) (u - mπi) = u`, where `u = z - kπ`.
* `giac_asin_sin_locus`: off the lines `Re z = kπ`, that happens exactly when
  `-π/2 ≤ Im z < π/2`.
* `giac_asin_sin_sound_on_im_strip`: inside `-π/2 ≤ Im z < π/2` Giac's expression is right
  (lines `Re z = kπ` included).
* `f26_giac_asin_sin_complex_period_index_false`: at `z = 1 + 4i` the principal value is
  `1 + 4i` and Giac's expression is a different number.
* `f26_giac_asin_sin_not_a_preimage`: at `z = 1 + 4i` the sine of Giac's expression is not
  `sin z`, so the expression is not a value of any branch of the inverse sine.

**`F27`, Giac `integrate(1/(x-1),x,0,2)` returns `0`.**

* `f27_giac_integrate_simple_pole_false`: `1/(x-1)` is not integrable on `[0,2]`; cutting out
  `(1-ε, 1+ε)` gives integral exactly `0` for small `ε > 0`, so the limit of symmetric
  truncations (the Cauchy principal value) is `0`; cutting out `(1-ε, 1+2ε)` gives `-log 2`,
  so the limit depends on how the pole is approached.
* `integral_eq_zero_of_odd_about_midpoint` and `giac_odd_about_midpoint_rule_sound_iff`: for a
  function with `f(a+b-x) = -f(x)`, "the function is integrable on `[a,b]` and its integral is
  `0`" holds exactly when the function is integrable. Giac's shortcut is right under that one
  extra condition.
* `giac_odd_about_midpoint_rule_unsound_for_simple_pole`: for `a < b` the function
  `1/(x - (a+b)/2)` is never integrable on `[a,b]`.

**`F28`, SymPy `integrate(x**a*x**b, (x,0,1))` returns
`Piecewise((1/(a+b+1), Ne(a,-b-1)), (oo, True))`.**

* `sympy_cpow_mul_integrable_iff`: `x^a x^b` is integrable on `(0,1)` exactly when
  `Re(a+b) > -1`.
* `sympy_cpow_mul_integral`: when `Re(a+b) > -1` the integral is `1/(a+b+1)`.
* `sympy_cpow_mul_first_branch_sound_iff`: "integrable with integral `1/(a+b+1)`" holds
  exactly when `Re(a+b) > -1`.
* `f28_sympy_integrate_cpow_mul_missing_convergence_false`: `a = 0`, `b = -2` satisfies
  SymPy's branch condition `a ≠ -b-1`, the integrand is not integrable, and SymPy's value
  there is `-1`.

**Rejected lead, FriCAS `rootSimp(sqrt(z^2))` returns `z`.** The FriCAS documentation of
`rootSimp` states that the transformation is not valid for all complex numbers, so this is
documented behaviour.

* `fricas_rootSimp_sqrt_sq_locus`: the principal square root of `z^2` is `z` exactly when
  `Re z > 0`, or `Re z = 0` and `Im z ≥ 0`.
-/

namespace CasAudit.Findings

open Complex MeasureTheory Filter Set
open scoped Real Topology

/-! ### F26: Giac 2.0.0 — `asin(sin(z))` under `complex_mode:=1; assume(z,complex)`

Giac returns `(-1)^(floor(z/pi+1/2+i/2))*(z-floor(z/pi+1/2+i/2)*pi)`.
Source: `src/usual.cc:2326–2330`, `gen n=_round(a/cste,contextptr);
return symbolic(at_pow,makesequence(-1,n))*(a-n*cste);`. `_round` is applied to the whole
complex quotient.

Denotations, each checked on the live binary (`repros/transcripts/F26-giac-asin-sin.txt`):

* `asin`: the principal inverse sine, `principalArcsin` of `CasAudit.Expr`. Giac's own numeric
  `asin(evalf(sin(1+4*i)))` returns `1+4*i`, which is the principal value.
* `floor` of a complex number: coordinatewise, `floor(1.7+2.3*i) = 1+2*i`, `floor(-1.5-0.5*i) =
  -2-i`. This is `giacFloor`.
* `round(w)`: Giac itself prints it as `floor(w+1/2+i/2)`.
* `(-1)^w` for complex `w`: the principal power, `evalf((-1)^i) = evalf(exp(-pi))`. This is
  Mathlib's `(-1 : ℂ) ^ w`.
-/

/-- Giac's `floor` on a complex number: the floor of each coordinate. -/
noncomputable def giacFloor (w : ℂ) : ℂ := (⌊w.re⌋ : ℂ) + (⌊w.im⌋ : ℂ) * I

/-- The expression Giac prints for `asin(sin(z))` in complex mode, read with the denotations
listed above. -/
noncomputable def giacAsinSin (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ giacFloor (z / (π : ℂ) + 1 / 2 + I / 2) *
    (z - giacFloor (z / (π : ℂ) + 1 / 2 + I / 2) * (π : ℂ))

/-- The principal inverse sine undoes sine on the open strip `|Re u| < π/2`. -/
theorem principalArcsin_sin_of_abs_re_lt (u : ℂ) (hu : |u.re| < π / 2) :
    principalArcsin (sin u) = u := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hu
  have hπ := Real.pi_pos
  have hcos : 0 < (cos u).re := by
    rw [cos_eq u]
    have hc : 0 < Real.cos u.re := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
    have : ((cos (u.re : ℂ)) * cosh (u.im : ℂ) - sin (u.re : ℂ) * sinh (u.im : ℂ) * I).re =
        Real.cos u.re * Real.cosh u.im := by
      rw [← ofReal_cos, ← ofReal_sin, ← ofReal_cosh, ← ofReal_sinh]
      simp only [sub_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      ring
    rw [this]
    exact mul_pos hc (Real.cosh_pos _)
  have hsq : 1 - sin u ^ 2 = cos u ^ 2 := by
    linear_combination -(cos_sq_add_sin_sq u)
  have hexp : I * sin u + cos u = exp (I * u) := by
    rw [mul_comm I u, exp_mul_I]
    ring
  unfold principalArcsin
  rw [hsq, one_div, sq_cpow_two_inv hcos, hexp,
    log_exp (by rw [I_mul_im]; linarith) (by rw [I_mul_im]; linarith)]
  linear_combination (-u) * I_mul_I

/-- The period-index formula for the principal inverse sine: on `|Re z - kπ| < π/2`,
`asin(sin z) = (-1)^k (z - kπ)`. -/
theorem principalArcsin_sin_strip (z : ℂ) (k : ℤ) (h : |z.re - k * π| < π / 2) :
    principalArcsin (sin z) = (-1 : ℂ) ^ k * (z - k * π) := by
  rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [(even_two_mul j).neg_one_zpow, one_mul]
    have hs : sin z = sin (z - ((2 * j : ℤ) : ℂ) * π) := by
      rw [sin_eq_sin_iff]
      exact ⟨-j, Or.inl (by push_cast; ring)⟩
    have hre : (z - ((2 * j : ℤ) : ℂ) * π).re = z.re - ((2 * j : ℤ) : ℝ) * π := by simp
    rw [hs]
    exact principalArcsin_sin_of_abs_re_lt _ (by rw [hre]; exact h)
  · rw [(odd_two_mul_add_one j).neg_one_zpow]
    have hs : sin z = sin (-1 * (z - ((2 * j + 1 : ℤ) : ℂ) * π)) := by
      rw [sin_eq_sin_iff]
      exact ⟨j, Or.inr (by push_cast; ring)⟩
    have hre : (-1 * (z - ((2 * j + 1 : ℤ) : ℂ) * π)).re =
        -(z.re - ((2 * j + 1 : ℤ) : ℝ) * π) := by simp
    rw [hs]
    exact principalArcsin_sin_of_abs_re_lt _ (by rw [hre, abs_neg]; exact h)

/-- Giac's expression in closed form: `(-1)^k e^(-πm) (z - kπ - mπi)` with
`k = ⌊Re z/π + 1/2⌋`, `m = ⌊Im z/π + 1/2⌋`. -/
theorem giacAsinSin_eq (z : ℂ) :
    giacAsinSin z =
      (-1 : ℂ) ^ ⌊z.re / π + 1 / 2⌋ * (Real.exp (-(π * ⌊z.im / π + 1 / 2⌋)) : ℂ) *
        (z - ⌊z.re / π + 1 / 2⌋ * π - ⌊z.im / π + 1 / 2⌋ * π * I) := by
  have hre : (z / (π : ℂ) + 1 / 2 + I / 2).re = z.re / π + 1 / 2 := by simp
  have him : (z / (π : ℂ) + 1 / 2 + I / 2).im = z.im / π + 1 / 2 := by simp
  unfold giacAsinSin giacFloor
  rw [hre, him]
  generalize ⌊z.re / π + 1 / 2⌋ = k
  generalize ⌊z.im / π + 1 / 2⌋ = m
  have hpow : (-1 : ℂ) ^ ((k : ℂ) + (m : ℂ) * I) =
      (-1 : ℂ) ^ k * (Real.exp (-(π * m)) : ℂ) := by
    rw [cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0), log_neg_one]
    have harg : (π : ℂ) * I * ((k : ℂ) + (m : ℂ) * I) =
        (k : ℂ) * ((π : ℂ) * I) + ((-(π * m) : ℝ) : ℂ) := by
      push_cast
      linear_combination ((π : ℂ) * m) * I_mul_I
    rw [harg, Complex.exp_add, exp_int_mul, exp_pi_mul_I, ofReal_exp]
  rw [hpow]
  ring

private theorem floor_add_half_eq (x : ℝ) (k : ℤ) (h : |x - k * π| < π / 2) :
    ⌊x / π + 1 / 2⌋ = k := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hx : x / π = (x - k * π) / π + k := by
    field_simp
    ring
  have hlo : -(1 / 2 : ℝ) < (x - k * π) / π := by
    rw [lt_div_iff₀ hπ]
    linarith
  have hhi : (x - k * π) / π < 1 / 2 := by
    rw [div_lt_iff₀ hπ]
    linarith
  rw [Int.floor_eq_iff]
  constructor <;> linarith

private theorem floor_add_half_eq_zero_iff (y : ℝ) :
    ⌊y / π + 1 / 2⌋ = 0 ↔ -(π / 2) ≤ y ∧ y < π / 2 := by
  have hπ := Real.pi_pos
  rw [Int.floor_eq_zero_iff, Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : -(1 / 2 : ℝ) ≤ y / π := by linarith
    have h2' : y / π < 1 / 2 := by linarith
    rw [le_div_iff₀ hπ] at h1'
    rw [div_lt_iff₀ hπ] at h2'
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have h1' : -(1 / 2 : ℝ) ≤ y / π := by
      rw [le_div_iff₀ hπ]
      linarith
    have h2' : y / π < 1 / 2 := by
      rw [div_lt_iff₀ hπ]
      linarith
    constructor <;> linarith

/-- On the open strips `|Re z - kπ| < π/2`, Giac's expression equals the principal value
exactly when `e^(-πm) (u - mπi) = u`, where `u = z - kπ` and `m = ⌊Im z/π + 1/2⌋`. -/
theorem giac_asin_sin_agrees_iff (z : ℂ) (k : ℤ) (hk : |z.re - k * π| < π / 2) :
    giacAsinSin z = principalArcsin (sin z) ↔
      (Real.exp (-(π * ⌊z.im / π + 1 / 2⌋)) : ℂ) *
        (z - k * π - ⌊z.im / π + 1 / 2⌋ * π * I) = z - k * π := by
  rw [giacAsinSin_eq, principalArcsin_sin_strip z k hk, floor_add_half_eq z.re k hk, mul_assoc]
  exact mul_right_inj' (zpow_ne_zero _ (by norm_num))

/-- Inside `-π/2 ≤ Im z < π/2` Giac's expression is the principal value. -/
theorem giac_asin_sin_sound_on_im_strip (z : ℂ) (k : ℤ) (hk : |z.re - k * π| < π / 2)
    (h1 : -(π / 2) ≤ z.im) (h2 : z.im < π / 2) :
    giacAsinSin z = principalArcsin (sin z) := by
  rw [giac_asin_sin_agrees_iff z k hk, (floor_add_half_eq_zero_iff z.im).mpr ⟨h1, h2⟩]
  simp

/-- The exact region where Giac's complex-mode formula for `asin(sin(z))` is right: off the
lines `Re z = kπ` and off the strip boundaries, it is right exactly when
`-π/2 ≤ Im z < π/2`. -/
theorem giac_asin_sin_locus (z : ℂ) (k : ℤ) (hk : |z.re - k * π| < π / 2)
    (hne : z.re ≠ k * π) :
    giacAsinSin z = principalArcsin (sin z) ↔ -(π / 2) ≤ z.im ∧ z.im < π / 2 := by
  have hπ := Real.pi_pos
  rw [giac_asin_sin_agrees_iff z k hk, ← floor_add_half_eq_zero_iff z.im]
  generalize ⌊z.im / π + 1 / 2⌋ = m
  constructor
  · intro h
    have hre := congrArg Complex.re h
    rw [re_ofReal_mul] at hre
    have e1 : (z - (k : ℂ) * π - (m : ℂ) * π * I).re = z.re - k * π := by simp
    have e2 : (z - (k : ℂ) * π).re = z.re - k * π := by simp
    rw [e1, e2] at hre
    have hu : z.re - k * π ≠ 0 := sub_ne_zero.mpr hne
    have hE : Real.exp (-(π * m)) = 1 :=
      mul_right_cancel₀ hu (hre.trans (one_mul _).symm)
    rw [Real.exp_eq_one_iff] at hE
    have h0 : π * (m : ℝ) = 0 := by linarith
    have hm : (m : ℝ) = 0 := (mul_eq_zero.mp h0).resolve_left hπ.ne'
    exact_mod_cast hm
  · rintro rfl
    simp

private theorem one_add_four_I_strip :
    |(1 + 4 * I : ℂ).re - ((0 : ℤ) : ℝ) * π| < π / 2 := by
  have hπ3 := Real.pi_gt_three
  have hre : (1 + 4 * I : ℂ).re = 1 := by simp
  rw [hre, Int.cast_zero, zero_mul, sub_zero, abs_one]
  linarith

theorem f26_giac_asin_sin_complex_period_index_false :
    principalArcsin (sin (1 + 4 * I)) = 1 + 4 * I ∧
      giacAsinSin (1 + 4 * I) ≠ principalArcsin (sin (1 + 4 * I)) := by
  have hπ4 := Real.pi_lt_d2
  refine ⟨?_, fun h => ?_⟩
  · have hs := principalArcsin_sin_strip (1 + 4 * I) 0 one_add_four_I_strip
    simpa using hs
  · have hne : (1 + 4 * I : ℂ).re ≠ ((0 : ℤ) : ℝ) * π := by simp
    have hlt := ((giac_asin_sin_locus (1 + 4 * I) 0 one_add_four_I_strip hne).mp h).2
    have him : (1 + 4 * I : ℂ).im = 4 := by simp
    rw [him] at hlt
    linarith

#assert_trust kernel f26_giac_asin_sin_complex_period_index_false

/-- At `1 + 4i` Giac's expression is `e^(-π) (1 + (4 - π) i)`. -/
theorem giacAsinSin_one_add_four_I :
    giacAsinSin (1 + 4 * I) = (Real.exp (-π) : ℂ) * (1 + (4 - (π : ℂ)) * I) := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  have hre : (1 + 4 * I : ℂ).re = 1 := by simp
  have him : (1 + 4 * I : ℂ).im = 4 := by simp
  have hk : ⌊(1 + 4 * I : ℂ).re / π + 1 / 2⌋ = 0 :=
    floor_add_half_eq _ 0 one_add_four_I_strip
  have hm : ⌊(1 + 4 * I : ℂ).im / π + 1 / 2⌋ = 1 := by
    rw [him, Int.floor_eq_iff]
    have h4 : 1 < 4 / π := by
      rw [lt_div_iff₀ hπ]
      linarith
    have h4' : 4 / π < 3 / 2 := by
      rw [div_lt_iff₀ hπ]
      linarith
    constructor
    · push_cast
      linarith
    · push_cast
      linarith
  rw [giacAsinSin_eq, hk, hm]
  simp only [zpow_zero, Int.cast_zero, Int.cast_one, mul_one, one_mul, zero_mul, sub_zero]
  ring

/-- Giac's expression is not a value of any branch of the inverse sine at `1 + 4i`: its sine
is not `sin(1 + 4i)`. -/
theorem f26_giac_asin_sin_not_a_preimage :
    sin (giacAsinSin (1 + 4 * I)) ≠ sin (1 + 4 * I) := by
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  have hE0 : 0 < Real.exp (-π) := Real.exp_pos _
  have hE1 : Real.exp (-π) < 1 := by
    have hlt : Real.exp (-π) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_zero] at hlt
  have hprod : Real.exp (-π) * (4 - π) < 1 := by
    have := mul_lt_mul'' hE1 (by linarith : 4 - π < 1) hE0.le (by linarith : (0 : ℝ) ≤ 4 - π)
    linarith
  have hprod0 : 0 < Real.exp (-π) * (4 - π) := mul_pos hE0 (by linarith)
  have e1 : (1 + 4 * I : ℂ).im = 4 := by simp
  have ew : ((Real.exp (-π) : ℂ) * (1 + (4 - (π : ℂ)) * I)).im = Real.exp (-π) * (4 - π) := by
    rw [im_ofReal_mul]
    simp
  rw [giacAsinSin_one_add_four_I]
  intro h
  rw [sin_eq_sin_iff] at h
  obtain ⟨j, hj | hj⟩ := h
  · have him := congrArg Complex.im hj
    rw [e1, add_im, ew] at him
    have e2 : (2 * (j : ℂ) * (π : ℂ)).im = 0 := by simp
    rw [e2] at him
    linarith
  · have him := congrArg Complex.im hj
    rw [e1, sub_im, ew] at him
    have e2 : ((2 * (j : ℂ) + 1) * (π : ℂ)).im = 0 := by simp
    rw [e2] at him
    linarith

#assert_trust kernel f26_giac_asin_sin_not_a_preimage

/-! ### F27: Giac 2.0.0 — `integrate(1/(x-1),x,0,2)` returns `0`

The integrand is the real function `x ↦ (x - 1)⁻¹`. Mathlib's interval integral is the
Lebesgue integral, and it is defined to be `0` for a non-integrable function, so the claim
"the integral is `0`" is stated here as the pair (integrable, value) and refuted through its
first component.

Source: `src/intgab.cc:1322–1332`. When the integrand is odd about the midpoint of the
interval (`eo==2`), `intgab` sets `res=0` and returns. The check for singularities in between
is compiled out (`#if 0 // set to 1 if you want to check for singularities before returning 0`).
In `src/intg.cc:4488–4501` the same check runs after `intgab` only in the GeoGebra and HP
calculator modes, where a pole with nonzero residue makes the answer `undef`.
The manual (§13.3.1) says the command "returns the exact value of the definite integral if the
computation was successful or an unevaluated integral otherwise" and does not mention
principal values. The same binary returns `undef` for `integrate(1/x,x,-1,2)`, whose principal
value is `ln(2)`. -/

private theorem trunc_left (ε : ℝ) (hε : 0 < ε) :
    ∫ x in (0 : ℝ)..(1 - ε), (x - 1)⁻¹ = Real.log ε := by
  have h : ∫ x in (0 : ℝ)..(1 - ε), (x - 1)⁻¹ = ∫ x in (0 - 1 : ℝ)..(1 - ε - 1), x⁻¹ :=
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => t⁻¹) 1
  rw [h, integral_inv_of_neg (by norm_num) (by linarith)]
  congr 1
  ring

private theorem trunc_right (δ : ℝ) (hδ : 0 < δ) :
    ∫ x in (1 + δ)..(2 : ℝ), (x - 1)⁻¹ = -Real.log δ := by
  have h : ∫ x in (1 + δ)..(2 : ℝ), (x - 1)⁻¹ = ∫ x in (1 + δ - 1)..(2 - 1 : ℝ), x⁻¹ :=
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => t⁻¹) 1
  rw [h, integral_inv_of_pos (by linarith) (by norm_num), ← Real.log_inv]
  congr 1
  ring

theorem f27_giac_integrate_simple_pole_false :
    ¬ IntervalIntegrable (fun x : ℝ => (x - 1)⁻¹) volume 0 2 ∧
      Tendsto (fun ε : ℝ => (∫ x in (0 : ℝ)..(1 - ε), (x - 1)⁻¹) +
        ∫ x in (1 + ε)..(2 : ℝ), (x - 1)⁻¹) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε : ℝ => (∫ x in (0 : ℝ)..(1 - ε), (x - 1)⁻¹) +
        ∫ x in (1 + 2 * ε)..(2 : ℝ), (x - 1)⁻¹) (𝓝[>] 0) (𝓝 (-Real.log 2)) := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine ⟨fun h => ?_, ?_, ?_⟩
  · rcases intervalIntegrable_sub_inv_iff.mp h with h | h
    · norm_num at h
    · apply h
      rw [Set.uIcc_of_le (by norm_num)]
      constructor <;> norm_num
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos] with ε hε
    rw [trunc_left ε hε, trunc_right ε hε]
    ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos] with ε hε
    rw [trunc_left ε hε, trunc_right (2 * ε) (by linarith),
      Real.log_mul (by norm_num) hε.ne']
    ring

#assert_trust kernel f27_giac_integrate_simple_pole_false

/-- The identity behind Giac's shortcut: an integrand that is odd about the midpoint of
`[a, b]` has interval integral `0`. In Mathlib this also holds for a non-integrable function,
whose integral is `0` by definition, which is why the next theorem states the rule with
integrability. -/
theorem integral_eq_zero_of_odd_about_midpoint (f : ℝ → ℝ) (a b : ℝ)
    (hodd : ∀ x, f (a + b - x) = -f x) : ∫ x in a..b, f x = 0 := by
  have h := intervalIntegral.integral_comp_sub_left f (a + b) (a := a) (b := b)
  simp only [hodd, intervalIntegral.integral_neg, add_sub_cancel_right,
    add_sub_cancel_left] at h
  linarith

/-- Giac's rule "odd about the midpoint, so the definite integral is `0`" gives the value of
the integral exactly when the integrand is integrable. -/
theorem giac_odd_about_midpoint_rule_sound_iff (f : ℝ → ℝ) (a b : ℝ)
    (hodd : ∀ x, f (a + b - x) = -f x) :
    (IntervalIntegrable f volume a b ∧ ∫ x in a..b, f x = 0) ↔
      IntervalIntegrable f volume a b :=
  ⟨And.left, fun h => ⟨h, integral_eq_zero_of_odd_about_midpoint f a b hodd⟩⟩

/-- A simple pole at the midpoint is odd about the midpoint and never integrable, so the rule
is wrong for every such input with `a < b`. -/
theorem giac_odd_about_midpoint_rule_unsound_for_simple_pole (a b : ℝ) (hab : a < b) :
    (∀ x : ℝ, (a + b - x - (a + b) / 2)⁻¹ = -(x - (a + b) / 2)⁻¹) ∧
      ¬ IntervalIntegrable (fun x : ℝ => (x - (a + b) / 2)⁻¹) volume a b := by
  refine ⟨fun x => ?_, fun h => ?_⟩
  · rw [← inv_neg]
    congr 1
    ring
  · rcases intervalIntegrable_sub_inv_iff.mp h with h | h
    · exact hab.ne h
    · apply h
      rw [Set.uIcc_of_le hab.le]
      constructor <;> linarith

/-! ### F28: SymPy 1.14.0 — `integrate(x**a*x**b, (x, 0, 1))`

SymPy returns `Piecewise((1/(a + b + 1), Ne(a, -b - 1)), (oo, True))` for unrestricted
symbols `a`, `b` (and for `real=True` symbols). With `conds='none'` it returns `1/(a + b + 1)`.

Denotation: `x**a` with `x` in `(0, 1)` and complex `a` is the principal power
`(x : ℂ) ^ a = exp (a * log x)`. On a positive real base every branch convention for a
complex power gives this value. The integral is over the real interval `(0, 1)`.

Source: `sympy/core/expr.py:967` (`Expr._eval_interval`), `C = self.subs(x, c)`. The
antiderivative is `x*x**a*x**b/(a + b + 1)`, and substituting `x = 0` gives
`0*0**a*0**b`, which `Mul` evaluates to `0` for symbolic exponents. For
`integrate(x**a, (x, 0, 1))` the antiderivative is `x**(a + 1)/(a + 1)`, the substitution
keeps `0**(a + 1)`, and the answer `-0**(a + 1)/(a + 1) + 1/(a + 1)` diverges after
specialising `a = -2`. -/

private theorem cpow_mul_eqOn (a b : ℂ) :
    Set.EqOn (fun x : ℝ => (x : ℂ) ^ a * (x : ℂ) ^ b) (fun x : ℝ => (x : ℂ) ^ (a + b))
      (Set.Ioi 0) := by
  intro x hx
  exact (cpow_add a b (ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne')).symm

/-- `x^a x^b` is integrable on `(0, 1)` exactly when `Re(a + b) > -1`. -/
theorem sympy_cpow_mul_integrable_iff (a b : ℂ) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ a * (x : ℂ) ^ b) volume 0 1 ↔
      -1 < (a + b).re := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    integrableOn_congr_fun ((cpow_mul_eqOn a b).mono Set.Ioo_subset_Ioi_self) measurableSet_Ioo]
  exact intervalIntegral.integrableOn_Ioo_cpow_iff zero_lt_one

/-- Inside the convergence region the value is SymPy's `1/(a + b + 1)`. -/
theorem sympy_cpow_mul_integral (a b : ℂ) (h : -1 < (a + b).re) :
    ∫ x in (0 : ℝ)..1, (x : ℂ) ^ a * (x : ℂ) ^ b = 1 / (a + b + 1) := by
  have hne : a + b + 1 ≠ 0 := by
    intro h0
    have hre : (a + b + 1).re = (a + b).re + 1 := by simp
    rw [h0, Complex.zero_re] at hre
    linarith
  have hcongr : ∫ x in (0 : ℝ)..1, (x : ℂ) ^ a * (x : ℂ) ^ b =
      ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (a + b) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    exact cpow_mul_eqOn a b hx.1
  rw [hcongr, integral_cpow (Or.inl h)]
  simp [zero_cpow hne]

/-- The exact condition under which the first branch of SymPy's `Piecewise` is right. -/
theorem sympy_cpow_mul_first_branch_sound_iff (a b : ℂ) :
    (IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ a * (x : ℂ) ^ b) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, (x : ℂ) ^ a * (x : ℂ) ^ b = 1 / (a + b + 1)) ↔ -1 < (a + b).re :=
  ⟨fun h => (sympy_cpow_mul_integrable_iff a b).mp h.1,
    fun h => ⟨(sympy_cpow_mul_integrable_iff a b).mpr h, sympy_cpow_mul_integral a b h⟩⟩

theorem f28_sympy_integrate_cpow_mul_missing_convergence_false :
    ∃ a b : ℂ, a ≠ -b - 1 ∧
      ¬ IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ a * (x : ℂ) ^ b) volume 0 1 ∧
      1 / (a + b + 1) = -1 := by
  refine ⟨0, -2, by norm_num, ?_, by norm_num⟩
  rw [sympy_cpow_mul_integrable_iff]
  norm_num

#assert_trust kernel f28_sympy_integrate_cpow_mul_missing_convergence_false

/-! ### Rejected lead: FriCAS 1.4.0 — `rootSimp(sqrt(z^2))` returns `z`

Documented behaviour. `manip.spad` (`AlgebraicManipulations`) specifies:
"rootSimp(f) transforms every radical of the form `(a * b^(q*n+r))^(1/n)` appearing in f into
`b^q * (a * b^r)^(1/n)`. This transformation is not in general valid for all complex numbers
b." With `a = 1`, `b = z`, `n = 2`, `q = 1`, `r = 0` this is `sqrt(z^2) → z`.

The theorem below is the region the documentation's caveat refers to, with `sqrt` read as the
principal square root (`CasExpr.sqrt`). It is not a finding. -/

theorem fricas_rootSimp_sqrt_sq_locus (z : ℂ) :
    (CasExpr.sqrt (.powInt (.var 0) 2)).eval (fun _ => z) =
      (CasExpr.var 0).eval (fun _ => z) ↔ 0 < z.re ∨ (z.re = 0 ∧ 0 ≤ z.im) := by
  change (z ^ (2 : ℤ)) ^ ((1 : ℂ) / 2) = z ↔ _
  rw [zpow_two, ← sq, one_div]
  constructor
  · intro h
    have hre : 0 ≤ z.re := by
      rw [← h, cpow_inv_two_re]
      exact Real.sqrt_nonneg _
    rcases hre.lt_or_eq with hpos | hzero
    · exact Or.inl hpos
    · refine Or.inr ⟨hzero.symm, ?_⟩
      have him0 : 0 ≤ (z ^ 2).im := by
        rw [sq, mul_im, ← hzero]
        simp
      rw [← h, cpow_inv_two_im_eq_sqrt him0]
      exact Real.sqrt_nonneg _
  · rintro (h | ⟨hre, him⟩)
    · exact sq_cpow_two_inv h
    · have hsqre : (z ^ 2).re = -(z.im ^ 2) := by
        rw [sq, mul_re, hre]
        ring
      have hsqim : (z ^ 2).im = 0 := by
        rw [sq, mul_im, hre]
        ring
      have hnorm : ‖z ^ 2‖ = z.im ^ 2 := by
        rw [norm_pow, Complex.sq_norm, normSq_apply, hre]
        ring
      apply Complex.ext
      · rw [cpow_inv_two_re, hnorm, hsqre, hre]
        simp
      · rw [cpow_inv_two_im_eq_sqrt (by rw [hsqim]), hnorm, hsqre,
          show (z.im ^ 2 - -(z.im ^ 2)) / 2 = z.im ^ 2 by ring, Real.sqrt_sq him]

#assert_trust kernel fricas_rootSimp_sqrt_sq_locus

end CasAudit.Findings

#print axioms CasAudit.Findings.f26_giac_asin_sin_complex_period_index_false
#print axioms CasAudit.Findings.f26_giac_asin_sin_not_a_preimage
#print axioms CasAudit.Findings.giac_asin_sin_locus
#print axioms CasAudit.Findings.principalArcsin_sin_strip
#print axioms CasAudit.Findings.f27_giac_integrate_simple_pole_false
#print axioms CasAudit.Findings.giac_odd_about_midpoint_rule_sound_iff
#print axioms CasAudit.Findings.f28_sympy_integrate_cpow_mul_missing_convergence_false
#print axioms CasAudit.Findings.sympy_cpow_mul_first_branch_sound_iff
#print axioms CasAudit.Findings.fricas_rootSimp_sqrt_sq_locus
