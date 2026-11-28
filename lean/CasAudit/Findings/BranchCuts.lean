import CasAudit.Expr
import LeanCert.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option leancert.trust "kernel"

/-!
# Kernel-Checked Refutations: Simplification Under Branch Cuts (`F01`–`F15`, `F24`–`F25`)

Every theorem in this module refutes an actual symbolic simplification or evaluation
emitted by one of the five free computer algebra systems (SymPy 1.14.0, SageMath 10.10,
FriCAS 1.4.0, Maxima 5.50.0, Giac 2.0.0) under the system's own documented default or
assumption-guarded commands (never `force=True`, `radcan`, `logcontract`, `rootscontract`,
`lncollect`, `canonicalize_radical`, or `powexpand`).

All proofs are checked purely in the Lean 4 kernel (`propext`, `Classical.choice`,
`Quot.sound`), enforced at compile time via `#assert_trust kernel`.
-/

namespace CasAudit.Findings

/-- Algebraic square of principal complex square root `(w ^ (1/2)) ^ 2 = w`. -/
private theorem csqrt_sq (w : ℂ) : (w ^ ((1 : ℂ) / 2)) ^ 2 = w := by
  by_cases hw : w = 0
  · subst hw; norm_num
  · rw [sq, ← Complex.cpow_add _ _ hw]
    norm_num

/-! ### F01: SymPy 1.14.0 — `radsimp((x**(-2))**Rational(3, 4))` with `x` real
SymPy rewrites `(x**(-2))**(3/4)` to `|x|**(3/2) / x**3`. For `x = -2`, the base
`x^(-2) = 1/4` is strictly positive, so `((x^(-2))^(3/4)) > 0`, whereas `|x|^(3/2) / x^3 < 0`. -/

theorem f01_sympy_radsimp_even_neg_pow_false :
    ¬ ∀ x : ℝ, x ≠ 0 → (x ^ (-2 : ℤ)) ^ (3 / 4 : ℝ) = |x| ^ (3 / 2 : ℝ) / x ^ 3 := by
  intro h
  have h2 := h (-2) (by norm_num)
  have hbase : (0 : ℝ) < (-2 : ℝ) ^ (-2 : ℤ) := by norm_num
  have hlhs : 0 < ((-2 : ℝ) ^ (-2 : ℤ)) ^ (3 / 4 : ℝ) :=
    Real.rpow_pos_of_pos hbase (3 / 4 : ℝ)
  have hnum : 0 < |(-2 : ℝ)| ^ (3 / 2 : ℝ) := by
    rw [abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg]
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (3 / 2 : ℝ)
  have hrhs : |(-2 : ℝ)| ^ (3 / 2 : ℝ) / (-2 : ℝ) ^ 3 < 0 :=
    div_neg_of_pos_of_neg hnum (by norm_num)
  linarith

#assert_trust kernel f01_sympy_radsimp_even_neg_pow_false

/-! ### F02: SymPy 1.14.0 — `refine(sqrt(z**3), Q.real(z))`
In `sympy/assumptions/refine.py` (`refine_Pow`, lines 149–151), `Q.real(z**3)` triggers
`|z|**(3/2)`, ignoring that an odd real power is negative for `z < 0`. At `z = -1`,
`sqrt((-1)^3) = I` while `|-1|^(3/2) = 1`. -/

theorem f02_sympy_refine_sqrt_cube_false :
    ¬ ∀ x : ℝ, (((x : ℂ) ^ 3) ^ ((1 : ℂ) / 2)) = (((|x| : ℝ) : ℂ) ^ ((3 : ℂ) / 2)) := by
  intro h
  have h1 := h (-1)
  have hneg1 : ((-1 : ℝ) : ℂ) ^ 3 = -1 := by norm_num
  have habs1 : ((|(-1 : ℝ)| : ℝ) : ℂ) = 1 := by
    rw [abs_of_neg (by norm_num : (-1 : ℝ) < 0), neg_neg]
    norm_num
  rw [hneg1, habs1, Complex.one_cpow] at h1
  have hsq := congrArg (fun w : ℂ => w ^ 2) h1
  rw [csqrt_sq] at hsq
  norm_num at hsq

#assert_trust kernel f02_sympy_refine_sqrt_cube_false

/-! ### F03: SageMath 10.10 — `real_nth_root(exp(x), 3) ** (2 * pi * I)` with `x` real
In `sage/functions/other.py` (`Function_real_nth_root._power_`, line 932), Sage rewrites
`real_nth_root(b, n)^c` to `real_nth_root(b^c, n)` even for complex `c`. At `x = 1`,
`exp(1/3)^(2*pi*I) = exp(2*pi*I/3)` has positive imaginary part `sin(2*pi/3) = sqrt(3)/2`,
whereas `(exp(1)^(2*pi*I)) = 1` has real cube root `1`. -/

theorem f03_sage_real_nth_root_cpow_false :
    ¬ ∀ x : ℝ, (Real.exp (x / 3) : ℂ) ^ (2 * (Real.pi : ℂ) * Complex.I) =
      (((Real.exp x : ℂ) ^ (2 * (Real.pi : ℂ) * Complex.I)) ^ ((1 : ℂ) / 3)) := by
  intro h
  have h1 := h 1
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hexp3_pos : (0 : ℝ) < Real.exp (1 / 3) := Real.exp_pos (1 / 3)
  have hlog1 : Complex.log (Real.exp 1 : ℂ) = 1 := by
    rw [← Complex.ofReal_log hexp_pos.le, Real.log_exp]
    norm_num
  have hlog3 : Complex.log (Real.exp (1 / 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
    rw [← Complex.ofReal_log hexp3_pos.le, Real.log_exp]
    push_cast
    ring
  have hrhs : (((Real.exp 1 : ℂ) ^ (2 * (Real.pi : ℂ) * Complex.I)) ^ ((1 : ℂ) / 3)) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'), hlog1, one_mul,
      Complex.exp_two_pi_mul_I, Complex.one_cpow]
  have hlhs : (Real.exp (1 / 3 : ℝ) : ℂ) ^ (2 * (Real.pi : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp3_pos.ne'), hlog3]
    congr 1
    push_cast
    ring
  rw [hlhs, hrhs] at h1
  have him := congrArg Complex.im h1
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  have hsin_pos : 0 < Real.sin (2 * Real.pi / 3) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · linarith [Real.pi_pos]
  linarith

#assert_trust kernel f03_sage_real_nth_root_cpow_false

/-! ### F04: SageMath 10.10 (Pynac `SR`) & Maxima 5.50.0 — `sqrt(1/x) - 1/sqrt(x)` under `x < 0`
Both Sage's Pynac `SR` constructor (with `SR.var('x', domain='real'); assume(x < 0)`) and
Maxima's default simplifier (`domain: real; assume(x < 0)`) rewrite `sqrt(1/x) - 1/sqrt(x)`
to `0`. At `x = -1 < 0`, `sqrt(-1) - 1/sqrt(-1) = I - (-I) = 2*I ≠ 0`. -/

theorem f04_sage_maxima_sqrt_inv_neg_false :
    ¬ ∀ x : ℝ, x < 0 →
      ((1 / (x : ℂ)) ^ ((1 : ℂ) / 2)) - 1 / ((x : ℂ) ^ ((1 : ℂ) / 2)) = 0 := by
  intro h
  have h1 := h (-1) (by norm_num)
  have hinv : (1 : ℂ) / ((-1 : ℝ) : ℂ) = -1 := by norm_num
  have hcast : ((-1 : ℝ) : ℂ) = -1 := by norm_num
  rw [hinv, hcast] at h1
  have hi : (-1 : ℂ) ^ ((1 : ℂ) / 2) = Complex.I := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
    have : (Real.pi : ℂ) * Complex.I * ((1 : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  rw [hi] at h1
  have him := congrArg Complex.im h1
  norm_num [Complex.div_I] at him

#assert_trust kernel f04_sage_maxima_sqrt_inv_neg_false

/-! ### F05: SageMath 10.10 — `(log(x*y) - log(x) - log(y)).simplify_real()` under `x < 0, y < 0`
With `x, y` declared `domain='real'` and `assume(x < 0, y < 0)`, `simplify_real()` rewrites
`log(x*y) - log(x) - log(y)` to `0`. At `x = -2, y = -2`, the imaginary part is `-2*pi ≠ 0`. -/

theorem f05_sage_simplify_real_log_prod_neg_false :
    ¬ ∀ x y : ℝ, x < 0 → y < 0 →
      Complex.log ((x : ℂ) * (y : ℂ)) - Complex.log (x : ℂ) - Complex.log (y : ℂ) = 0 := by
  intro h
  have h2 := h (-2) (-2) (by norm_num) (by norm_num)
  have him := congrArg Complex.im h2
  simp only [Complex.sub_im, Complex.log_im, Complex.zero_im] at him
  have hprod : ((-2 : ℝ) : ℂ) * ((-2 : ℝ) : ℂ) = (4 : ℝ) := by norm_num
  rw [hprod, Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    Complex.arg_ofReal_of_neg (by norm_num : (-2 : ℝ) < 0)] at him
  linarith [Real.pi_pos]

#assert_trust kernel f05_sage_simplify_real_log_prod_neg_false

/-! ### F06: FriCAS 1.4.0 — `normalize(sqrt((1 - z)^2) / (1 - z))` returns `-1`
In `Expression(Complex(Integer))`, `normalize` (and `rootSimp`) expands `(1 - z)^2` as
`(z - 1)^2`, extracts `z - 1`, and cancels `(z - 1) / (1 - z) = -1`. Refuted at interior
`slitPlane` witness `z = 0` (where `(1 - z)^2 = 1 ∈ slitPlane` and value is `+1 ≠ -1`). -/

theorem f06_fricas_normalize_sqrt_sq_false :
    ¬ ∀ z : ℂ, 1 - z ≠ 0 → (1 - z) ^ 2 ∈ Complex.slitPlane →
      (((1 - z) ^ 2) ^ ((1 : ℂ) / 2)) / (1 - z) = -1 := by
  intro h
  have hslit : (1 - (0 : ℂ)) ^ 2 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    norm_num
  have h0 := h 0 (by norm_num) hslit
  norm_num at h0

#assert_trust kernel f06_fricas_normalize_sqrt_sq_false

/-! ### F07: FriCAS 1.4.0 (`normalize`) & Giac 2.0.0 (`simplify`) — `log(z^2) - 2*log(z) → 0`
Both FriCAS 1.4.0 (`normalize` over `Expression(Complex(Integer))`) and Giac 2.0.0
(`simplify` under `complex_mode:=1; assume(z, complex)`) rewrite `log(z^2) - 2*log(z)` to `0`.
Refuted at interior `OffBranchCut` Gaussian integer `z = -2 + I`: both `z` and `z^2 = 3 - 4*I`
lie strictly in `Complex.slitPlane`, with `arg(z^2) < 0` and `arg(z) > 0`. -/

theorem f07_fricas_giac_log_sq_interior_false :
    ¬ ∀ z : ℂ, z ∈ Complex.slitPlane → z ^ 2 ∈ Complex.slitPlane →
      Complex.log (z ^ 2) - 2 * Complex.log z = 0 := by
  intro h
  let z : ℂ := -2 + Complex.I
  have hz_im : z.im = 1 := by simp [z]
  have hz2 : z ^ 2 = 3 - 4 * Complex.I := by
    apply Complex.ext <;> simp [z, sq] <;> norm_num
  have hz_slit : z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [hz_im]; norm_num))
  have hz2_slit : z ^ 2 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [hz2]; norm_num))
  have hval := h z hz_slit hz2_slit
  have him := congrArg Complex.im hval
  simp only [Complex.sub_im, Complex.mul_im, Complex.log_im, Complex.zero_im] at him
  have harg_z_pos : 0 < Complex.arg z := by
    have hnn : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr (by rw [hz_im]; norm_num)
    have hne : Complex.arg z ≠ 0 := by
      intro ha0
      rw [Complex.arg_eq_zero_iff] at ha0
      linarith [ha0.2, hz_im]
    exact lt_of_le_of_ne hnn hne.symm
  have harg_z2_neg : Complex.arg (z ^ 2) < 0 :=
    Complex.arg_neg_iff.mpr (by rw [hz2]; norm_num)
  norm_num at him
  linarith

#assert_trust kernel f07_fricas_giac_log_sq_interior_false

/-! ### F08: FriCAS 1.4.0 — `sinh(acoth(z))` automatic evaluation has inverted sign on `z > 1`
In `elemntry.spad` (`isinh`, line 516), FriCAS evaluates `sinh(acoth(z))` to `-1 / sqrt(z^2 - 1)`.
Even on the positive real domain `x = 2 > 1`, `sinh(acoth(2)) = +1/sqrt(3) > 0` while FriCAS
returns `-1/sqrt(3) < 0`. -/

theorem f08_fricas_sinh_acoth_pos_false :
    ¬ ∀ x : ℝ, 1 < x →
      Real.sinh (Real.log ((x + 1) / (x - 1)) / 2) = -1 / Real.sqrt (x ^ 2 - 1) := by
  intro h
  have h2 := h 2 (by norm_num)
  have hlog : 0 < Real.log (((2 : ℝ) + 1) / (2 - 1)) / 2 := by
    have : ((2 : ℝ) + 1) / (2 - 1) = 3 := by norm_num
    rw [this]
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hlhs : 0 < Real.sinh (Real.log (((2 : ℝ) + 1) / (2 - 1)) / 2) :=
    Real.sinh_pos_iff.mpr hlog
  have hrhs : -1 / Real.sqrt ((2 : ℝ) ^ 2 - 1) < 0 := by
    have hs : 0 < Real.sqrt ((2 : ℝ) ^ 2 - 1) := Real.sqrt_pos.mpr (by norm_num)
    exact div_neg_of_neg_of_pos (by norm_num) hs
  linarith

#assert_trust kernel f08_fricas_sinh_acoth_pos_false

/-! ### F09: FriCAS 1.4.0 — `sin(asec(z))` automatic evaluation drops `|z|` sign on `z < -1`
In `elemntry.spad` (`isin`, line 347), FriCAS evaluates `sin(asec(z))` to `sqrt(z^2 - 1) / z`.
At `z = -2 < -1`, `sin(arccos(-1/2)) = +sqrt(3)/2 > 0` while `sqrt(3)/(-2) < 0`. -/

theorem f09_fricas_sin_asec_neg_false :
    ¬ ∀ x : ℝ, x < -1 → Real.sin (Real.arccos (1 / x)) = Real.sqrt (x ^ 2 - 1) / x := by
  intro h
  have h2 := h (-2) (by norm_num)
  rw [Real.sin_arccos] at h2
  have hlhs : 0 < Real.sqrt (1 - (1 / (-2 : ℝ)) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  have hrhs : Real.sqrt ((-2 : ℝ) ^ 2 - 1) / (-2 : ℝ) < 0 :=
    div_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  linarith

#assert_trust kernel f09_fricas_sin_asec_neg_false

/-! ### F10: FriCAS 1.4.0 — `sinh(acosh(z))` automatic evaluation selects opposite sheet on left half-plane
In `elemntry.spad` (`isinh`, line 514), FriCAS rewrites `sinh(acosh(z))` to `sqrt(z^2 - 1)`
instead of `sqrt(z - 1) * sqrt(z + 1)`. At interior `OffBranchCut` witness `z = -2 + I`,
`sqrt(z - 1) * sqrt(z + 1)` has negative real part while `sqrt(z^2 - 1)` has positive real part. -/

theorem f10_fricas_sinh_acosh_cut_false :
    ¬ ∀ z : ℂ, z - 1 ∈ Complex.slitPlane → z + 1 ∈ Complex.slitPlane →
      z ^ 2 - 1 ∈ Complex.slitPlane →
      Complex.sinh (Complex.log (z + (z + 1) ^ ((1 : ℂ) / 2) * (z - 1) ^ ((1 : ℂ) / 2))) =
        (z ^ 2 - 1) ^ ((1 : ℂ) / 2) := by
  intro h
  let z : ℂ := -2 + Complex.I
  have hm1 : z - 1 = -3 + Complex.I := by apply Complex.ext <;> simp [z]; norm_num
  have hp1 : z + 1 = -1 + Complex.I := by apply Complex.ext <;> simp [z]; norm_num
  have hsq1 : z ^ 2 - 1 = 2 - 4 * Complex.I := by apply Complex.ext <;> simp [z, sq] <;> norm_num
  have hsl1 : z - 1 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [hm1]; norm_num))
  have hsl2 : z + 1 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [hp1]; norm_num))
  have hsl3 : z ^ 2 - 1 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [hsq1]; norm_num))
  have hz := h z hsl1 hsl2 hsl3
  let a : ℂ := (z + 1) ^ ((1 : ℂ) / 2)
  let b : ℂ := (z - 1) ^ ((1 : ℂ) / 2)
  have ha2 : a ^ 2 = z + 1 := csqrt_sq (z + 1)
  have hb2 : b ^ 2 = z - 1 := csqrt_sq (z - 1)
  let w : ℂ := z + a * b
  have hw_inv : w * (z - a * b) = 1 := by
    dsimp [w]
    calc (z + a * b) * (z - a * b) = z ^ 2 - a ^ 2 * b ^ 2 := by ring
      _ = z ^ 2 - (z + 1) * (z - 1) := by rw [ha2, hb2]
      _ = 1 := by ring
  have hw_ne : w ≠ 0 := left_ne_zero_of_mul_eq_one hw_inv
  have hsinh : Complex.sinh (Complex.log w) = a * b := by
    rw [Complex.sinh, Complex.exp_neg, Complex.exp_log hw_ne]
    have hinv_eq : w⁻¹ = z - a * b := (eq_inv_of_mul_eq_one_right hw_inv).symm
    rw [hinv_eq]
    dsimp [w]
    ring
  change Complex.sinh (Complex.log w) = (z ^ 2 - 1) ^ ((1 : ℂ) / 2) at hz
  rw [hsinh] at hz
  have hrhs_re_pos : 0 < ((z ^ 2 - 1) ^ ((1 : ℂ) / 2)).re := by
    have hne : z ^ 2 - 1 ≠ 0 := Complex.slitPlane_ne_zero hsl3
    rw [Complex.cpow_def_of_ne_zero hne]
    have hexp : Complex.log (z ^ 2 - 1) * ((1 : ℂ) / 2) =
        ((Real.log ‖z ^ 2 - 1‖ / 2 : ℝ) : ℂ) + ((Complex.arg (z ^ 2 - 1) / 2 : ℝ) : ℂ) * Complex.I := by
      rw [Complex.log]
      push_cast
      ring
    rw [hexp, Complex.exp_add_mul_I]
    simp only [Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_re, mul_zero, zero_mul, add_zero, sub_zero]
    apply mul_pos (Real.exp_pos _)
    apply Real.cos_pos_of_mem_Ioo
    have hlt : Complex.arg (z ^ 2 - 1) < Real.pi :=
      Complex.arg_lt_pi_iff.mpr (Or.inl (by rw [hsq1]; norm_num))
    have hgt := Complex.neg_pi_lt_arg (z ^ 2 - 1)
    constructor <;> linarith
  have hlhs_re_neg : (a * b).re < 0 := by
    have hp1_ne : z + 1 ≠ 0 := Complex.slitPlane_ne_zero hsl2
    have hm1_ne : z - 1 ≠ 0 := Complex.slitPlane_ne_zero hsl1
    have hab : a * b = Complex.exp (Complex.log (z + 1) * ((1 : ℂ) / 2) + Complex.log (z - 1) * ((1 : ℂ) / 2)) := by
      dsimp [a, b]
      rw [Complex.cpow_def_of_ne_zero hp1_ne, Complex.cpow_def_of_ne_zero hm1_ne, ← Complex.exp_add]
    rw [hab]
    have hsum : Complex.log (z + 1) * ((1 : ℂ) / 2) + Complex.log (z - 1) * ((1 : ℂ) / 2) =
        (((Real.log ‖z + 1‖ + Real.log ‖z - 1‖) / 2 : ℝ) : ℂ) +
        (((Complex.arg (z + 1) + Complex.arg (z - 1)) / 2 : ℝ) : ℂ) * Complex.I := by
      simp only [Complex.log]
      push_cast
      ring
    rw [hsum, Complex.exp_add_mul_I]
    simp only [Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_re, mul_zero, zero_mul, add_zero, sub_zero]
    apply mul_neg_of_pos_of_neg (Real.exp_pos _)
    have ha_gt : Real.pi / 2 < Complex.arg (z + 1) := by
      rw [hp1]
      have hne1 : (-1 + Complex.I : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; norm_num at this
      have hcos_neg : Real.cos (Complex.arg (-1 + Complex.I)) < 0 := by
        rw [Complex.cos_arg hne1]
        exact div_neg_of_neg_of_pos (by norm_num) (norm_pos_iff.mpr hne1)
      have harg_nonneg : 0 ≤ Complex.arg (-1 + Complex.I) :=
        Complex.arg_nonneg_iff.mpr (by norm_num)
      by_contra hle
      rw [not_lt] at hle
      have hcos_nn : 0 ≤ Real.cos (Complex.arg (-1 + Complex.I)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
      linarith
    have hb_gt : Real.pi / 2 < Complex.arg (z - 1) := by
      rw [hm1]
      have hne3 : (-3 + Complex.I : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; norm_num at this
      have hcos_neg : Real.cos (Complex.arg (-3 + Complex.I)) < 0 := by
        rw [Complex.cos_arg hne3]
        exact div_neg_of_neg_of_pos (by norm_num) (norm_pos_iff.mpr hne3)
      have harg_nonneg : 0 ≤ Complex.arg (-3 + Complex.I) :=
        Complex.arg_nonneg_iff.mpr (by norm_num)
      by_contra hle
      rw [not_lt] at hle
      have hcos_nn : 0 ≤ Real.cos (Complex.arg (-3 + Complex.I)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
      linarith
    have ha_lt : Complex.arg (z + 1) < Real.pi :=
      Complex.arg_lt_pi_iff.mpr (Or.inr (by rw [hp1]; norm_num))
    have hb_lt : Complex.arg (z - 1) < Real.pi :=
      Complex.arg_lt_pi_iff.mpr (Or.inr (by rw [hm1]; norm_num))
    have hshift : Real.cos ((Complex.arg (z + 1) + Complex.arg (z - 1)) / 2) =
        -Real.sin ((Complex.arg (z + 1) + Complex.arg (z - 1)) / 2 - Real.pi / 2) := by
      rw [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    rw [hshift, Left.neg_neg_iff]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hre_eq := congrArg Complex.re hz
  linarith

#assert_trust kernel f10_fricas_sinh_acosh_cut_false

/-! ### F11: Maxima 5.50.0 (`carg`) & SageMath 10.10 (`simplify_full`) — `arg(z * w) → arg(z) + arg(w)`
Both Maxima 5.50.0 (`domain: complex; declare([z, w], complex); carg(z*w)`) and SageMath 10.10
(`(arg(z*w) - arg(z) - arg(w)).simplify_full()` on `domain='complex'` variables) expand
`arg(z*w)` to `arg(z) + arg(w)` without modular `2*pi` reduction. Refuted at interior
`OffBranchCut` witness `z = w = -2 + I`. -/

theorem f11_maxima_sage_carg_mul_false :
    ¬ ∀ z w : ℂ, z ∈ Complex.slitPlane → w ∈ Complex.slitPlane →
      z * w ∈ Complex.slitPlane → Complex.arg (z * w) = Complex.arg z + Complex.arg w := by
  intro h
  let z : ℂ := -2 + Complex.I
  have hz_im : z.im = 1 := by simp [z]
  have hzz : z * z = 3 - 4 * Complex.I := by apply Complex.ext <;> simp [z] <;> norm_num
  have hz_slit : z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [hz_im]; norm_num))
  have hzz_slit : z * z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [hzz]; norm_num))
  have heq := h z z hz_slit hz_slit hzz_slit
  have harg_pos : 0 < Complex.arg z := by
    have hnn : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr (by rw [hz_im]; norm_num)
    have hne : Complex.arg z ≠ 0 := by
      intro ha0
      rw [Complex.arg_eq_zero_iff] at ha0
      linarith [ha0.2, hz_im]
    exact lt_of_le_of_ne hnn hne.symm
  have harg_zz_neg : Complex.arg (z * z) < 0 :=
    Complex.arg_neg_iff.mpr (by rw [hzz]; norm_num)
  linarith

#assert_trust kernel f11_maxima_sage_carg_mul_false

/-! ### F12: Maxima 5.50.0 & Giac 2.0.0 — `log(1/x) → -log(x)` under `x < 0`
Maxima 5.50.0 (`domain: real; assume(x < 0); log(1/x) + log(x) -> 0`) and Giac 2.0.0
(`complex_mode:=1; ln(1/x) -> -ln(x)`, `src/usual.cc:473`) negate `log(x)` on negative reals,
losing `2*pi*I`. At `x = -2`, `Im(log(-1/2) + log(-2)) = 2*pi ≠ 0`. -/

theorem f12_maxima_giac_log_inv_neg_false :
    ¬ ∀ x : ℝ, x < 0 → Complex.log (1 / (x : ℂ)) = -Complex.log (x : ℂ) := by
  intro h
  have h2 := h (-2) (by norm_num)
  have him := congrArg Complex.im h2
  have hdiv : (1 : ℂ) / ((-2 : ℝ) : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
  rw [hdiv, Complex.log_im, Complex.neg_im, Complex.log_im,
    Complex.arg_ofReal_of_neg (by norm_num : (-1 / 2 : ℝ) < 0),
    Complex.arg_ofReal_of_neg (by norm_num : (-2 : ℝ) < 0)] at him
  linarith [Real.pi_pos]

#assert_trust kernel f12_maxima_giac_log_inv_neg_false

/-! ### F13: Giac 2.0.0 — `trigsimplify(2*cos(x) + i*sin(x))` returns `sqrt(3)*cos(x)`
In `src/subst.cc` (`tcollect`, lines 2985–3003), Giac applies the real-amplitude R-formula
`sqrt(A^2 + B^2)` to complex coefficients `A = 2, B = i`, yielding `sqrt(4 - 1) = sqrt(3)`.
Even at `x = 0`, `2 != sqrt(3)`. -/

theorem f13_giac_trigsimplify_complex_coeff_false :
    ¬ ∀ x : ℝ, 2 * Complex.cos (x : ℂ) + Complex.I * Complex.sin (x : ℂ) =
      ((Real.sqrt 3 : ℝ) : ℂ) * Complex.cos (x : ℂ) := by
  intro h
  have h0 := congrArg Complex.re (h 0)
  simp at h0
  have hsq : (2 : ℝ) ^ 2 = (Real.sqrt 3) ^ 2 := congrArg (fun t : ℝ => t ^ 2) h0
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq
  norm_num at hsq

#assert_trust kernel f13_giac_trigsimplify_complex_coeff_false

/-! ### F14: Giac 2.0.0 — `sqrt(1 + cos(z))` returns `sqrt(2) * abs(cos(z/2))` for complex `z`
In `src/usual.cc` (`sqrt`, lines 1369–1373), Giac rewrites `sqrt(1 + cos(z))` using a real
modulus `sqrt(2) * |cos(z/2)|` even under `complex_mode:=1; assume(z, complex)`. At interior
`OffBranchCut` witness `z = 1 + I`, `1 + cos(1 + I)` has strictly negative imaginary part
`-sin(1)*sinh(1) < 0`, whereas `(sqrt(2) * |cos(z/2)|)^2` is purely real (`im = 0`).
Also exercises `LeanCert` `interval_decide` (`leancert.trust = "kernel"`) for transcendental positivity! -/

theorem f14_giac_sqrt_one_add_cos_false :
    ¬ ∀ z : ℂ, 1 + Complex.cos z ∈ Complex.slitPlane →
      (1 + Complex.cos z) ^ ((1 : ℂ) / 2) =
        ((Real.sqrt 2 : ℝ) : ℂ) * (‖Complex.cos (z / 2)‖ : ℂ) := by
  intro h
  let z : ℂ := 1 + Complex.I
  have hsin1 : (0 : ℝ) < Real.sin 1 := by interval_decide
  have hsinh1 : (0 : ℝ) < Real.sinh 1 := Real.sinh_pos_iff.mpr (by norm_num)
  have hcos_im : (1 + Complex.cos z).im = -Real.sin 1 * Real.sinh 1 := by
    have hz : z = ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I := by simp [z]
    rw [Complex.add_im, Complex.one_im, zero_add, hz, Complex.cos_add,
      Complex.cos_mul_I, Complex.sin_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him_neg : (1 + Complex.cos z).im < 0 := by
    rw [hcos_im]
    nlinarith
  have hslit : 1 + Complex.cos z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr him_neg.ne)
  have heq := h z hslit
  have hsq := congrArg (fun w : ℂ => (w ^ 2).im) heq
  have hrhs_real : (((Real.sqrt 2 : ℝ) : ℂ) * (‖Complex.cos (z / 2)‖ : ℂ)) ^ 2 =
      (((Real.sqrt 2 * ‖Complex.cos (z / 2)‖) ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [csqrt_sq, hrhs_real, Complex.ofReal_im] at hsq
  linarith

#assert_trust kernel f14_giac_sqrt_one_add_cos_false

/-! ### F15: Giac 2.0.0 — `ln(2^(i*x))` expands to `i*x*ln(2)` under `complex_mode:=1`
In `src/usual.cc` (`ln`, lines 485–490), Giac checks positivity of the base `2 > 0` and rewrites
`ln(2^(i*x))` to `i*x*ln(2)` without checking `x*ln(2) ∈ (-pi, pi]`. At `x = 6`, `6*ln(2) > pi`
(certified in-kernel via `LeanCert` `interval_decide`), whereas `Im(log(z)) <= pi` for all `z`. -/

theorem f15_giac_ln_pos_base_imag_exp_false :
    ¬ ∀ x : ℝ, Complex.log ((2 : ℂ) ^ (Complex.I * (x : ℂ))) =
      Complex.I * (x : ℂ) * Complex.log 2 := by
  intro h
  have h6 := h 6
  have hlog2_real : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) :=
    (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
  rw [hlog2_real] at h6
  have him := congrArg Complex.im h6
  rw [Complex.log_im] at him
  have hrhs_im : (Complex.I * ((6 : ℝ) : ℂ) * (Real.log 2 : ℂ)).im = 6 * Real.log 2 := by
    have : Complex.I * ((6 : ℝ) : ℂ) * (Real.log 2 : ℂ) = ((6 * Real.log 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.mul_I_im, Complex.ofReal_re]
  rw [hrhs_im] at him
  have hle_pi : Complex.arg ((2 : ℂ) ^ (Complex.I * ((6 : ℝ) : ℂ))) ≤ Real.pi :=
    Complex.arg_le_pi _
  have hgt_pi : (415 / 100 : ℝ) < 6 * Real.log 2 := by
    have hln2 : (693 / 1000 : ℝ) < Real.log 2 := by interval_decide
    linarith
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have h315 : (3.15 : ℝ) < 415 / 100 := by norm_num
  linarith

#assert_trust kernel f15_giac_ln_pos_base_imag_exp_false

/-! ### F24: FriCAS 1.4.0 — `normalize(asin(sin(z)))` returns `-z`
In both `Expression(Integer)` and `Expression(Complex(Integer))`, FriCAS 1.4.0 `normalize`
rewrites `asin(sin(z))` to `-z` with inverted sign. We prove both principal-branch failure
(at `z = 1/2` over `ℂ` and `ℝ`) and branch-independent forward-composition failure
(`sin(-z) ≠ sin(z)` at `z = 1`, certified via `interval_decide`), establishing that `-z` is
not any branch of `arcsin(sin(z))`. -/

theorem principalArcsin_sin_half :
    principalArcsin (Complex.sin (1 / 2 : ℂ)) = (1 / 2 : ℂ) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hc_pos : 0 < Real.cos (1 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hsin : Complex.sin (1 / 2 : ℂ) = (Real.sin (1 / 2) : ℂ) := by
    rw [hhalf, ← Complex.ofReal_sin]
  have h1msq : 1 - (Real.sin (1 / 2) : ℂ) ^ 2 = ((Real.cos (1 / 2) ^ 2 : ℝ) : ℂ) := by
    have hre : 1 - Real.sin (1 / 2) ^ 2 = Real.cos (1 / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (1 / 2)]
    exact_mod_cast hre
  have hsqrt : (((Real.cos (1 / 2) ^ 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) = (Real.cos (1 / 2) : ℂ) := by
    have hexp : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hexp, ← Complex.ofReal_cpow (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq hc_pos.le]
  have harg_exp : Complex.I * (Real.sin (1 / 2) : ℂ) + (Real.cos (1 / 2) : ℂ) =
      Complex.exp (((1 / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hlog : Complex.log (Complex.exp (((1 / 2 : ℝ) : ℂ) * Complex.I)) =
      ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.log_exp
    · simp only [Complex.mul_I_im, Complex.ofReal_re]; linarith
    · simp only [Complex.mul_I_im, Complex.ofReal_re]; linarith
  unfold principalArcsin
  rw [hsin, h1msq, hsqrt, harg_exp, hlog]
  calc -Complex.I * (((1 / 2 : ℝ) : ℂ) * Complex.I)
      = -(Complex.I * Complex.I) * (1 / 2 : ℂ) := by push_cast; ring
    _ = (1 / 2 : ℂ) := by rw [Complex.I_mul_I]; norm_num

#assert_trust kernel principalArcsin_sin_half

theorem f24_fricas_normalize_asin_sin_false :
    principalArcsin (Complex.sin (1 / 2 : ℂ)) ≠ -(1 / 2 : ℂ) ∧
    (¬ ∀ x : ℝ, Real.arcsin (Real.sin x) = -x) ∧
    (¬ ∀ z : ℂ, Complex.sin (-z) = Complex.sin z) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [principalArcsin_sin_half]
    norm_num
  · intro h
    have hhalf := h (1 / 2)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [Real.arcsin_sin (by linarith) (by linarith)] at hhalf
    norm_num at hhalf
  · intro h
    have h1 := congrArg Complex.re (h 1)
    have hsin1 : (0 : ℝ) < Real.sin 1 := by interval_decide
    have hc1 : (1 : ℂ) = ((1 : ℝ) : ℂ) := by norm_num
    rw [Complex.sin_neg, Complex.neg_re, hc1, ← Complex.ofReal_sin, Complex.ofReal_re] at h1
    linarith

#assert_trust kernel f24_fricas_normalize_asin_sin_false

/-! ### F25: Maxima 5.50.0 — `rectform((1/x)^(2/3))` under `domain: complex; m1pbranch: true`
In `src/rpart.lisp` (`risplit`, line 382; `risplit-expt` / `risplit-expt-real^rat` /
`risplit-expt-general-form`, lines 236, 290–309), Maxima splits `(1/x)^(2/3)` for real `x`
using polar modulus `(1/|x|)^(2/3) = |x|^(-2/3)`, which `simpexpt` (`src/simp.lisp:2117–2122`)
rewrites to `x^(-2/3) = 1/x^(2/3)` even under `$domain = '$complex` because the numerator `2`
is even (`evnump`). Specializing `rectform((1/x)^(2/3))` at `x = -2` cancels the polar phase
`exp(2*pi*i/3)` against the denominator `(-2)^(2/3) = 2^(2/3) * exp(2*pi*i/3)` and yields purely
real `1/2^(2/3)`, whereas ground `rectform((1/(-2))^(2/3))` in the same session returns
`-1/2^(5/3) + i*sqrt(3)/2^(5/3)` with strictly positive imaginary part. -/

theorem f25_maxima_rectform_m1pbranch_neg_pow_false :
    (¬ ∀ x : ℝ, x ≠ 0 →
      (1 / (x : ℂ)) ^ ((2 : ℂ) / 3) =
        (Complex.cos (2 * (Complex.arg (1 / (x : ℂ)) : ℂ) / 3) +
          Complex.I * Complex.sin (2 * (Complex.arg (1 / (x : ℂ)) : ℂ) / 3)) /
          ((x : ℂ) ^ ((2 : ℂ) / 3))) ∧
    (¬ ∀ x : ℝ, x < 0 →
      (1 / (x : ℂ)) ^ ((2 : ℂ) / 3) = 1 / (((-x : ℝ) : ℂ) ^ ((2 : ℂ) / 3))) := by
  have hlhs_im_pos : 0 < ((1 / ((-2 : ℝ) : ℂ)) ^ ((2 : ℂ) / 3)).im := by
    have hbase : (1 : ℂ) / ((-2 : ℝ) : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
    have hexp : ((2 : ℂ) / 3) = ((2 / 3 : ℝ) : ℂ) := by push_cast; rfl
    rw [hbase, hexp, Complex.cpow_ofReal_im,
      Complex.arg_ofReal_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]
    have hs : 0 < Real.sin (Real.pi * (2 / 3)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hn : 0 < ‖((-1 / 2 : ℝ) : ℂ)‖ ^ (2 / 3 : ℝ) :=
      Real.rpow_pos_of_pos (by norm_num) _
    exact mul_pos hn hs
  refine ⟨?_, ?_⟩
  · intro h
    have h2 := h (-2) (by norm_num)
    have harg : Complex.arg (1 / ((-2 : ℝ) : ℂ)) = Real.pi := by
      have hbase : (1 : ℂ) / ((-2 : ℝ) : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
      rw [hbase]
      exact Complex.arg_ofReal_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)
    let w : ℂ := Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hnum : Complex.cos (2 * (Complex.arg (1 / ((-2 : ℝ) : ℂ)) : ℂ) / 3) +
        Complex.I * Complex.sin (2 * (Complex.arg (1 / ((-2 : ℝ) : ℂ)) : ℂ) / 3) = w := by
      rw [harg]
      have hangle : 2 * (Real.pi : ℂ) / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) := by push_cast; ring
      rw [hangle]
      dsimp [w]
      rw [Complex.exp_mul_I]
      ring
    have hden : ((-2 : ℝ) : ℂ) ^ ((2 : ℂ) / 3) =
        (Real.exp (Real.log 2 * (2 / 3)) : ℂ) * w := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num : ((-2 : ℝ) : ℂ) ≠ 0)]
      have hlog : Complex.log ((-2 : ℝ) : ℂ) = (Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I := by
        rw [Complex.log, Complex.arg_ofReal_of_neg (by norm_num : (-2 : ℝ) < 0)]
        have hnorm : ‖((-2 : ℝ) : ℂ)‖ = 2 := by norm_num
        rw [hnorm]
      have hprod : Complex.log ((-2 : ℝ) : ℂ) * ((2 : ℂ) / 3) =
          ((Real.log 2 * (2 / 3) : ℝ) : ℂ) + ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
        rw [hlog]; push_cast; ring
      rw [hprod, Complex.exp_add, Complex.ofReal_exp]
    rw [hnum, hden] at h2
    have hcancel : w / ((Real.exp (Real.log 2 * (2 / 3)) : ℂ) * w) =
        (((Real.exp (Real.log 2 * (2 / 3)))⁻¹ : ℝ) : ℂ) := by
      rw [mul_comm, div_mul_eq_div_div, div_self hw_ne, one_div, Complex.ofReal_inv]
    rw [hcancel] at h2
    have him := congrArg Complex.im h2
    rw [Complex.ofReal_im] at him
    linarith
  · intro h
    have h2 := h (-2) (by norm_num)
    have hrhs : (1 : ℂ) / (((-(-2 : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) / 3)) =
        (((2 ^ (2 / 3 : ℝ))⁻¹ : ℝ) : ℂ) := by
      have hneg : (-(-2 : ℝ) : ℝ) = 2 := by norm_num
      have hexp : ((2 : ℂ) / 3) = ((2 / 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [hneg, hexp, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), one_div, Complex.ofReal_inv]
    rw [hrhs] at h2
    have him := congrArg Complex.im h2
    rw [Complex.ofReal_im] at him
    linarith

#assert_trust kernel f25_maxima_rectform_m1pbranch_neg_pow_false

end CasAudit.Findings
