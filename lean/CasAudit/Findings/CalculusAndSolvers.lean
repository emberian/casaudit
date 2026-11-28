import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic
import LeanCert.Tactic

set_option leancert.trust "kernel"

/-!
# Kernel-Checked Refutations: Limits, Definite Integrals, Solvers, and ODEs (`F16`–`F23`)

Covers one-sided limits approaching branch cuts (`F16`), parametric definite integrals
crossing principal logarithm and square-root branch cuts (`F17`, `F18`) or interior
non-integrable poles (`F23`), complex/real algebraic root-set errors in `solveset`
(`F19`, `F20`, `F21`), and the parasitic Bernoulli solution emitted by Maxima 5.50.0
(`ode2` + `ic1`) and SageMath 10.10 (`desolve`) on Venselaar's initial-value problem (`F22`;
SymPy 1.14.0 `dsolve(..., ics={y(0): 1})` raises `NotImplementedError`, though its unrestricted
`dsolve` family contains the same parasitic branch at `C1 = -2`, rejected by `checkodesol`).
-/

namespace CasAudit.Findings

open Filter MeasureTheory Set
open scoped Topology

/-! ### F16: SymPy 1.14.0 — `limit(arg(-1 - I*x) - atan(x), x, 0, dir='+')` returns `+pi`
In `sympy/series/limits.py` (`set_signs`, lines 285–288), SymPy replaces `arg(-1 - I*x)`
with `+pi` based solely on the limit point `-1 < 0`, ignoring that for every `x > 0` the
argument `-1 - I*x` lies in the open lower half-plane (`Im < 0`), where
`arg(-1 - I*x) - atan(x) = -pi` identically. -/

theorem f16_sympy_limit_arg_below_cut_false :
    ¬ Filter.Tendsto (fun x : ℝ => Complex.arg (-1 - Complex.I * (x : ℂ)) - Real.arctan x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi) := by
  intro h
  have hright : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), 0 < x := self_mem_nhdsWithin
  obtain ⟨x, hx', hpos⟩ := (hright.and (h.eventually (lt_mem_nhds Real.pi_pos))).exists
  change 0 < Complex.arg (-1 - Complex.I * (x : ℂ)) - Real.arctan x at hpos
  have harg : Complex.arg (-1 - Complex.I * (x : ℂ)) < 0 := by
    apply Complex.arg_neg_iff.mpr
    simpa [Complex.sub_im, Complex.mul_im] using neg_lt_zero.mpr hx'
  linarith [Real.arctan_pos.mpr hx']

#assert_trust kernel f16_sympy_limit_arg_below_cut_false

/-- Vertical segment `-1 + i x` (`x ∈ [-1, 1]`) for parameter witness `a = 1 > 0`. -/
private noncomputable def cutPath (x : ℝ) : ℂ := -1 + Complex.I * (x : ℂ)

private theorem cutPath_norm_ge (x : ℝ) : 1 ≤ ‖cutPath x‖ := by
  simpa [cutPath, Complex.add_re, Complex.mul_re] using Complex.abs_re_le_norm (cutPath x)

private theorem cutPath_norm_le {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : ‖cutPath x‖ ≤ 2 := by
  calc
    ‖cutPath x‖ ≤ |(cutPath x).re| + |(cutPath x).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 := by
      simpa [cutPath, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]
        using (show 1 + |x| ≤ 2 by linarith [abs_le.mpr hx])

private theorem re_integral_nonneg {f : ℝ → ℂ} (hi : IntervalIntegrable f volume (-1) 1)
    (h : ∀ x, 0 ≤ (f x).re) : 0 ≤ (∫ x in (-1 : ℝ)..1, f x).re := by
  change 0 ≤ Complex.reCLM (∫ x in (-1 : ℝ)..1, f x)
  rw [← Complex.reCLM.intervalIntegral_comp_comm hi]
  exact intervalIntegral.integral_nonneg_of_forall (by norm_num) h

private theorem cutPath_log_integrable :
    IntervalIntegrable (fun x => Complex.log (cutPath x)) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hm : Measurable cutPath := by unfold cutPath; fun_prop
  apply Measure.integrableOn_of_bounded (M := 1 + Real.pi) isCompact_Icc.measure_lt_top.ne
    (Complex.measurable_log.comp hm).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))]
    with x hx
  have hnorm := cutPath_norm_ge x
  have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < ‖cutPath x‖)
  calc
    ‖Complex.log (cutPath x)‖ ≤ |(Complex.log (cutPath x)).re| + |(Complex.log (cutPath x)).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 + Real.pi := by
      rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg hnorm)]
      linarith [cutPath_norm_le hx, Complex.abs_arg_le_pi (cutPath x)]

/-! ### F17: Maxima 5.50.0 — `integrate(log(-a + %i*x), x, -1, 1)` under `assume(a > 0)`
In `src/defint.lisp` (`discontinuities`, lines 1005–1007; `intsubs`, lines 964–971), Maxima
checks only for zeros of `-a + i*x` and takes the unsplit antiderivative difference across
the branch cut at `x = 0`, losing `2*pi` (`-6.0192...` vs `+0.2639...` at `a = 1`). -/

theorem f17_maxima_defint_log_cut_false :
    ∃ a : ℝ, 0 < a ∧
      (∫ x : ℝ in (-1 : ℝ)..1, Complex.log (-(a : ℂ) + Complex.I * (x : ℂ))) ≠
        ((Complex.I * Complex.log (Complex.I - (a : ℂ)) - Complex.I) * (a : ℂ) -
         (Complex.I * Complex.log (-(a : ℂ) - Complex.I) - Complex.I) * (a : ℂ) +
         Complex.log (Complex.I - (a : ℂ)) + Complex.log (-(a : ℂ) - Complex.I) - 2) := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Complex.ofReal_one, mul_one]
  intro heq
  have hleft := re_integral_nonneg cutPath_log_integrable
    (fun x => (Complex.log_re _).symm ▸ Real.log_nonneg (cutPath_norm_ge x))
  change 0 ≤ (∫ x : ℝ in (-1 : ℝ)..1, Complex.log (-1 + Complex.I * (x : ℂ))).re at hleft
  rw [heq] at hleft
  have hlog {z : ℂ} (hre : z.re = -1) (him : |z.im| = 1) : (Complex.log z).re ≤ 1 := by
    have hlo := Complex.abs_re_le_norm z
    have hhi := Complex.norm_le_abs_re_add_abs_im z
    rw [hre, abs_neg, abs_one] at hlo hhi
    rw [him] at hhi
    rw [Complex.log_re]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < ‖z‖)]
  have htop := hlog (z := Complex.I - 1) (by norm_num) (by norm_num)
  have hbot := hlog (z := -1 - Complex.I) (by norm_num) (by norm_num)
  have hatop : 0 ≤ (Complex.log (Complex.I - 1)).im := by
    rw [Complex.log_im, Complex.arg_nonneg_iff]
    norm_num
  have habot : (Complex.log (-1 - Complex.I)).im < 0 := by
    rw [Complex.log_im, Complex.arg_neg_iff]
    norm_num
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, sub_zero, Complex.re_ofNat] at hleft
  linarith

#assert_trust kernel f17_maxima_defint_log_cut_false

private theorem cutPath_half_integrable :
    IntervalIntegrable (fun x => cutPath x ^ ((1 : ℂ) / 2)) volume (-1) 1 := by
  have hm : Measurable cutPath := by unfold cutPath; fun_prop
  apply (IntervalIntegrable.intervalIntegrable_norm_iff (hm.pow_const _).aestronglyMeasurable).mp
  have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  simp_rw [hcast, Complex.norm_cpow_real, ← Real.sqrt_eq_rpow]
  apply Continuous.intervalIntegrable
  unfold cutPath
  fun_prop

private theorem three_halves_im {z : ℂ} (hz : z ≠ 0) :
    (z ^ (3 / 2 : ℂ)).im =
      z.re * (z ^ (2⁻¹ : ℂ)).im + z.im * (z ^ (2⁻¹ : ℂ)).re := by
  rw [show (3 / 2 : ℂ) = 1 + 2⁻¹ by norm_num, Complex.cpow_add _ _ hz, Complex.cpow_one,
    Complex.mul_im]

private theorem sqrt_gap (z : ℂ) :
    Real.sqrt ((‖z‖ - 1) / 2) < Real.sqrt ((‖z‖ + 1) / 2) :=
  (Real.sqrt_lt_sqrt_iff_of_pos (by positivity)).mpr (by linarith)

/-! ### F18: SymPy 1.14.0 — `integrate(sqrt(-a + I*x), (x, -1, 1))` with `a > 0`
In `sympy/core/expr.py` (`Expr._eval_interval`, lines 998–1014), SymPy subtracts endpoint
values of `2*(-a + I*x)**(3/2)/(3*I)` without detecting the `4*a**(3/2)/3` jump across the
negative real axis at `x = 0`, returning `-0.8581... < 0` at `a = 1` for an integrand whose
real part is everywhere non-negative. -/

theorem f18_sympy_defint_sqrt_cut_false :
    ∃ a : ℝ, 0 < a ∧
      (∫ x : ℝ in (-1 : ℝ)..1, (-(a : ℂ) + Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2)) ≠
        (2 * Complex.I * (-(a : ℂ) - Complex.I) ^ ((3 : ℂ) / 2) / 3 -
         2 * Complex.I * (-(a : ℂ) + Complex.I) ^ ((3 : ℂ) / 2) / 3) := by
  refine ⟨1, by norm_num, ?_⟩
  simp only [Complex.ofReal_one]
  intro heq
  have hleft := re_integral_nonneg cutPath_half_integrable fun x => by
    rw [one_div, Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  change 0 ≤ (∫ x : ℝ in (-1 : ℝ)..1, (-1 + Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2)).re at hleft
  rw [heq] at hleft
  have hup : ((-1 + Complex.I) ^ (3 / 2 : ℂ)).im < 0 := by
    rw [three_halves_im (by intro h; have := congrArg Complex.im h; norm_num at this),
      Complex.cpow_inv_two_im_eq_sqrt (by norm_num), Complex.cpow_inv_two_re]
    rw [show (-1 + Complex.I).re = -1 by norm_num, show (-1 + Complex.I).im = 1 by norm_num,
      sub_neg_eq_add, ← sub_eq_add_neg, neg_one_mul, one_mul]
    linarith [sqrt_gap (-1 + Complex.I)]
  have hdown : 0 < ((-1 - Complex.I) ^ (3 / 2 : ℂ)).im := by
    rw [three_halves_im (by intro h; have := congrArg Complex.im h; norm_num at this),
      Complex.cpow_inv_two_im_eq_neg_sqrt (by norm_num), Complex.cpow_inv_two_re]
    rw [show (-1 - Complex.I).re = -1 by norm_num, show (-1 - Complex.I).im = -1 by norm_num,
      sub_neg_eq_add, ← sub_eq_add_neg, neg_one_mul, neg_one_mul, neg_neg]
    linarith [sqrt_gap (-1 - Complex.I)]
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero,
    mul_one, zero_mul, zero_sub] at hleft
  linarith

#assert_trust kernel f18_sympy_defint_sqrt_cut_false

/-! ### F19: SymPy 1.14.0 (`solveset`) & Maxima 5.50.0 (`solve`) — `log(z) - 2*pi*I = 0` returns `{1}`
Both SymPy (`sympy/solvers/solveset.py`, `_invert_complex`, lines 550–557) and Maxima
(`src/solve.lisp`, `usolve`, lines 857–859) exponentiate `2*pi*I` without checking that
`Im(log(z)) ∈ (-pi, pi]`, returning the spurious root `z = 1` where `log(1) = 0 ≠ 2*pi*I`. -/

theorem f19_sympy_solveset_log_range_false :
    {z : ℂ | z ≠ 0 ∧ Complex.log z - 2 * (Real.pi : ℂ) * Complex.I = 0} ≠
      ({1} : Set ℂ) := by
  intro h
  have hmem := h.symm ▸ (Set.mem_singleton (1 : ℂ))
  have heq := congrArg Complex.im hmem.2
  simp [Complex.mul_im, Complex.mul_re] at heq

#assert_trust kernel f19_sympy_solveset_log_range_false

/-! ### F20: SymPy 1.14.0 — `solveset(x**Rational(1, 3) + 2, x, domain=S.Reals)` returns `{-8}`
In `sympy/solvers/solveset.py` (`_invert_real`, lines 284–291), SymPy inverts `Pow(x, 1/3)`
as if it were `real_root(x, 3)`, returning `x = -8`, where SymPy's own principal power
`(-8)**(1/3) + 2 = 3 + sqrt(3)*I ≠ 0`. -/

theorem f20_sympy_solveset_real_cube_root_false :
    {x : ℝ | (x : ℂ) ^ ((1 : ℂ) / 3) + 2 = 0} ≠ ({-8} : Set ℝ) := by
  intro h
  have hmem := h.symm ▸ (Set.mem_singleton (-8 : ℝ))
  change (((-8 : ℝ) : ℂ) ^ ((1 : ℂ) / 3)) + 2 = 0 at hmem
  have him := congrArg Complex.im hmem
  have hcast : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; rfl
  rw [Complex.add_im, Complex.zero_im, hcast] at him
  rw [Complex.cpow_ofReal_im, Complex.arg_ofReal_of_neg (by norm_num)] at him
  have hs : 0 < Real.sin (Real.pi * (1 / 3)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hn : 0 < ‖((-8 : ℝ) : ℂ)‖ ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  exact (mul_pos hn hs).ne' (by simpa only [Complex.im_ofNat, add_zero] using him)

#assert_trust kernel f20_sympy_solveset_real_cube_root_false

/-! ### F21: SymPy 1.14.0 — `solveset((x - 2)*(sqrt(3 + 4*I*x) - (2 + I)), x, S.Reals)` drops `x = 1`
In `sympy/solvers/solveset.py` (`_invert_real`, lines 266–281), SymPy intersects the target of
`sqrt(...)` with `[0, ∞)` merely because the unknown `x` is real, dropping the genuine real
solution `x = 1` where `sqrt(3 + 4*I) = 2 + I` strictly off the branch cut. -/

theorem f21_sympy_solveset_missed_real_root_false :
    {x : ℝ | ((x : ℂ) - 2) * ((3 + 4 * Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2) -
      (2 + Complex.I)) = 0} ≠ ({2} : Set ℝ) := by
  intro h
  have hsq : (2 + Complex.I) ^ 2 = 3 + 4 * Complex.I := by
    apply Complex.ext <;> norm_num [pow_two, Complex.mul_re, Complex.mul_im]
  have hmem : (1 : ℝ) ∈ {x : ℝ | ((x : ℂ) - 2) * ((3 + 4 * Complex.I * (x : ℂ)) ^
      ((1 : ℂ) / 2) - (2 + Complex.I)) = 0} := by
    simp only [mem_ofPred_eq, Complex.ofReal_one, mul_one, one_div, ← hsq]
    rw [Complex.sq_cpow_two_inv (by norm_num)]
    ring
  rw [h] at hmem
  norm_num at hmem

#assert_trust kernel f21_sympy_solveset_missed_real_root_false

/-! ### F22: Maxima 5.50.0 (`ode2` + `ic1`) & SageMath 10.10 (`desolve`) — Venselaar IVP
For `y'(x) = 2*y(x)*(x*sqrt(y(x)) - 1), y(0) = 1`, Maxima (`share/diffequations/ode2.mac:150,339`)
and Sage (`sage/calculus/desolvers.py:579–613`) omit the unique positive solution `(1 + x)^(-2)` on
`(-1, ∞)` and return ONLY `venselaarCas x = (x + 1 - 2*exp(x))^(-2)`, which fails the ODE at EVERY
`x ≠ 0`! (SymPy 1.14.0 `dsolve(..., ics={y(0): 1})` raises `NotImplementedError` rather than
returning a false IVP solution, while `checkodesol` rejects the `C1 = -2` member of its
unrestricted `dsolve` family.) -/

noncomputable def venselaarTrue (x : ℝ) : ℝ := (1 + x) ^ (-2 : ℤ)

noncomputable def venselaarCas (x : ℝ) : ℝ := (x + 1 - 2 * Real.exp x) ^ (-2 : ℤ)

theorem deriv_inv_sq {g : ℝ → ℝ} {x d : ℝ} (hg : HasDerivAt g d x) (hn : g x ≠ 0) :
    deriv (fun t => g t ^ (-2 : ℤ)) x = -2 * ((g x) ^ 3)⁻¹ * d := by
  simpa [Function.comp_def] using ((hasDerivAt_zpow (-2) (g x) (Or.inl hn)).comp x hg).deriv

theorem sqrt_inv_sq (d : ℝ) : Real.sqrt (d ^ (-2 : ℤ)) = |d|⁻¹ := by
  rw [zpow_neg, zpow_ofNat, Real.sqrt_inv, Real.sqrt_sq_eq_abs]

theorem f22_maxima_sage_venselaar_ivp_false :
    venselaarTrue 0 = 1 ∧
    (∀ x : ℝ, -1 < x → deriv venselaarTrue x =
      2 * venselaarTrue x * (x * Real.sqrt (venselaarTrue x) - 1)) ∧
    venselaarCas 0 = 1 ∧
    (∀ x : ℝ, x ≠ 0 → deriv venselaarCas x ≠
      2 * venselaarCas x * (x * Real.sqrt (venselaarCas x) - 1)) := by
  refine ⟨by norm_num [venselaarTrue], ?_, by norm_num [venselaarCas], ?_⟩
  · intro x hx
    have hp : 0 < 1 + x := by linarith
    have hd : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    unfold venselaarTrue
    rw [deriv_inv_sq hd hp.ne', sqrt_inv_sq, abs_of_pos hp, zpow_neg, zpow_ofNat]
    field_simp
    ring
  · intro x hx
    let g := fun t : ℝ => t + 1 - 2 * Real.exp t
    have hg : g x < 0 := by
      dsimp [g]
      linarith [Real.add_one_le_exp x, Real.exp_pos x]
    have hd : HasDerivAt g (1 - 2 * Real.exp x) x :=
      ((hasDerivAt_id x).add_const 1).sub ((Real.hasDerivAt_exp x).const_mul 2)
    change deriv (fun t => g t ^ (-2 : ℤ)) x ≠
      2 * g x ^ (-2 : ℤ) * (x * Real.sqrt (g x ^ (-2 : ℤ)) - 1)
    rw [deriv_inv_sq hd hg.ne, sqrt_inv_sq, abs_of_neg hg, zpow_neg, zpow_ofNat]
    intro heq
    field_simp [hg.ne] at heq
    dsimp [g] at heq
    apply hx
    linarith

#assert_trust kernel f22_maxima_sage_venselaar_ivp_false

/-! ### F23: SymPy 1.14.0 — `integrate(1/(x - a)**2, (x, 0, 2))` returns `-1/(2 - a) - 1/a`
SymPy evaluates the antiderivative `-1/(x - a)` at `x = 0` and `x = 2` with no condition
excluding interior poles `a ∈ (0, 2)`. At `a = 1`, the integral diverges (`¬ IntervalIntegrable`),
whereas SymPy's formula evaluates to `-2`. -/

theorem f23_sympy_parametric_pole_integral_false :
    ∃ a : ℝ, 0 < a ∧ a < 2 ∧
      ¬ IntervalIntegrable (fun x : ℝ => ((x - a) ^ 2)⁻¹) volume 0 2 ∧
      -1 / (2 - a) - 1 / a = -2 := by
  refine ⟨1, by norm_num, by norm_num, ?_, by norm_num⟩
  intro h
  have hright : IntervalIntegrable (fun x : ℝ => ((x - 1) ^ 2)⁻¹) volume 1 2 := by
    apply h.mono_set
    norm_num [uIcc_of_le, Icc_subset_Icc]
  have hshift : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume 0 1 := by
    convert hright.comp_add_right 1 using 1 <;> norm_num
  have hpow : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioo 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat] using hshift
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hpow
  norm_num at this

#assert_trust kernel f23_sympy_parametric_pole_integral_false

end CasAudit.Findings
