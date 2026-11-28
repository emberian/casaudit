import CasAudit.Expr
import CasAudit.Findings.BranchCuts
import CasAudit.Findings.CalculusAndSolvers
import CasAudit.VenselaarUniqueness
import LeanCert.Tactic

set_option leancert.trust "kernel"

/-!
# AST and Binder Specification Bridge (`SpecBridge`)

Connects the kernel-checked findings to the first-order `CasExpr` AST semantics
(`CasExpr.realNthRoot`, `CasExpr.acoth`, `CasExpr.asec`, `CasExpr.acosh`, `SemProfile`)
and binder problem specifications (`RightLimitRefutation`, `ParamDefIntRefutation`,
`SolveSetComplexRefutation`, `SolveSetRealRefutation`, `FirstOrderRealIvpSpec`) in
`CasAudit.Expr`.
-/

namespace CasAudit.Findings

open MeasureTheory Filter Set
open scoped Topology

private theorem csqrt_sq' (w : ℂ) : (w ^ ((1 : ℂ) / 2)) ^ 2 = w := by
  by_cases hw : w = 0
  · subst hw; norm_num
  · rw [sq, ← Complex.cpow_add _ _ hw]
    norm_num

/-! ### F03 (`CasExpr.realNthRoot`): `real_nth_root(exp(x), 3)^(2*pi*i) -> real_nth_root(exp(x)^(2*pi*i), 3)` -/

theorem spec_f03_real_nth_root :
    RefutesRewrite [(0, .realAny)]
      (.cpow (.realNthRoot (.exp (.var 0)) 3) (.mul (.mul (.intLit 2) .piConst) .iUnit))
      (.realNthRoot (.cpow (.exp (.var 0)) (.mul (.mul (.intLit 2) .piConst) .iUnit)) 3) := by
  let ρ : Nat → ℂ := fun _ => 1
  have hexp1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hexp3_pos : (0 : ℝ) < Real.exp (1 / 3) := Real.exp_pos (1 / 3)
  have hexp1_eq : Complex.exp (1 : ℂ) = (Real.exp 1 : ℂ) := by simp
  have hlog1 : Complex.log (Real.exp 1 : ℂ) = 1 := by
    rw [← Complex.ofReal_log hexp1_pos.le, Real.log_exp]
    norm_num
  have hodd3 : Odd (3 : ℕ) := by decide
  have hroot_lhs : realOddPow (Real.exp 1) 1 3 = Real.exp (1 / 3) := by
    unfold realOddPow
    rw [Real.sign_of_pos hexp1_pos, one_zpow, one_mul, abs_of_pos hexp1_pos]
    simp only [Int.cast_one, Nat.cast_ofNat, ← Real.exp_mul, one_mul]
  have hcpow_one : (Complex.exp (1 : ℂ)) ^ (((2 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I) = 1 := by
    rw [hexp1_eq, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp1_pos.ne'), hlog1]
    have : (1 : ℂ) * (((2 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * Complex.I := by norm_num
    rw [this, Complex.exp_two_pi_mul_I]
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · simp [ρ, EnvSatisfies, VarDom.Satisfied]
  · refine ⟨⟨trivial, by decide, ?_, Or.inl hodd3⟩, ⟨⟨trivial, trivial⟩, trivial⟩, ?_⟩
    · change (Complex.exp (1 : ℂ)).im = 0
      rw [hexp1_eq, Complex.ofReal_im]
    · change (if Odd 3 then (realOddPow (Complex.exp (1 : ℂ)).re 1 3 : ℂ) else _) ≠ 0
      rw [ite_eq_left hodd3, hexp1_eq, Complex.ofReal_re, hroot_lhs]
      exact Complex.ofReal_ne_zero.mpr hexp3_pos.ne'
  · refine ⟨⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩, Complex.exp_ne_zero _⟩, by decide, ?_, Or.inl hodd3⟩
    change ((Complex.exp (1 : ℂ)) ^ (((2 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I)).im = 0
    rw [hcpow_one, Complex.one_im]
  · change (if Odd 3 then (realOddPow (Complex.exp (1 : ℂ)).re 1 3 : ℂ) else _) ^
        (((2 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I) ≠
      (if Odd 3 then
        (realOddPow ((Complex.exp (1 : ℂ) ^ (((2 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I)).re) 1 3 : ℂ)
      else _)
    rw [ite_eq_left hodd3, ite_eq_left hodd3, hexp1_eq, Complex.ofReal_re, hroot_lhs]
    have hcpow_cast : ((Real.exp 1 : ℂ)) ^ (((2 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I) = 1 := by
      rwa [← hexp1_eq]
    rw [hcpow_cast]
    have hroot1 : realOddPow (1 : ℂ).re 1 3 = 1 := by
      unfold realOddPow
      norm_num [Real.sign_of_pos (zero_lt_one' ℝ)]
    rw [hroot1, Complex.ofReal_one]
    have hlog3 : Complex.log (Real.exp (1 / 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
      rw [← Complex.ofReal_log hexp3_pos.le, Real.log_exp]
      push_cast
      ring
    have hlhs : (Real.exp (1 / 3 : ℝ) : ℂ) ^ (((2 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp3_pos.ne'), hlog3]
      congr 1
      push_cast
      ring
    rw [hlhs]
    intro heq
    have him := congrArg Complex.im heq
    rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hsin_pos : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith

#assert_trust kernel spec_f03_real_nth_root

/-! ### F08 (`CasExpr.acoth`): `sinh(acoth(z)) -> -1 / sqrt(z^2 - 1)` -/

theorem spec_f08_sinh_acoth_offcut :
    RefutesRewriteOffCut [(0, .complexAny)]
      (.sinh (.acoth (.var 0)))
      (.neg (.div (.intLit 1) (.sqrt (.sub (.powInt (.var 0) 2) (.intLit 1))))) := by
  let ρ : Nat → ℂ := fun _ => 2
  have hsub3 : (2 : ℂ) ^ (2 : ℤ) - ((1 : ℤ) : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
  have hsqrt3 : (((3 : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) = (((3 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have hexp : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hexp, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]
  have hsqrt3_pos : (0 : ℝ) < (3 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · simp [ρ, EnvSatisfies, VarDom.Satisfied]
  · refine ⟨trivial, Or.inr ?_⟩
    simp [CasExpr.evalWith, ρ]
  · refine ⟨trivial, ⟨⟨⟨trivial, Or.inl (by decide)⟩, trivial⟩, ?_⟩, ?_⟩
    · simp only [CasExpr.evalWith, ρ, hsub3]
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
    · simp only [CasExpr.evalWith, ρ, hsub3, hsqrt3]
      exact Complex.ofReal_ne_zero.mpr hsqrt3_pos.ne'
  · apply (complex_ne_of_re_lt ?_).symm
    have hrhs_neg : ((CasExpr.neg (.div (.intLit 1) (.sqrt (.sub (.powInt (.var 0) 2) (.intLit 1))))).eval ρ).re < 0 := by
      simp only [CasExpr.eval, CasExpr.evalWith, ρ, hsub3, hsqrt3]
      have : -(((1 : ℤ) : ℂ) / (((3 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
          ((-(1 / (3 : ℝ) ^ (1 / 2 : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
      exact neg_lt_zero.mpr (div_pos one_pos hsqrt3_pos)
    have hlhs_pos : 0 < ((CasExpr.sinh (.acoth (.var 0))).eval ρ).re := by
      simp only [CasExpr.eval, CasExpr.evalWith, ρ, principalArcoth, principalArtanh]
      have h1p : (1 : ℂ) + 1 / 2 = ((3 / 2 : ℝ) : ℂ) := by push_cast; norm_num
      have h1m : (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
      rw [h1p, h1m, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 3 / 2),
        ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have harg : ((1 : ℂ) / 2) * ((Real.log (3 / 2) : ℂ) - (Real.log (1 / 2) : ℂ)) =
          (((Real.log (3 / 2) - Real.log (1 / 2)) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [harg, ← Complex.ofReal_sinh, Complex.ofReal_re]
      apply Real.sinh_pos_iff.mpr
      have hl1 : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      have hl2 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
      linarith
    linarith

#assert_trust kernel spec_f08_sinh_acoth_offcut

/-! ### F09 (`CasExpr.asec`): `sin(asec(z)) -> sqrt(z^2 - 1) / z` -/

theorem spec_f09_sin_asec_offcut :
    RefutesRewriteOffCut [(0, .complexAny)]
      (.sin (.asec (.var 0)))
      (.div (.sqrt (.sub (.powInt (.var 0) 2) (.intLit 1))) (.var 0)) := by
  let ρ : Nat → ℂ := fun _ => -2
  have hsub3 : (-2 : ℂ) ^ (2 : ℤ) - ((1 : ℤ) : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
  have hsqrt3 : (((3 : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) = (((3 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have hexp : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hexp, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]
  have hsqrt3_pos : (0 : ℝ) < (3 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · simp [ρ, EnvSatisfies, VarDom.Satisfied]
  · refine ⟨trivial, Or.inr ?_⟩
    simp [CasExpr.evalWith, ρ]
  · refine ⟨⟨⟨⟨trivial, Or.inl (by decide)⟩, trivial⟩, ?_⟩, trivial, by norm_num [CasExpr.evalWith, ρ]⟩
    simp only [CasExpr.evalWith, ρ, hsub3]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  · apply (complex_ne_of_re_lt ?_).symm
    have hrhs_neg : ((CasExpr.div (.sqrt (.sub (.powInt (.var 0) 2) (.intLit 1))) (.var 0)).eval ρ).re < 0 := by
      simp only [CasExpr.eval, CasExpr.evalWith, ρ, hsub3, hsqrt3]
      have : (((3 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (-2 : ℂ) =
          ((((3 : ℝ) ^ (1 / 2 : ℝ)) / (-2) : ℝ) : ℂ) := by push_cast; norm_num
      rw [this, Complex.ofReal_re]
      exact div_neg_of_pos_of_neg hsqrt3_pos (by norm_num)
    have hlhs_pos : 0 < ((CasExpr.sin (.asec (.var 0))).eval ρ).re := by
      simp only [CasExpr.eval, CasExpr.evalWith, ρ, principalArcsec, principalArccos]
      let z : ℂ := 1 / (-2 : ℂ)
      let c : ℂ := (1 - z ^ 2) ^ ((1 : ℂ) / 2)
      let u : ℂ := Complex.I * z + c
      have hc2 : c ^ 2 = 1 - z ^ 2 := csqrt_sq' (1 - z ^ 2)
      have hu_inv : u * (-Complex.I * z + c) = 1 := by
        dsimp [u]
        calc (Complex.I * z + c) * (-Complex.I * z + c)
            = c ^ 2 - Complex.I ^ 2 * z ^ 2 := by ring
          _ = (1 - z ^ 2) - (-1) * z ^ 2 := by rw [hc2, Complex.I_sq]
          _ = 1 := by ring
      have hu_ne : u ≠ 0 := left_ne_zero_of_mul_eq_one hu_inv
      have hu_eq : u⁻¹ = -Complex.I * z + c := (eq_inv_of_mul_eq_one_right hu_inv).symm
      have hsin_arccos : Complex.sin ((Real.pi : ℂ) / 2 - principalArcsin z) = c := by
        have hpi2 : (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hpi2, Complex.sin_sub, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
          Real.sin_pi_div_two, Real.cos_pi_div_two]
        simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, sub_zero]
        change Complex.cos (-Complex.I * Complex.log u) = c
        rw [Complex.cos]
        have hi1 : -(-Complex.I * Complex.log u) * Complex.I = -Complex.log u := by
          calc -(-Complex.I * Complex.log u) * Complex.I
              = (Complex.I * Complex.I) * Complex.log u := by ring
            _ = -Complex.log u := by rw [Complex.I_mul_I]; ring
        have hi2 : -Complex.I * Complex.log u * Complex.I = Complex.log u := by
          calc -Complex.I * Complex.log u * Complex.I
              = -(Complex.I * Complex.I) * Complex.log u := by ring
            _ = Complex.log u := by rw [Complex.I_mul_I]; ring
        rw [hi1, hi2, Complex.exp_neg, Complex.exp_log hu_ne, hu_eq]
        dsimp [u]
        ring
      change 0 < (Complex.sin ((Real.pi : ℂ) / 2 - principalArcsin z)).re
      rw [hsin_arccos]
      have hc_real : c = (((3 / 4 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
        dsimp [c, z]
        have h34 : (1 : ℂ) - (1 / (-2 : ℂ)) ^ 2 = ((3 / 4 : ℝ) : ℂ) := by push_cast; norm_num
        have hexp : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [h34, hexp, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      rw [hc_real, Complex.ofReal_re]
      exact Real.rpow_pos_of_pos (by norm_num) _
    linarith

#assert_trust kernel spec_f09_sin_asec_offcut

/-! ### F10 (`CasExpr.acosh`): `sinh(acosh(z)) -> sqrt(z^2 - 1)` -/

theorem spec_f10_sinh_acosh_offcut :
    RefutesRewriteOffCut [(0, .complexAny)]
      (.sinh (.acosh (.var 0)))
      (.sqrt (.sub (.powInt (.var 0) 2) (.intLit 1))) := by
  let z : ℂ := -2 + Complex.I
  let ρ : Nat → ℂ := fun _ => z
  have hm1 : z - 1 = -3 + Complex.I := by apply Complex.ext <;> simp [z]; norm_num
  have hp1 : z + 1 = -1 + Complex.I := by apply Complex.ext <;> simp [z]; norm_num
  have hsq1 : z ^ (2 : ℤ) - ((1 : ℤ) : ℂ) = 2 - 4 * Complex.I := by
    rw [zpow_two]
    apply Complex.ext <;> simp [z] <;> norm_num
  have hsl1 : z - 1 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [hm1]; norm_num))
  have hsl2 : z + 1 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [hp1]; norm_num))
  have hsl3 : z ^ (2 : ℤ) - ((1 : ℤ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [hsq1]; norm_num))
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · simp [ρ, EnvSatisfies, VarDom.Satisfied]
  · refine ⟨trivial, Or.inl ?_⟩
    simp [CasExpr.evalWith, ρ, z]
  · exact ⟨⟨⟨trivial, Or.inl (by decide)⟩, trivial⟩, hsl3⟩
  · apply complex_ne_of_re_lt
    simp only [CasExpr.eval, CasExpr.evalWith, ρ, principalArcosh, hsq1]
    let a : ℂ := (z + 1) ^ ((1 : ℂ) / 2)
    let b : ℂ := (z - 1) ^ ((1 : ℂ) / 2)
    have ha2 : a ^ 2 = z + 1 := csqrt_sq' (z + 1)
    have hb2 : b ^ 2 = z - 1 := csqrt_sq' (z - 1)
    let w : ℂ := z + a * b
    have hw_inv : w * (z - a * b) = 1 := by
      dsimp [w]
      calc (z + a * b) * (z - a * b) = z ^ 2 - a ^ 2 * b ^ 2 := by ring
        _ = z ^ 2 - (z + 1) * (z - 1) := by rw [ha2, hb2]
        _ = 1 := by ring
    have hw_ne : w ≠ 0 := left_ne_zero_of_mul_eq_one hw_inv
    have hsinh : Complex.sinh (Complex.log w) = a * b := by
      rw [Complex.sinh, Complex.exp_neg, Complex.exp_log hw_ne,
        (eq_inv_of_mul_eq_one_right hw_inv).symm]
      dsimp [w]
      ring
    change (Complex.sinh (Complex.log w)).re < ((2 - 4 * Complex.I : ℂ) ^ ((1 : ℂ) / 2)).re
    rw [hsinh]
    have hsl24 : (2 - 4 * Complex.I : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
    have hrhs_re_pos : 0 < ((2 - 4 * Complex.I : ℂ) ^ ((1 : ℂ) / 2)).re := by
      have hne : (2 - 4 * Complex.I : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hsl24
      rw [Complex.cpow_def_of_ne_zero hne]
      have hexp : Complex.log (2 - 4 * Complex.I) * ((1 : ℂ) / 2) =
          ((Real.log ‖(2 - 4 * Complex.I : ℂ)‖ / 2 : ℝ) : ℂ) +
          ((Complex.arg (2 - 4 * Complex.I) / 2 : ℝ) : ℂ) * Complex.I := by
        rw [Complex.log]; push_cast; ring
      rw [hexp, Complex.exp_add_mul_I]
      simp only [Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_re, mul_zero, zero_mul, add_zero, sub_zero]
      apply mul_pos (Real.exp_pos _)
      apply Real.cos_pos_of_mem_Ioo
      have hlt : Complex.arg (2 - 4 * Complex.I) < Real.pi :=
        Complex.arg_lt_pi_iff.mpr (Or.inl (by norm_num))
      have hgt := Complex.neg_pi_lt_arg (2 - 4 * Complex.I)
      constructor <;> linarith
    have hlhs_re_neg : (a * b).re < 0 := by
      have hp1_ne : z + 1 ≠ 0 := Complex.slitPlane_ne_zero hsl2
      have hm1_ne : z - 1 ≠ 0 := Complex.slitPlane_ne_zero hsl1
      have hab : a * b = Complex.exp (Complex.log (z + 1) * ((1 : ℂ) / 2) +
          Complex.log (z - 1) * ((1 : ℂ) / 2)) := by
        dsimp [a, b]
        rw [Complex.cpow_def_of_ne_zero hp1_ne, Complex.cpow_def_of_ne_zero hm1_ne, ← Complex.exp_add]
      rw [hab]
      have hsum : Complex.log (z + 1) * ((1 : ℂ) / 2) + Complex.log (z - 1) * ((1 : ℂ) / 2) =
          (((Real.log ‖z + 1‖ + Real.log ‖z - 1‖) / 2 : ℝ) : ℂ) +
          (((Complex.arg (z + 1) + Complex.arg (z - 1)) / 2 : ℝ) : ℂ) * Complex.I := by
        simp only [Complex.log]; push_cast; ring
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
        linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩]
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
        linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩]
      have ha_lt : Complex.arg (z + 1) < Real.pi :=
        Complex.arg_lt_pi_iff.mpr (Or.inr (by rw [hp1]; norm_num))
      have hb_lt : Complex.arg (z - 1) < Real.pi :=
        Complex.arg_lt_pi_iff.mpr (Or.inr (by rw [hm1]; norm_num))
      have hshift : Real.cos ((Complex.arg (z + 1) + Complex.arg (z - 1)) / 2) =
          -Real.sin ((Complex.arg (z + 1) + Complex.arg (z - 1)) / 2 - Real.pi / 2) := by
        rw [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      rw [hshift, Left.neg_neg_iff]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith

#assert_trust kernel spec_f10_sinh_acosh_offcut

/-! ### F24 (`CasExpr.asin`): `normalize(asin(sin(z))) -> -z` -/

theorem spec_f24_asin_sin_offcut :
    RefutesRewriteOffCut [(0, .complexAny)]
      (.asin (.sin (.var 0)))
      (.neg (.var 0)) := by
  let ρ : Nat → ℂ := fun _ => (1 / 2 : ℂ)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hsin_re : (Complex.sin (1 / 2 : ℂ)).re = Real.sin (1 / 2) := by
    rw [hhalf, ← Complex.ofReal_sin, Complex.ofReal_re]
  have hc_pos : 0 < Real.cos (1 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs_pos : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  have hs_lt : Real.sin (1 / 2) < 1 := by
    nlinarith [sq_pos_of_pos hc_pos, Real.sin_sq_add_cos_sq (1 / 2)]
  refine ⟨ρ, ?_, ?_, trivial, ?_⟩
  · simp [ρ, EnvSatisfies, VarDom.Satisfied]
  · refine ⟨trivial, Or.inr ?_⟩
    simp only [CasExpr.evalWith, ρ, hsin_re]
    exact ⟨by linarith, hs_lt⟩
  · simp only [CasExpr.eval, CasExpr.evalWith, ρ, principalArcsin_sin_half]
    norm_num

#assert_trust kernel spec_f24_asin_sin_offcut

/-! ### F16 (`RightLimitRefutation`): `limit(arg(-1 - I*x) - atan(x), x, 0, '+') -> pi` -/

theorem spec_f16_right_limit :
    RightLimitRefutation
      (.sub (.arg (.sub (.intLit (-1)) (.mul .iUnit (.var 0)))) (.atan (.var 0)))
      (fun _ => 0)
      0
      (Real.pi : ℂ) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x _hx
    refine ⟨⟨⟨trivial, trivial, trivial⟩, ?_⟩, trivial, ?_, ?_⟩
    · intro h0
      have := congrArg Complex.re h0
      simp [CasExpr.evalWith] at this
    · intro h0
      have := congrArg Complex.im h0
      simp [CasExpr.evalWith] at this
    · intro h0
      have := congrArg Complex.im h0
      simp [CasExpr.evalWith] at this
  · intro h
    have hre : Tendsto
        (fun x : ℝ => (((CasExpr.sub (.arg (.sub (.intLit (-1)) (.mul .iUnit (.var 0))))
          (.atan (.var 0))).evalWith .principal (Function.update (fun _ => 0) 0 (x : ℂ)))).re)
        (𝓝[>] 0) (𝓝 Real.pi) :=
      Complex.continuous_re.continuousAt.tendsto.comp h
    have hright : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    obtain ⟨x, hx_pos, hpos⟩ :=
      (hright.and (hre.eventually (lt_mem_nhds Real.pi_pos))).exists
    change 0 < x at hx_pos
    simp only [CasExpr.evalWith, Function.update_self, Int.cast_neg, Int.cast_one,
      Complex.sub_re, Complex.ofReal_re] at hpos
    have harg_neg : Complex.arg (-1 - Complex.I * (x : ℂ)) < 0 := by
      apply Complex.arg_neg_iff.mpr
      simpa [Complex.sub_im, Complex.mul_im] using neg_lt_zero.mpr hx_pos
    have hatan_nn : 0 ≤ (Complex.arctan (x : ℂ)).re := by
      rw [Complex.arctan]
      let d : ℂ := 1 - (x : ℂ) * Complex.I
      let r : ℂ := (1 + (x : ℂ) * Complex.I) / d
      have hd : d ≠ 0 := by
        intro hd0
        have := congrArg Complex.re hd0
        simp [d] at this
      have hr_im : 0 ≤ r.im := by
        have hi : r.im = 2 * x / Complex.normSq d := by
          simp only [r, d, Complex.div_im, Complex.add_im, Complex.sub_im,
            Complex.add_re, Complex.sub_re, Complex.one_re, Complex.one_im,
            Complex.mul_I_im, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [hi]
        exact div_nonneg (by linarith) (Complex.normSq_nonneg d)
      have hre_eq : (-Complex.I / 2 * Complex.log r).re = Complex.arg r / 2 := by
        simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.log_im]
        ring
      change 0 ≤ (-Complex.I / 2 * Complex.log r).re
      rw [hre_eq]
      exact div_nonneg (Complex.arg_nonneg_iff.mpr hr_im) (by norm_num)
    linarith

#assert_trust kernel spec_f16_right_limit

/-! ### F17, F18, F23 (`ParamDefIntRefutation`): Parametric Definite Integrals -/

abbrev f17FormulaExpr : CasExpr :=
  .sub
    (.add
      (.add
        (.sub
          (.mul (.sub (.mul .iUnit (.log (.sub .iUnit (.var 1)))) .iUnit) (.var 1))
          (.mul (.sub (.mul .iUnit (.log (.sub (.neg (.var 1)) .iUnit))) .iUnit) (.var 1)))
        (.log (.sub .iUnit (.var 1))))
      (.log (.sub (.neg (.var 1)) .iUnit)))
    (.intLit 2)

theorem spec_f17_defint_log :
    Nonempty (ParamDefIntRefutation
      (.log (.add (.neg (.var 1)) (.mul .iUnit (.var 0))))
      f17FormulaExpr
      (Ioi 0)
      (-1)
      1) := by
  have him1 : (Complex.I - 1 : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; norm_num at this
  have hmi1 : (-1 - Complex.I : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; norm_num at this
  refine ⟨{
    param := 1
    admissible := by norm_num
    env := fun _ => 1
    param_value := by simp
    formula_defined := ?_
    integrand_defined := ?_
    fails := ?_
  }⟩
  · simp [CasExpr.DefinedAtWith, CasExpr.evalWith, him1, hmi1]
  · refine Filter.Eventually.of_forall fun x => ⟨⟨trivial, trivial, trivial⟩, ?_⟩
    intro h0
    have hre := congrArg Complex.re h0
    simp [CasExpr.evalWith, Function.update] at hre
  · dsimp only
    rintro ⟨hi, heq⟩
    have hnn : 0 ≤ (∫ x : ℝ in (-1 : ℝ)..1,
        (CasExpr.log (.add (.neg (.var 1)) (.mul .iUnit (.var 0)))).evalWith .principal
          (Function.update (fun _ => (1 : ℂ)) 0 (x : ℂ))).re := by
      change 0 ≤ Complex.reCLM (∫ x : ℝ in (-1 : ℝ)..1, _)
      rw [← Complex.reCLM.intervalIntegral_comp_comm hi]
      apply intervalIntegral.integral_nonneg_of_forall (by norm_num)
      intro x
      change 0 ≤ (Complex.log (-1 + Complex.I * (x : ℂ))).re
      rw [Complex.log_re]
      apply Real.log_nonneg
      simpa [Complex.add_re, Complex.mul_re] using Complex.abs_re_le_norm (-1 + Complex.I * (x : ℂ))
    rw [heq] at hnn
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
      rw [Complex.log_im, Complex.arg_nonneg_iff]; norm_num
    have habot : (Complex.log (-1 - Complex.I)).im < 0 := by
      rw [Complex.log_im, Complex.arg_neg_iff]; norm_num
    simp only [CasExpr.evalWith, Int.cast_ofNat, mul_one,
      Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, sub_zero, Complex.re_ofNat] at hnn
    linarith

#assert_trust kernel spec_f17_defint_log

abbrev f18FormulaExpr : CasExpr :=
  .sub
    (.div (.mul (.mul (.intLit 2) .iUnit) (.powRat (.sub (.neg (.var 1)) .iUnit) 3 2)) (.intLit 3))
    (.div (.mul (.mul (.intLit 2) .iUnit) (.powRat (.add (.neg (.var 1)) .iUnit) 3 2)) (.intLit 3))

theorem spec_f18_defint_sqrt :
    Nonempty (ParamDefIntRefutation
      (.sqrt (.add (.neg (.var 1)) (.mul .iUnit (.var 0))))
      f18FormulaExpr
      (Ioi 0)
      (-1)
      1) := by
  refine ⟨{
    param := 1
    admissible := by norm_num
    env := fun _ => 1
    param_value := by simp
    formula_defined := by simp [CasExpr.DefinedAtWith, CasExpr.evalWith]
    integrand_defined := Filter.Eventually.of_forall fun _ => ⟨trivial, trivial, trivial⟩
    fails := ?_
  }⟩
  dsimp only
  rintro ⟨hi, heq⟩
  have hnn : 0 ≤ (∫ x : ℝ in (-1 : ℝ)..1,
      (CasExpr.sqrt (.add (.neg (.var 1)) (.mul .iUnit (.var 0)))).evalWith .principal
        (Function.update (fun _ => (1 : ℂ)) 0 (x : ℂ))).re := by
    change 0 ≤ Complex.reCLM (∫ x : ℝ in (-1 : ℝ)..1, _)
    rw [← Complex.reCLM.intervalIntegral_comp_comm hi]
    apply intervalIntegral.integral_nonneg_of_forall (by norm_num)
    intro x
    change 0 ≤ ((-1 + Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2)).re
    rw [one_div, Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  rw [heq] at hnn
  have h32 : {z : ℂ} → z ≠ 0 →
      (z ^ (((3 : ℤ) : ℂ) / ((2 : ℕ) : ℂ))).im =
        z.re * (z ^ (2⁻¹ : ℂ)).im + z.im * (z ^ (2⁻¹ : ℂ)).re := by
    intro z hz
    rw [show (((3 : ℤ) : ℂ) / ((2 : ℕ) : ℂ)) = 1 + 2⁻¹ by norm_num,
      Complex.cpow_add _ _ hz, Complex.cpow_one, Complex.mul_im]
  have hgap (z : ℂ) : Real.sqrt ((‖z‖ - 1) / 2) < Real.sqrt ((‖z‖ + 1) / 2) :=
    (Real.sqrt_lt_sqrt_iff_of_pos (by positivity)).mpr (by linarith)
  have hup : ((-1 + Complex.I : ℂ) ^ (((3 : ℤ) : ℂ) / ((2 : ℕ) : ℂ))).im < 0 := by
    rw [h32 (by intro h; have := congrArg Complex.im h; norm_num at this),
      Complex.cpow_inv_two_im_eq_sqrt (by norm_num), Complex.cpow_inv_two_re]
    rw [show (-1 + Complex.I).re = -1 by norm_num, show (-1 + Complex.I).im = 1 by norm_num,
      sub_neg_eq_add, ← sub_eq_add_neg, neg_one_mul, one_mul]
    linarith [hgap (-1 + Complex.I)]
  have hdown : 0 < ((-1 - Complex.I : ℂ) ^ (((3 : ℤ) : ℂ) / ((2 : ℕ) : ℂ))).im := by
    rw [h32 (by intro h; have := congrArg Complex.im h; norm_num at this),
      Complex.cpow_inv_two_im_eq_neg_sqrt (by norm_num), Complex.cpow_inv_two_re]
    rw [show (-1 - Complex.I).re = -1 by norm_num, show (-1 - Complex.I).im = -1 by norm_num,
      sub_neg_eq_add, ← sub_eq_add_neg, neg_one_mul, neg_one_mul, neg_neg]
    linarith [hgap (-1 - Complex.I)]
  simp only [CasExpr.evalWith, SemProfile.powRat, Int.cast_ofNat,
    Complex.sub_re, Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero,
    mul_one, zero_mul, zero_sub] at hnn
  linarith

#assert_trust kernel spec_f18_defint_sqrt

theorem spec_f23_defint_pole :
    Nonempty (ParamDefIntRefutation
      (.div (.intLit 1) (.powInt (.sub (.var 0) (.var 1)) 2))
      (.sub (.div (.intLit (-1)) (.sub (.intLit 2) (.var 1))) (.div (.intLit 1) (.var 1)))
      univ
      0
      2) := by
  refine ⟨{
    param := 1
    admissible := trivial
    env := fun _ => 1
    param_value := by simp
    formula_defined := by norm_num [CasExpr.DefinedAtWith, CasExpr.evalWith]
    integrand_defined := ?_
    fails := ?_
  }⟩
  · filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ)))] with x hx
    refine ⟨trivial, ⟨⟨trivial, trivial⟩, Or.inl (by decide)⟩, ?_⟩
    have hx_ne : x ≠ 1 := hx
    have hsub_ne : (x : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx_ne)
    simpa [CasExpr.evalWith, Function.update] using zpow_ne_zero 2 hsub_ne
  · dsimp only
    rintro ⟨hi, _⟩
    have hnorm : IntervalIntegrable (fun x : ℝ => ((x - 1) ^ 2)⁻¹) volume 0 2 := by
      convert hi.norm using 1
      ext x
      change ((x - 1) ^ 2)⁻¹ = ‖((1 : ℤ) : ℂ) / (((x : ℂ) - 1) ^ (2 : ℤ))‖
      have hcast : (((1 : ℤ) : ℂ) / (((x : ℂ) - 1) ^ (2 : ℤ))) = ((((x - 1) ^ 2)⁻¹ : ℝ) : ℂ) := by
        rw [Int.cast_one, zpow_two]
        push_cast
        rw [one_div, sq]
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    have hright : IntervalIntegrable (fun x : ℝ => ((x - 1) ^ 2)⁻¹) volume 1 2 :=
      hnorm.mono_set (by norm_num [uIcc_of_le, Icc_subset_Icc])
    have hshift : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume 0 1 := by
      convert hright.comp_add_right 1 using 1 <;> norm_num
    have hpow : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioo 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat] using hshift
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hpow
    norm_num at this

#assert_trust kernel spec_f23_defint_pole

/-! ### F19, F20, F21 (`SolveSet*Refutation` & `SemProfile.realOddRoot`): Equation Solvers -/

theorem spec_f19_solveset_log :
    SolveSetComplexRefutation
      (.sub (.log (.var 0)) (.mul (.mul (.intLit 2) .piConst) .iUnit))
      (fun _ => 0)
      {1} := by
  refine ⟨fun h => ?_⟩
  have hmem := h.symm ▸ Set.mem_singleton (1 : ℂ)
  have heq := congrArg Complex.im hmem.2
  simp [CasExpr.evalWith, Function.update, Complex.mul_im, Complex.mul_re] at heq

#assert_trust kernel spec_f19_solveset_log

theorem spec_f20_solveset_cbrt_principal :
    SolveSetRealRefutation
      (.add (.powRat (.var 0) 1 3) (.intLit 2))
      (fun _ => 0)
      {-8}
      .principal := by
  refine ⟨fun h => ?_⟩
  have hmem := h.symm ▸ Set.mem_singleton (-8 : ℝ)
  have him := congrArg Complex.im hmem.2
  simp only [CasExpr.evalWith, SemProfile.powRat, Function.update_self,
    Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Complex.add_im, Complex.zero_im] at him
  have hcast : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.cpow_ofReal_im, Complex.arg_ofReal_of_neg (by norm_num)] at him
  have hs : 0 < Real.sin (Real.pi * (1 / 3)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hn : 0 < ‖((-8 : ℝ) : ℂ)‖ ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  exact (mul_pos hn hs).ne' (by simpa only [Complex.im_ofNat, add_zero] using him)

#assert_trust kernel spec_f20_solveset_cbrt_principal

theorem spec_f20_solveset_cbrt_real_odd_holds :
    {x : ℝ | let env := Function.update (fun _ => (0 : ℂ)) 0 (x : ℂ);
      (CasExpr.add (.powRat (.var 0) 1 3) (.intLit 2)).DefinedAtWith .realOddRoot env ∧
      (CasExpr.add (.powRat (.var 0) 1 3) (.intLit 2)).evalWith .realOddRoot env = 0} = {-8} := by
  have hodd3 : Odd (3 : ℕ) := by decide
  ext x
  simp only [mem_ofPred_eq, mem_singleton_iff, CasExpr.DefinedAtWith, CasExpr.evalWith,
    Function.update_self, SemProfile.powRat, Complex.ofReal_im, Complex.ofReal_re,
    hodd3, and_self, ↓reduceIte, Int.cast_ofNat]
  constructor
  · rintro ⟨_, heq⟩
    have hre := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofNat, Complex.zero_re] at hre
    unfold realOddPow at hre
    simp only [zpow_one, Int.cast_one, Nat.cast_ofNat] at hre
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [Real.sign_of_neg hx, abs_of_neg hx] at hre
      have hrpow : (-x) ^ ((1 : ℝ) / 3) = 2 := by linarith
      have hcube : ((-x) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) = (2 : ℝ) ^ (3 : ℝ) :=
        congrArg (fun t : ℝ => t ^ (3 : ℝ)) hrpow
      rw [← Real.rpow_mul (by linarith : 0 ≤ -x)] at hcube
      norm_num at hcube
      linarith
    · norm_num at hre
    · rw [Real.sign_of_pos hx, one_mul] at hre
      linarith [Real.rpow_nonneg (abs_nonneg x) ((1 : ℝ) / 3)]
  · rintro rfl
    refine ⟨⟨⟨trivial, by decide, Or.inl (by decide)⟩, trivial⟩, ?_⟩
    have hval : realOddPow (-8 : ℝ) 1 3 = -2 := by
      unfold realOddPow
      rw [Real.sign_of_neg (by norm_num : (-8 : ℝ) < 0), zpow_one,
        abs_of_neg (by norm_num : (-8 : ℝ) < 0)]
      have h8 : (-(-8 : ℝ)) ^ ((1 : ℤ) / (3 : ℕ) : ℝ) = 2 := by
        have : (-(-8 : ℝ)) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
        rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [h8]
      ring
    rw [hval]
    norm_num

#assert_trust kernel spec_f20_solveset_cbrt_real_odd_holds

theorem spec_f21_solveset_missed_root :
    SolveSetRealRefutation
      (.mul (.sub (.var 0) (.intLit 2))
        (.sub (.sqrt (.add (.intLit 3) (.mul (.mul (.intLit 4) .iUnit) (.var 0))))
          (.add (.intLit 2) .iUnit)))
      (fun _ => 0)
      {2} := by
  refine ⟨fun h => ?_⟩
  have hsq : (2 + Complex.I : ℂ) ^ 2 = 3 + 4 * Complex.I := by
    apply Complex.ext <;> norm_num [pow_two, Complex.mul_re, Complex.mul_im]
  have hmem : (1 : ℝ) ∈ {x : ℝ |
      let env := Function.update (fun _ => (0 : ℂ)) 0 (x : ℂ)
      (CasExpr.mul (.sub (.var 0) (.intLit 2))
        (.sub (.sqrt (.add (.intLit 3) (.mul (.mul (.intLit 4) .iUnit) (.var 0))))
          (.add (.intLit 2) .iUnit))).DefinedAtWith .principal env ∧
      (CasExpr.mul (.sub (.var 0) (.intLit 2))
        (.sub (.sqrt (.add (.intLit 3) (.mul (.mul (.intLit 4) .iUnit) (.var 0))))
          (.add (.intLit 2) .iUnit))).evalWith .principal env = 0} := by
    refine ⟨by simp [CasExpr.DefinedAtWith], ?_⟩
    simp only [CasExpr.evalWith, Function.update_self, Complex.ofReal_one,
      Int.cast_ofNat, mul_one, one_div, ← hsq]
    rw [Complex.sq_cpow_two_inv (by norm_num)]
    ring
  rw [h] at hmem
  norm_num at hmem

#assert_trust kernel spec_f21_solveset_missed_root

/-! ### F22 (`FirstOrderRealIvpSpec`): Venselaar Bernoulli Initial-Value Problem -/

theorem spec_f22_venselaar_ivp :
    venselaarIvp.HasSolution ∧ venselaarIvp.ResidualFailure venselaarCas := by
  refine ⟨⟨venselaarTrue, venselaarTrue_solves⟩, 1, by norm_num [venselaarIvp], ?_⟩
  intro hd
  exact f22_maxima_sage_venselaar_ivp_false.2.2.2 1 one_ne_zero hd.deriv

#assert_trust kernel spec_f22_venselaar_ivp

end CasAudit.Findings
