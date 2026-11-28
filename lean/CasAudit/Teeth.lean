import CasAudit.Expr
import LeanCert.Tactic

set_option leancert.trust "kernel"

namespace CasAudit.Teeth

open Complex
open scoped Real

abbrev atanSum : CasExpr := .add (.atan (.var 0)) (.atan (.neg (.var 0)))

theorem tooth_atan_odd_offcut (ρ : Nat → ℂ) (h : atanSum.OffBranchCut ρ) :
    atanSum.eval ρ = 0 := by
  let z := ρ 0
  let d := 1 - z * I
  let r := (1 + z * I) / d
  have hr : r ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    by_cases hx : z.re ≠ 0
    · right
      have hd : d ≠ 0 := by
        intro hd
        have := congrArg Complex.im hd
        simp [d, sub_im] at this
        exact hx this
      have hi : r.im = 2 * z.re / normSq d := by
        simp only [r, div_im, d, add_im, sub_im, add_re, sub_re, one_re, one_im,
          mul_I_im, mul_I_re]
        ring
      rw [hi]
      exact div_ne_zero (mul_ne_zero two_ne_zero hx) (normSq_pos.mpr hd).ne'
    · push Not at hx
      obtain ⟨hl, hu⟩ := h.1.2.resolve_left (not_ne_iff.mpr hx)
      left
      have hd : d ≠ 0 := by
        intro heq
        have hdre := congrArg Complex.re heq
        change -1 < z.im at hl
        simp [d, sub_re] at hdre
        linarith
      have hr' : r.re = ((1 - z.im) * (1 + z.im) - z.re ^ 2) / normSq d := by
        simp only [r, div_re, d, add_im, sub_im, add_re, sub_re, one_re, one_im,
          mul_I_im, mul_I_re]
        ring
      rw [hr', hx]
      change z.im < 1 at hu
      change -1 < z.im at hl
      apply div_pos _ (normSq_pos.mpr hd)
      simpa using mul_pos (sub_pos.mpr hu) (show 0 < 1 + z.im by linarith)
  change arctan z + arctan (-z) = 0
  have hratio : (1 + -z * I) / (1 - -z * I) = r⁻¹ := by
    simp [r, d, sub_eq_add_neg]
  rw [arctan, arctan, hratio, log_inv _ (slitPlane_arg_ne_pi hr)]
  change -I / 2 * log r + -I / 2 * -log r = 0
  ring

#assert_trust kernel tooth_atan_odd_offcut

theorem tooth_atan_not_refutable_offcut :
    ¬ RefutesRewriteOffCut [(0, .complexAny)] atanSum (.intLit 0) := by
  rintro ⟨ρ, _, h, _, hne⟩
  apply hne
  simpa only [CasExpr.eval, CasExpr.evalWith, Int.cast_zero] using tooth_atan_odd_offcut ρ h

#assert_trust kernel tooth_atan_not_refutable_offcut

theorem tooth_atan_cut_trap_value :
    atanSum.eval (fun _ => -2 * I) = (π : ℂ) := by
  change arctan (-2 * I) + arctan (-(-2 * I)) = (π : ℂ)
  have hπ : arg (-3 : ℂ) = π := by
    simpa using arg_ofReal_of_neg (by norm_num : (-3 : ℝ) < 0)
  have h₁ : (1 + (-2 * I) * I) / (1 - (-2 * I) * I) = -3 := by
    rw [mul_assoc, I_mul_I]; norm_num
  have h₂ : (1 + -(-2 * I) * I) / (1 - -(-2 * I) * I) = (-3 : ℂ)⁻¹ := by
    rw [← h₁, inv_div]
    simp [sub_eq_add_neg]
  rw [arctan, arctan, h₁, h₂, log_inv_eq_ite, ite_eq_left hπ]
  apply Complex.ext <;>
    simp [mul_re, mul_im, log_im, hπ, div_ofNat_re, div_ofNat_im]
  ring

#assert_trust kernel tooth_atan_cut_trap_value

theorem tooth_atan_cut_trap : RefutesRewrite [(0, .complexAny)] atanSum (.intLit 0) := by
  refine ⟨fun _ => -2 * I, ?_, ?_, trivial, ?_⟩
  · simp [EnvSatisfies, VarDom.Satisfied]
  · norm_num [atanSum, CasExpr.DefinedAtWith, CasExpr.evalWith, Complex.ext_iff, mul_im]
  · change atanSum.eval _ ≠ ((0 : ℤ) : ℂ)
    rw [tooth_atan_cut_trap_value, Int.cast_zero]
    exact ofReal_ne_zero.mpr Real.pi_ne_zero

#assert_trust kernel tooth_atan_cut_trap

abbrev cubeRootCube : CasExpr := .powRat (.powInt (.var 0) 3) 1 3

theorem tooth_real_odd_cube_root_semantics (x : ℝ) :
    cubeRootCube.evalWith .realOddRoot (fun _ => (x : ℂ)) =
      (CasExpr.var 0).evalWith .realOddRoot (fun _ => (x : ℂ)) := by
  have ho : Odd (3 : ℕ) := by decide
  change SemProfile.realOddRoot.powRat ((x : ℂ) ^ (3 : ℤ)) 1 3 = (x : ℂ)
  rw [← ofReal_zpow, zpow_ofNat]
  simp only [SemProfile.powRat, ofReal_im, ho, and_self, ite_true, ofReal_re, realOddPow,
    ofReal_inj, zpow_one, Int.cast_one, one_div, abs_pow]
  rw [Real.pow_rpow_inv_natCast (abs_nonneg x) (by decide : (3 : ℕ) ≠ 0)]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg (by exact (show Odd (3 : ℕ) by decide).pow_neg hx), abs_of_neg hx]
    ring
  · simp
  · rw [Real.sign_of_pos (pow_pos hx _), abs_of_pos hx, one_mul]

#assert_trust kernel tooth_real_odd_cube_root_semantics

theorem tooth_real_odd_cube_root_not_refutable :
    ¬ RefutesRewriteWith .realOddRoot [(0, .realAny)] cubeRootCube (.var 0) := by
  rintro ⟨ρ, hρ, _, _, hne⟩
  have hi : (ρ 0).im = 0 := hρ (0, .realAny) (by simp)
  have hz : ((ρ 0).re : ℂ) = ρ 0 := Complex.ext rfl (by simpa using hi.symm)
  apply hne
  simpa only [cubeRootCube, CasExpr.evalWith, hz] using tooth_real_odd_cube_root_semantics (ρ 0).re

#assert_trust kernel tooth_real_odd_cube_root_not_refutable

theorem tooth_principal_cube_root_refutes : RefutesRewrite [(0, .realNeg)] cubeRootCube (.var 0) := by
  refine ⟨fun _ => -2, ?_, ⟨⟨trivial, Or.inl (by decide)⟩, by decide, Or.inl (by decide)⟩,
    trivial, ?_⟩
  · norm_num [EnvSatisfies, VarDom.Satisfied]
  · change ((-2 : ℂ) ^ (3 : ℤ)) ^ (((1 : ℤ) : ℂ) / ((3 : ℕ) : ℂ)) ≠ -2
    norm_num1
    intro heq
    have him := congrArg Complex.im heq
    have hc : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, cpow_ofReal_im] at him
    have ha : arg (-8 : ℂ) = π := by
      simpa using arg_ofReal_of_neg (by norm_num : (-8 : ℝ) < 0)
    rw [ha] at him
    have hs := Real.sin_pos_of_pos_of_lt_pi (x := π * (1 / 3)) (by positivity) (by linarith [Real.pi_pos])
    have hn : 0 < ‖(-8 : ℂ)‖ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    exact (mul_pos hn hs).ne' (by simpa using him)

#assert_trust kernel tooth_principal_cube_root_refutes

theorem tooth_log_mul_right_halfplane (z w : ℂ) (hz : 0 < z.re) (hw : 0 < w.re) :
    (CasExpr.log (.mul (.var 0) (.var 1))).eval (fun | 0 => z | _ => w) =
      (CasExpr.add (.log (.var 0)) (.log (.var 1))).eval (fun | 0 => z | _ => w) := by
  have nz (v : ℂ) (hv : 0 < v.re) : v ≠ 0 := fun h => by simp [h] at hv
  apply (log_mul_eq_add_log_iff (nz z hz) (nz w hw)).mpr
  have h₁ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have h₂ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩

#assert_trust kernel tooth_log_mul_right_halfplane

end CasAudit.Teeth
