import CasAudit.Expr
import LeanCert.Tactic

set_option leancert.trust "kernel"

namespace CasAudit.Loci

open Complex
open scoped Real

theorem f04_sqrt_inv_locus (x : ℝ) (hx : x ≠ 0) :
    (CasExpr.sub (.sqrt (.div (.intLit 1) (.var 0))) (.div (.intLit 1) (.sqrt (.var 0)))).eval
      (fun _ => (x : ℂ)) = 0 ↔ 0 < x := by
  simp only [CasExpr.eval, CasExpr.evalWith, Int.cast_one]
  change (1 / (x : ℂ)) ^ (1 / 2 : ℂ) - 1 / (x : ℂ) ^ (1 / 2 : ℂ) = 0 ↔ _
  simp only [one_div, sub_eq_zero]
  constructor
  · intro h
    by_contra! hn
    have hneg := lt_of_le_of_ne hn hx
    have him (r : ℝ) (hr : r < 0) : 0 < ((r : ℂ) ^ (2⁻¹ : ℂ)).im := by
      rw [cpow_inv_two_im_eq_sqrt (by simp), Real.sqrt_pos, ofReal_re]
      linarith [norm_nonneg (r : ℂ)]
    have hleft := him x⁻¹ (inv_lt_zero.mpr hneg)
    rw [ofReal_inv, h, inv_im] at hleft
    exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (him x hneg).le)
      (normSq_nonneg _)).not_gt hleft
  · exact fun hp => inv_cpow_ofReal_nonneg hp.le _

#assert_trust kernel f04_sqrt_inv_locus

theorem f07_log_sq_locus (z : ℂ) (hz : z ≠ 0) :
    (CasExpr.log (.powInt (.var 0) 2)).eval (fun _ => z) =
      (CasExpr.mul (.intLit 2) (.log (.var 0))).eval (fun _ => z) ↔
      -(π / 2) < arg z ∧ arg z ≤ π / 2 := by
  change log (z ^ (2 : ℤ)) = 2 * log z ↔ _
  rw [zpow_two, two_mul, log_mul_eq_add_log_iff hz hz, Set.mem_Ioc]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

#assert_trust kernel f07_log_sq_locus

theorem f11_arg_mul_locus (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    (CasExpr.arg (.mul (.var 0) (.var 1))).eval (fun | 0 => z | _ => w) =
      (CasExpr.add (.arg (.var 0)) (.arg (.var 1))).eval (fun | 0 => z | _ => w) ↔
      -π < arg z + arg w ∧ arg z + arg w ≤ π := by
  change ((arg (z * w) : ℝ) : ℂ) = (arg z : ℂ) + (arg w : ℂ) ↔ _
  rw [← ofReal_add, ofReal_inj]
  exact arg_mul_eq_add_arg_iff hz hw

#assert_trust kernel f11_arg_mul_locus

theorem arg_ne_pi_iff_mem_slitPlane (z : ℂ) (hz : z ≠ 0) :
    arg z ≠ π ↔ z ∈ slitPlane := by
  simp [mem_slitPlane_iff_arg, hz]

#assert_trust kernel arg_ne_pi_iff_mem_slitPlane

theorem f12_log_inv_locus (z : ℂ) (_hz : z ≠ 0) :
    (CasExpr.log (.div (.intLit 1) (.var 0))).eval (fun _ => z) =
      (CasExpr.neg (.log (.var 0))).eval (fun _ => z) ↔ arg z ≠ π := by
  simp only [CasExpr.eval, CasExpr.evalWith, Int.cast_one]
  change log (1 / z) = -log z ↔ _
  rw [one_div]
  refine ⟨fun h hπ => ?_, log_inv z⟩
  have hi := congrArg Complex.im h
  rw [log_im, neg_im, log_im, arg_inv, ite_eq_left hπ, hπ] at hi
  linarith [Real.pi_pos]

#assert_trust kernel f12_log_inv_locus

theorem f15_log_exp_imag_locus (x : ℝ) :
    (CasExpr.log (.cpow (.intLit 2) (.mul .iUnit (.var 0)))).eval (fun _ => (x : ℂ)) =
      (CasExpr.mul (.mul .iUnit (.var 0)) (.log (.intLit 2))).eval (fun _ => (x : ℂ)) ↔
      -π < x * Real.log 2 ∧ x * Real.log 2 ≤ π := by
  change log ((2 : ℂ) ^ (I * (x : ℂ))) = I * x * log 2 ↔ _
  rw [cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), mul_comm (log 2)]
  let u := I * (x : ℂ) * log 2
  have hu : u.im = x * Real.log 2 := by
    have hl : log (2 : ℂ) = (Real.log 2 : ℂ) :=
      (ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
    unfold u
    rw [hl, mul_im, ofReal_im, ofReal_re, I_mul_im, ofReal_re, mul_zero, zero_add]
  change log (cexp u) = u ↔ _
  rw [← hu]
  constructor
  · intro h
    rw [← h, log_im]
    exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩
  · exact fun ⟨hl, hu'⟩ => log_exp hl hu'

#assert_trust kernel f15_log_exp_imag_locus

end CasAudit.Loci
