import CasAudit.FriCAS.ElemntryKernel

/-! # Principal roots and inverse function coordinates

The half-plane test includes the positive imaginary axis, matching the
principal logarithm's upper value on the negative real axis.
-/

set_option leancert.trust "kernel"

namespace CasAudit.FriCAS
open Complex

noncomputable abbrev R (z : ℂ) := z ^ ((1 : ℂ) / 2)

def RootSide (z : ℂ) : Prop := 0 < z.re ∨ (z.re = 0 ∧ 0 ≤ z.im)

theorem root_sq (z : ℂ) : R z ^ 2 = z := by
  by_cases hz : z = 0
  · subst z; norm_num [R]
  · rw [R, sq, ← cpow_add _ _ hz]
    norm_num

#assert_trust kernel root_sq

theorem root_side (z : ℂ) : RootSide (R z) := by
  have hr : 0 ≤ (R z).re := by
    rw [R, one_div, cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  rcases hr.eq_or_lt with he | hp
  · right
    refine ⟨he.symm, ?_⟩
    have him := congrArg Complex.im (root_sq z)
    simp [sq, mul_im, he.symm] at him
    rw [R, one_div, cpow_inv_two_im_eq_sqrt (by linarith : 0 ≤ z.im)]
    exact Real.sqrt_nonneg _
  · exact Or.inl hp

#assert_trust kernel root_side

theorem root_eq_iff {v p : ℂ} (hv : v ^ 2 = p) : v = R p ↔ RootSide v := by
  refine ⟨fun h => h ▸ root_side _, fun hs => ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hv.trans (root_sq p).symm) with h | h
  · exact h
  · have ht := root_side p
    rw [h] at hs
    rcases hs with hs | ⟨hs, hs'⟩ <;> rcases ht with ht | ⟨ht, ht'⟩ <;>
      simp only [neg_re, neg_im] at * <;> apply Complex.ext <;>
      simp only [h, neg_re, neg_im] <;> linarith

#assert_trust kernel root_eq_iff

noncomputable abbrev principalArccot (z : ℂ) := arctan z⁻¹
noncomputable abbrev fricasArccot (z : ℂ) := (Real.pi : ℂ) / 2 - arctan z
noncomputable abbrev principalArcsec (z : ℂ) := principalArccos z⁻¹
noncomputable abbrev principalArccsc (z : ℂ) := principalArcsin z⁻¹
noncomputable abbrev principalArcoth (z : ℂ) := principalArtanh z⁻¹
noncomputable abbrev principalArsech (z : ℂ) := principalArcosh z⁻¹
noncomputable abbrev principalArcsch (z : ℂ) := principalArsinh z⁻¹

noncomputable abbrev acoshRoot (z : ℂ) := R (z + 1) * R (z - 1)

theorem acoshRoot_sq (z : ℂ) : acoshRoot z ^ 2 = z ^ 2 - 1 := by
  rw [acoshRoot, mul_pow, root_sq, root_sq]
  ring

#assert_trust kernel acoshRoot_sq

private theorem log_pair {s c : ℂ} (h : c ^ 2 - s ^ 2 = 1) :
    sinh (log (c + s)) = s ∧ cosh (log (c + s)) = c := by
  have hp : (c + s) * (c - s) = 1 := by linear_combination h
  have hn := left_ne_zero_of_mul_eq_one hp
  have hi := (eq_inv_of_mul_eq_one_right hp).symm
  simp only [sinh, cosh, exp_neg, exp_log hn, hi]
  constructor <;> ring

theorem asin_pair (z : ℂ) :
    sin (principalArcsin z) = z ∧ cos (principalArcsin z) = R (1 - z ^ 2) := by
  let k := R (1 - z ^ 2)
  have hk : k ^ 2 = 1 - z ^ 2 := root_sq _
  have h := log_pair (s := I * z) (c := k) (by rw [mul_pow, I_sq, hk]; ring)
  have he : principalArcsin z = -(log (k + I * z) * I) := by
    unfold principalArcsin
    rw [add_comm (I * z)]
    dsimp [k, R]; ring
  rw [he, sin_neg, sin_mul_I, cos_neg, cos_mul_I, h.1, h.2]
  simp [k, mul_comm, mul_left_comm]

#assert_trust kernel asin_pair

theorem acos_pair (z : ℂ) :
    sin (principalArccos z) = R (1 - z ^ 2) ∧ cos (principalArccos z) = z := by
  simpa [principalArccos, sin_pi_div_two_sub, cos_pi_div_two_sub] using (asin_pair z).symm

#assert_trust kernel acos_pair

theorem asinh_pair (z : ℂ) :
    sinh (principalArsinh z) = z ∧ cosh (principalArsinh z) = R (z ^ 2 + 1) := by
  change sinh (log (z + R (z ^ 2 + 1))) = _ ∧ cosh (log (z + R (z ^ 2 + 1))) = _
  rw [add_comm z (R _)]
  exact log_pair (by rw [root_sq]; ring)

#assert_trust kernel asinh_pair

theorem acosh_pair (z : ℂ) :
    sinh (principalArcosh z) = acoshRoot z ∧ cosh (principalArcosh z) = z :=
  log_pair (by rw [acoshRoot_sq]; ring)

#assert_trust kernel acosh_pair

/-- The logarithm in Mathlib's arctangent is evaluated strictly off its cut. -/
def AtanOpen (z : ℂ) : Prop := (1 + z * I) / (1 - z * I) ∈ slitPlane

theorem atan_pair (z : ℂ) (hz : AtanOpen z) :
    sin (arctan z) = z / R (1 + z ^ 2) ∧ cos (arctan z) = (R (1 + z ^ 2))⁻¹ := by
  let q := (1 + z * I) / (1 - z * I)
  have hn : q ≠ 0 := slitPlane_ne_zero hz
  have harg : q.arg < Real.pi := lt_of_le_of_ne (arg_le_pi _) (mem_slitPlane_iff_arg.mp hz).1
  have hhalf : (arctan z).re = q.arg / 2 := by
    simp [arctan, q, div_ofNat_re, div_ofNat_im, mul_re, log_im]
    ring
  have hcos : 0 < (cos (arctan z)).re := by
    have coord (w : ℂ) : (cos w).re = Real.cos w.re * Real.cosh w.im := by
      conv_lhs => rw [← re_add_im w, cos_add, cos_mul_I, sin_mul_I]
      rw [← ofReal_cos, ← ofReal_sin, ← ofReal_cosh, ← ofReal_sinh]
      simp [-ofReal_cos]
    rw [coord, hhalf]
    apply mul_pos _ (Real.cosh_pos _)
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [neg_pi_lt_arg q]
  have hc : cos (arctan z) ≠ 0 := by intro h; simp [h] at hcos
  have hi : z ≠ I := by rintro rfl; simp [q] at hn
  have hni : z ≠ -I := by rintro rfl; simp [q] at hn
  have hs := (div_eq_iff hc).mp (tan_arctan hi hni)
  have hcircle := sin_sq_add_cos_sq (arctan z)
  rw [hs] at hcircle
  have hsq : ((cos (arctan z))⁻¹) ^ 2 = 1 + z ^ 2 := by
    field_simp
    linear_combination -hcircle
  have hr := (root_eq_iff hsq).2 (Or.inl (by
    rw [inv_re]; exact div_pos hcos (normSq_pos.mpr hc)))
  rw [← hr, inv_inv, div_inv_eq_mul, hs]
  exact ⟨rfl, rfl⟩

#assert_trust kernel atan_pair

private theorem log_factors (z : ℂ) (hp : 1 + z ≠ 0) (hm : 1 - z ≠ 0) :
    log ((1 + z) * (1 - z)) = log (1 + z) + log (1 - z) := by
  apply (log_mul_eq_add_log_iff hp hm).mpr
  have hp₁ := neg_pi_lt_arg (1 + z)
  have hp₂ := arg_le_pi (1 + z)
  have hm₁ := neg_pi_lt_arg (1 - z)
  have hm₂ := arg_le_pi (1 - z)
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · have h₁ : (1 + z).arg < 0 := arg_neg_iff.mpr (by simpa)
    have h₂ : 0 ≤ (1 - z).arg := arg_nonneg_iff.mpr (by simp; linarith)
    constructor <;> linarith
  · have onePos : 0 ≤ (1 + z).re ∨ 0 ≤ (1 - z).re := by
      simp only [add_re, sub_re, one_re]; by_contra! hn; linarith [hn.1, hn.2]
    rcases onePos with h | h
    · have ha : (1 + z).arg = 0 := arg_eq_zero_iff.mpr ⟨h, by simp [hz]⟩
      simpa [ha] using And.intro hm₁ hm₂
    · have ha : (1 - z).arg = 0 := arg_eq_zero_iff.mpr ⟨h, by simp [hz]⟩
      simpa [ha] using And.intro hp₁ hp₂
  · have h₁ : 0 ≤ (1 + z).arg := arg_nonneg_iff.mpr (by simpa using hz.le)
    have h₂ : (1 - z).arg < 0 := arg_neg_iff.mpr (by simpa)
    constructor <;> linarith

theorem atanh_pair (z : ℂ) (hp : 1 + z ≠ 0) (hm : 1 - z ≠ 0) :
    sinh (principalArtanh z) = z / R (1 - z ^ 2) ∧
    cosh (principalArtanh z) = (R (1 - z ^ 2))⁻¹ := by
  let a := R (1 + z)
  let b := R (1 - z)
  have ha : a ^ 2 = 1 + z := root_sq _
  have hb : b ^ 2 = 1 - z := root_sq _
  have an : a ≠ 0 := fun h => hp (by rw [← ha, h]; norm_num)
  have bn : b ≠ 0 := fun h => hm (by rw [← hb, h]; norm_num)
  have ab : (1 + z) * (1 - z) = 1 - z ^ 2 := by ring
  have prod : R (1 - z ^ 2) = a * b := by
    rw [← ab, R, cpow_def_of_ne_zero (mul_ne_zero hp hm), log_factors z hp hm,
      add_mul, exp_add]
    simp only [a, b, cpow_def_of_ne_zero hp, cpow_def_of_ne_zero hm]
  have hexp : exp (principalArtanh z) = a / b := by
    rw [principalArtanh, mul_comm, sub_mul, exp_sub]
    simp only [a, b, cpow_def_of_ne_zero hp, cpow_def_of_ne_zero hm]
  rw [sinh, cosh, exp_neg, hexp, prod]
  constructor <;> field_simp <;> grind

#assert_trust kernel atanh_pair

theorem fricasAcot_pair (z : ℂ) (hd : AtanOpen z) :
    sin (fricasArccot z) = (R (1 + z ^ 2))⁻¹ ∧
    cos (fricasArccot z) = z / R (1 + z ^ 2) := by
  simpa [fricasArccot, sin_pi_div_two_sub, cos_pi_div_two_sub] using (atan_pair z hd).symm

#assert_trust kernel fricasAcot_pair

theorem atan_root_ne (z : ℂ) (hd : AtanOpen z) : R (1 + z ^ 2) ≠ 0 := by
  intro h
  have := sin_sq_add_cos_sq (arctan z)
  rw [(atan_pair z hd).1, (atan_pair z hd).2, h] at this
  norm_num at this

#assert_trust kernel atan_root_ne

theorem atanh_root_ne (z : ℂ) (hp : 1 + z ≠ 0) (hm : 1 - z ≠ 0) : R (1 - z ^ 2) ≠ 0 := by
  intro h
  apply mul_ne_zero hp hm
  calc (1 + z) * (1 - z) = R (1 - z ^ 2) ^ 2 := by rw [root_sq]; ring
       _ = 0 := by rw [h]; norm_num

#assert_trust kernel atanh_root_ne

/-- Oriented kernels for reciprocal arguments, in the normalization of the source. -/
noncomputable abbrev secRoot (z : ℂ) := z * R (1 - z⁻¹ ^ 2)
noncomputable abbrev cschRoot (z : ℂ) := z * R (z⁻¹ ^ 2 + 1)
noncomputable abbrev cotRoot (z : ℂ) := z * R (1 + z⁻¹ ^ 2)
noncomputable abbrev sechRoot (z : ℂ) := z * acoshRoot z⁻¹

theorem secRoot_sq (z : ℂ) (hz : z ≠ 0) : secRoot z ^ 2 = z ^ 2 - 1 := by
  rw [secRoot, mul_pow, root_sq]
  field_simp

#assert_trust kernel secRoot_sq

theorem cotRoot_sq (z : ℂ) (hz : z ≠ 0) : cotRoot z ^ 2 = 1 + z ^ 2 := by
  rw [cotRoot, mul_pow, root_sq]
  field_simp
  ring

#assert_trust kernel cotRoot_sq

theorem cschRoot_sq (z : ℂ) (hz : z ≠ 0) : cschRoot z ^ 2 = z ^ 2 + 1 := by
  rw [cschRoot, mul_pow, root_sq]
  field_simp
  ring

#assert_trust kernel cschRoot_sq

theorem sechRoot_sq (z : ℂ) (hz : z ≠ 0) : sechRoot z ^ 2 = 1 - z ^ 2 := by
  rw [sechRoot, mul_pow, acoshRoot_sq]
  field_simp

#assert_trust kernel sechRoot_sq

private theorem root_real {x : ℝ} (hx : 0 ≤ x) : R (x : ℂ) = (Real.sqrt x : ℂ) := by
  symm
  apply (root_eq_iff (by exact_mod_cast Real.sq_sqrt hx)).2
  rcases (Real.sqrt_nonneg x).eq_or_lt with h | h
  · exact Or.inr ⟨h.symm, le_rfl⟩
  · exact Or.inl h

private theorem root_real_neg {x : ℝ} (hx : 0 ≤ x) :
    R (-(x : ℂ)) = (Real.sqrt x : ℂ) * I := by
  symm
  apply (root_eq_iff ?_).2
  · right; simp [Real.sqrt_nonneg]
  · rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt hx]; ring

private theorem left_excludes {v : ℂ} (h : v.re < 0) : ¬ RootSide v := by
  rintro (hr | ⟨hr, _⟩) <;> linarith

theorem secRoot_minus_two : ¬ RootSide (secRoot (-2)) := by
  rw [secRoot, show 1 - (-2 : ℂ)⁻¹ ^ 2 = ((3 / 4 : ℝ) : ℂ) by norm_num,
    root_real (by norm_num)]
  apply left_excludes
  simpa [mul_re] using mul_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0)
    (Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4))

#assert_trust kernel secRoot_minus_two

theorem neg_secRoot_two : ¬ RootSide (-(secRoot 2)) := by
  convert secRoot_minus_two using 2
  norm_num [secRoot]

#assert_trust kernel neg_secRoot_two

theorem cschRoot_minus_two : ¬ RootSide (cschRoot (-2)) := by
  rw [cschRoot, show (-2 : ℂ)⁻¹ ^ 2 + 1 = ((5 / 4 : ℝ) : ℂ) by norm_num,
    root_real (by norm_num)]
  apply left_excludes
  simpa [mul_re] using mul_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0)
    (Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 4))

#assert_trust kernel cschRoot_minus_two

theorem cotRoot_minus_two : ¬ RootSide (cotRoot (-2)) := by
  simpa only [cotRoot, cschRoot, add_comm (1 : ℂ)] using cschRoot_minus_two

#assert_trust kernel cotRoot_minus_two

theorem sechRoot_minus_two : ¬ RootSide (sechRoot (-2)) := by
  rw [sechRoot, acoshRoot,
    show (-2 : ℂ)⁻¹ + 1 = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show (-2 : ℂ)⁻¹ - 1 = -((3 / 2 : ℝ) : ℂ) by norm_num,
    root_real (by norm_num), root_real_neg (by norm_num)]
  simp [RootSide, mul_re, mul_im]

#assert_trust kernel sechRoot_minus_two

private theorem root_upper {z : ℂ} (hz : 0 < z.im) : 0 < (R z).re ∧ 0 < (R z).im := by
  have h := congrArg Complex.im (root_sq z)
  simp only [sq, mul_im] at h
  rcases root_side z with hr | ⟨hr, _⟩
  · exact ⟨hr, by by_contra! hn; nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le hn]⟩
  · rw [hr] at h; linarith

theorem acoshRoot_left : ¬ RootSide (acoshRoot (-2 + I)) := by
  let z : ℂ := -2 + I
  have a := root_upper (z := z + 1) (by simp [z])
  have b := root_upper (z := z - 1) (by simp [z])
  have him : 0 < (acoshRoot z).im := by
    rw [acoshRoot, mul_im]; exact add_pos (mul_pos a.1 b.2) (mul_pos a.2 b.1)
  have he := congrArg Complex.im (acoshRoot_sq z)
  change (acoshRoot z ^ 2).im = (z ^ 2 - 1).im at he
  have himsq : (z ^ 2 - 1).im = -4 := by norm_num [z, sq, mul_im]
  rw [himsq, sq, mul_im] at he
  change ¬ RootSide (acoshRoot z)
  rintro (h | ⟨h, _⟩)
  · nlinarith [mul_pos h him]
  · rw [h] at he; norm_num at he

#assert_trust kernel acoshRoot_left


/-- Reduce an outer function to its two coordinates and clear the regular denominators. -/
macro "fricas_coordinates " t:tactic : tactic =>
  `(tactic| ($t; all_goals first | rfl | (field_simp <;> ring)))

theorem numerator_div_inj {z a b : ℂ} (hz : z ≠ 0) : z / a = z / b ↔ a = b := by
  simp [div_eq_mul_inv, hz]

#assert_trust kernel numerator_div_inj

theorem neg_inv_agrees {a b : ℂ} : a⁻¹ = -b⁻¹ ↔ -a = b := by
  rw [← inv_neg, inv_inj, neg_eq_iff_eq_neg]

#assert_trust kernel neg_inv_agrees

theorem neg_agrees {a b : ℂ} : a = -b ↔ -a = b := neg_eq_iff_eq_neg.symm

#assert_trust kernel neg_agrees

/-- The logarithmic guard is exactly the usual open complement of the arctangent cuts. -/
theorem atanOpen_iff (z : ℂ) :
    AtanOpen z ↔ z.re ≠ 0 ∨ (-1 < z.im ∧ z.im < 1) := by
  let d := normSq (1 - z * I)
  have him : ((1 + z * I) / (1 - z * I)).im = 2 * z.re / d := by
    simp [d, div_eq_mul_inv, mul_im, inv_im, inv_re]
    ring
  have hre : ((1 + z * I) / (1 - z * I)).re = (1 - z.im ^ 2 - z.re ^ 2) / d := by
    simp [d, div_eq_mul_inv, mul_re, inv_im, inv_re]
    ring
  rw [AtanOpen, mem_slitPlane_iff, hre, him]
  have dn : 0 ≤ d := normSq_nonneg _
  by_cases h : z.re = 0
  · simp only [h, ne_eq, not_true_eq_false, false_or, mul_zero, zero_div, or_false,
      zero_pow (by decide : 2 ≠ 0), sub_zero]
    constructor
    · intro hp
      have := (div_pos_iff.mp hp).resolve_right (by intro he; linarith [he.2])
      constructor <;> nlinarith [this.1, sq_nonneg (z.im + 1), sq_nonneg (z.im - 1)]
    · rintro ⟨hl, hu⟩
      apply div_pos (by nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1 + z.im by linarith)])
      apply normSq_pos.mpr
      intro he
      have := congrArg Complex.re he
      simp at this
      linarith
  · have hd : d ≠ 0 := (normSq_pos.mpr (by
        intro he
        have := congrArg Complex.im he
        simp at this
        contradiction) : 0 < d).ne'
    simp [h, hd]

#assert_trust kernel atanOpen_iff

theorem wrong_side_ne_zero {v : ℂ} (h : ¬ RootSide v) : v ≠ 0 := by
  rintro rfl
  exact h (Or.inr ⟨rfl, le_rfl⟩)

#assert_trust kernel wrong_side_ne_zero

end CasAudit.FriCAS
