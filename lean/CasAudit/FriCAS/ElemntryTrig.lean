import CasAudit.FriCAS.Principal

/-! # FriCAS trigonometric composition rules

The first equality in a conditional rule gives its corrected formula.
The equivalence tests the original source expression on its defined domain.
-/

set_option leancert.trust "kernel"

namespace CasAudit.FriCAS
open Complex

theorem sin_asin (z : ℂ) :
    sin (principalArcsin z) = z := by
  exact (asin_pair z).1

#assert_trust kernel sin_asin

theorem sin_acos (z : ℂ) :
    sin (principalArccos z) = R (1 - z ^ 2) := by
  exact (acos_pair z).1

#assert_trust kernel sin_acos

theorem sin_atan (z : ℂ) (hd : AtanOpen z) :
    sin (arctan z) = z / (R (1 + z ^ 2)) := by
  exact (atan_pair z hd).1

#assert_trust kernel sin_atan

theorem sin_acot (z : ℂ) (hd : AtanOpen z) :
    sin (fricasArccot z) = (R (1 + z ^ 2))⁻¹ := by
  exact (fricasAcot_pair z hd).1

#assert_trust kernel sin_acot

theorem sin_acot_dlmf (z : ℂ) (hz : z ≠ 0) (hd : AtanOpen z⁻¹) :
    sin (principalArccot z) = (cotRoot z)⁻¹ ∧
    (sin (principalArccot z) = (R (1 + z ^ 2))⁻¹ ↔ RootSide (cotRoot z)) := by
  have value : sin (principalArccot z) = (cotRoot z)⁻¹ := by
    fricas_coordinates simp only [principalArccot, (atan_pair z⁻¹ hd).1, cotRoot]
  refine ⟨value, ?_⟩
  rw [value]
  exact (inv_inj).trans (root_eq_iff (cotRoot_sq z hz))

#assert_trust kernel sin_acot_dlmf

theorem sin_acot_dlmf_witness :
    sin (principalArccot (-2 : ℂ)) ≠ (R (1 + (-2 : ℂ) ^ 2))⁻¹ := by
  exact fun h => cotRoot_minus_two ((sin_acot_dlmf (-2 : ℂ) (by norm_num) (by rw [atanOpen_iff]; norm_num)).2.mp h)

#assert_trust kernel sin_acot_dlmf_witness

theorem sin_asec (z : ℂ) (hz : z ≠ 0) :
    sin (principalArcsec z) = (secRoot z) / z ∧
    (sin (principalArcsec z) = (R (z ^ 2 - 1)) / z ↔ RootSide (secRoot z)) := by
  have value : sin (principalArcsec z) = (secRoot z) / z := by
    fricas_coordinates simp only [principalArcsec, (acos_pair z⁻¹).1, secRoot]
  refine ⟨value, ?_⟩
  rw [value]
  exact (div_left_inj' hz).trans (root_eq_iff (secRoot_sq z hz))

#assert_trust kernel sin_asec

theorem sin_asec_witness :
    sin (principalArcsec (-2 : ℂ)) ≠ (R ((-2 : ℂ) ^ 2 - 1)) / (-2 : ℂ) := by
  exact fun h => secRoot_minus_two ((sin_asec (-2 : ℂ) (by norm_num)).2.mp h)

#assert_trust kernel sin_asec_witness

theorem sin_acsc (z : ℂ) (_hz : z ≠ 0) :
    sin (principalArccsc z) = z⁻¹ := by
  exact (asin_pair z⁻¹).1

#assert_trust kernel sin_acsc

theorem cos_asin (z : ℂ) :
    cos (principalArcsin z) = R (1 - z ^ 2) := by
  exact (asin_pair z).2

#assert_trust kernel cos_asin

theorem cos_acos (z : ℂ) :
    cos (principalArccos z) = z := by
  exact (acos_pair z).2

#assert_trust kernel cos_acos

theorem cos_atan (z : ℂ) (hd : AtanOpen z) :
    cos (arctan z) = (R (1 + z ^ 2))⁻¹ := by
  exact (atan_pair z hd).2

#assert_trust kernel cos_atan

theorem cos_acot (z : ℂ) (hd : AtanOpen z) :
    cos (fricasArccot z) = z / (R (1 + z ^ 2)) := by
  exact (fricasAcot_pair z hd).2

#assert_trust kernel cos_acot

theorem cos_acot_dlmf (z : ℂ) (hz : z ≠ 0) (hd : AtanOpen z⁻¹) :
    cos (principalArccot z) = z / (cotRoot z) ∧
    (cos (principalArccot z) = z / (R (1 + z ^ 2)) ↔ RootSide (cotRoot z)) := by
  have value : cos (principalArccot z) = z / (cotRoot z) := by
    fricas_coordinates simp only [principalArccot, (atan_pair z⁻¹ hd).2, cotRoot]
  refine ⟨value, ?_⟩
  rw [value]
  exact (numerator_div_inj hz).trans (root_eq_iff (cotRoot_sq z hz))

#assert_trust kernel cos_acot_dlmf

theorem cos_acot_dlmf_witness :
    cos (principalArccot (-2 : ℂ)) ≠ (-2 : ℂ) / (R (1 + (-2 : ℂ) ^ 2)) := by
  exact fun h => cotRoot_minus_two ((cos_acot_dlmf (-2 : ℂ) (by norm_num) (by rw [atanOpen_iff]; norm_num)).2.mp h)

#assert_trust kernel cos_acot_dlmf_witness

theorem cos_asec (z : ℂ) (_hz : z ≠ 0) :
    cos (principalArcsec z) = z⁻¹ := by
  exact (acos_pair z⁻¹).2

#assert_trust kernel cos_asec

theorem cos_acsc (z : ℂ) (hz : z ≠ 0) :
    cos (principalArccsc z) = (secRoot z) / z ∧
    (cos (principalArccsc z) = (R (z ^ 2 - 1)) / z ↔ RootSide (secRoot z)) := by
  have value : cos (principalArccsc z) = (secRoot z) / z := by
    fricas_coordinates simp only [principalArccsc, (asin_pair z⁻¹).2, secRoot]
  refine ⟨value, ?_⟩
  rw [value]
  exact (div_left_inj' hz).trans (root_eq_iff (secRoot_sq z hz))

#assert_trust kernel cos_acsc

theorem cos_acsc_witness :
    cos (principalArccsc (-2 : ℂ)) ≠ (R ((-2 : ℂ) ^ 2 - 1)) / (-2 : ℂ) := by
  exact fun h => secRoot_minus_two ((cos_acsc (-2 : ℂ) (by norm_num)).2.mp h)

#assert_trust kernel cos_acsc_witness

theorem tan_asin (z : ℂ) (_hk : R (1 - z ^ 2) ≠ 0) :
    tan (principalArcsin z) = z / (R (1 - z ^ 2)) := by
  fricas_coordinates simp only [Complex.tan, (asin_pair z).1, (asin_pair z).2]

#assert_trust kernel tan_asin

theorem tan_acos (z : ℂ) (_hz : z ≠ 0) :
    tan (principalArccos z) = (R (1 - z ^ 2)) / z := by
  fricas_coordinates simp only [Complex.tan, (acos_pair z).1, (acos_pair z).2]

#assert_trust kernel tan_acos

theorem tan_atan (z : ℂ) (hd : AtanOpen z) :
    tan (arctan z) = z := by
  have hn := atan_root_ne z hd
  fricas_coordinates simp only [Complex.tan, (atan_pair z hd).1, (atan_pair z hd).2]

#assert_trust kernel tan_atan

theorem tan_acot (z : ℂ) (_hz : z ≠ 0) (hd : AtanOpen z) :
    tan (fricasArccot z) = z⁻¹ := by
  have hn := atan_root_ne z hd
  fricas_coordinates simp only [Complex.tan, (fricasAcot_pair z hd).1, (fricasAcot_pair z hd).2]

#assert_trust kernel tan_acot

theorem tan_acot_dlmf (z : ℂ) (_hz : z ≠ 0) (hd : AtanOpen z⁻¹) :
    tan (principalArccot z) = z⁻¹ := by
  exact tan_atan z⁻¹ hd

#assert_trust kernel tan_acot_dlmf

theorem tan_asec (z : ℂ) (hz : z ≠ 0) :
    tan (principalArcsec z) = secRoot z ∧
    (tan (principalArcsec z) = R (z ^ 2 - 1) ↔ RootSide (secRoot z)) := by
  have value : tan (principalArcsec z) = secRoot z := by
    fricas_coordinates simp only [principalArcsec, Complex.tan, (acos_pair z⁻¹).1, (acos_pair z⁻¹).2, secRoot]
  refine ⟨value, ?_⟩
  rw [value]
  exact root_eq_iff (secRoot_sq z hz)

#assert_trust kernel tan_asec

theorem tan_asec_witness :
    tan (principalArcsec (-2 : ℂ)) ≠ R ((-2 : ℂ) ^ 2 - 1) := by
  exact fun h => secRoot_minus_two ((tan_asec (-2 : ℂ) (by norm_num)).2.mp h)

#assert_trust kernel tan_asec_witness

theorem tan_acsc (z : ℂ) (hz : z ≠ 0) (_hk : secRoot z ≠ 0) :
    tan (principalArccsc z) = (secRoot z)⁻¹ ∧
    (tan (principalArccsc z) = (R (z ^ 2 - 1))⁻¹ ↔ RootSide (secRoot z)) := by
  have value : tan (principalArccsc z) = (secRoot z)⁻¹ := by
    fricas_coordinates simp only [principalArccsc, Complex.tan, (asin_pair z⁻¹).1, (asin_pair z⁻¹).2, secRoot]
  refine ⟨value, ?_⟩
  rw [value]
  exact (inv_inj).trans (root_eq_iff (secRoot_sq z hz))

#assert_trust kernel tan_acsc

theorem tan_acsc_witness :
    tan (principalArccsc (-2 : ℂ)) ≠ (R ((-2 : ℂ) ^ 2 - 1))⁻¹ := by
  exact fun h => secRoot_minus_two ((tan_acsc (-2 : ℂ) (by norm_num) (wrong_side_ne_zero secRoot_minus_two)).2.mp h)

#assert_trust kernel tan_acsc_witness

theorem cot_asin (z : ℂ) (_hz : z ≠ 0) :
    cos (principalArcsin z) / sin (principalArcsin z) = (R (1 - z ^ 2)) / z := by
  fricas_coordinates simp only [(asin_pair z).1, (asin_pair z).2]

#assert_trust kernel cot_asin

theorem cot_acos (z : ℂ) (_hk : R (1 - z ^ 2) ≠ 0) :
    cos (principalArccos z) / sin (principalArccos z) = z / (R (1 - z ^ 2)) := by
  fricas_coordinates simp only [(acos_pair z).1, (acos_pair z).2]

#assert_trust kernel cot_acos

theorem cot_atan (z : ℂ) (_hz : z ≠ 0) (hd : AtanOpen z) :
    cos (arctan z) / sin (arctan z) = z⁻¹ := by
  have hn := atan_root_ne z hd
  fricas_coordinates simp only [(atan_pair z hd).1, (atan_pair z hd).2]

#assert_trust kernel cot_atan

theorem cot_acot (z : ℂ) (hd : AtanOpen z) :
    cos (fricasArccot z) / sin (fricasArccot z) = z := by
  have hn := atan_root_ne z hd
  fricas_coordinates simp only [(fricasAcot_pair z hd).1, (fricasAcot_pair z hd).2]

#assert_trust kernel cot_acot

theorem cot_acot_dlmf (z : ℂ) (hz : z ≠ 0) (hd : AtanOpen z⁻¹) :
    cos (principalArccot z) / sin (principalArccot z) = z := by
  simpa only [inv_inv] using cot_atan z⁻¹ (inv_ne_zero hz) hd

#assert_trust kernel cot_acot_dlmf

theorem cot_asec (z : ℂ) (hz : z ≠ 0) (_hk : secRoot z ≠ 0) :
    cos (principalArcsec z) / sin (principalArcsec z) = (secRoot z)⁻¹ ∧
    (cos (principalArcsec z) / sin (principalArcsec z) = (R (z ^ 2 - 1))⁻¹ ↔ RootSide (secRoot z)) := by
  have value : cos (principalArcsec z) / sin (principalArcsec z) = (secRoot z)⁻¹ := by
    fricas_coordinates simp only [principalArcsec, (acos_pair z⁻¹).1, (acos_pair z⁻¹).2, secRoot]
  refine ⟨value, ?_⟩
  rw [value]
  exact (inv_inj).trans (root_eq_iff (secRoot_sq z hz))

#assert_trust kernel cot_asec

theorem cot_asec_witness :
    cos (principalArcsec (-2 : ℂ)) / sin (principalArcsec (-2 : ℂ)) ≠ (R ((-2 : ℂ) ^ 2 - 1))⁻¹ := by
  exact fun h => secRoot_minus_two ((cot_asec (-2 : ℂ) (by norm_num) (wrong_side_ne_zero secRoot_minus_two)).2.mp h)

#assert_trust kernel cot_asec_witness

theorem cot_acsc (z : ℂ) (hz : z ≠ 0) :
    cos (principalArccsc z) / sin (principalArccsc z) = secRoot z ∧
    (cos (principalArccsc z) / sin (principalArccsc z) = R (z ^ 2 - 1) ↔ RootSide (secRoot z)) := by
  have value : cos (principalArccsc z) / sin (principalArccsc z) = secRoot z := by
    fricas_coordinates simp only [principalArccsc, (asin_pair z⁻¹).1, (asin_pair z⁻¹).2, secRoot]
  refine ⟨value, ?_⟩
  rw [value]
  exact root_eq_iff (secRoot_sq z hz)

#assert_trust kernel cot_acsc

theorem cot_acsc_witness :
    cos (principalArccsc (-2 : ℂ)) / sin (principalArccsc (-2 : ℂ)) ≠ R ((-2 : ℂ) ^ 2 - 1) := by
  exact fun h => secRoot_minus_two ((cot_acsc (-2 : ℂ) (by norm_num)).2.mp h)

#assert_trust kernel cot_acsc_witness

theorem sec_asin (z : ℂ) (_hk : R (1 - z ^ 2) ≠ 0) :
    (cos (principalArcsin z))⁻¹ = (R (1 - z ^ 2))⁻¹ := by
  exact congrArg Inv.inv (asin_pair z).2

#assert_trust kernel sec_asin

theorem sec_acos (z : ℂ) (_hz : z ≠ 0) :
    (cos (principalArccos z))⁻¹ = z⁻¹ := by
  exact congrArg Inv.inv (acos_pair z).2

#assert_trust kernel sec_acos

theorem sec_atan (z : ℂ) (hd : AtanOpen z) :
    (cos (arctan z))⁻¹ = R (1 + z ^ 2) := by
  simpa only [inv_inv] using congrArg Inv.inv (atan_pair z hd).2

#assert_trust kernel sec_atan

theorem sec_acot (z : ℂ) (_hz : z ≠ 0) (hd : AtanOpen z) :
    (cos (fricasArccot z))⁻¹ = (R (1 + z ^ 2)) / z := by
  simpa only [inv_div] using congrArg Inv.inv (fricasAcot_pair z hd).2

#assert_trust kernel sec_acot

theorem sec_acot_dlmf (z : ℂ) (hz : z ≠ 0) (hd : AtanOpen z⁻¹) :
    (cos (principalArccot z))⁻¹ = (cotRoot z) / z ∧
    ((cos (principalArccot z))⁻¹ = (R (1 + z ^ 2)) / z ↔ RootSide (cotRoot z)) := by
  have value : (cos (principalArccot z))⁻¹ = (cotRoot z) / z := by
    rw [principalArccot, cotRoot, (atan_pair z⁻¹ hd).2, inv_inv, mul_div_cancel_left₀ _ hz]
  refine ⟨value, ?_⟩
  rw [value]
  exact (div_left_inj' hz).trans (root_eq_iff (cotRoot_sq z hz))

#assert_trust kernel sec_acot_dlmf

theorem sec_acot_dlmf_witness :
    (cos (principalArccot (-2 : ℂ)))⁻¹ ≠ (R (1 + (-2 : ℂ) ^ 2)) / (-2 : ℂ) := by
  exact fun h => cotRoot_minus_two ((sec_acot_dlmf (-2 : ℂ) (by norm_num) (by rw [atanOpen_iff]; norm_num)).2.mp h)

#assert_trust kernel sec_acot_dlmf_witness

theorem sec_asec (z : ℂ) (_hz : z ≠ 0) :
    (cos (principalArcsec z))⁻¹ = z := by
  simpa only [inv_inv] using congrArg Inv.inv (acos_pair z⁻¹).2

#assert_trust kernel sec_asec

theorem sec_acsc (z : ℂ) (hz : z ≠ 0) (_hk : secRoot z ≠ 0) :
    (cos (principalArccsc z))⁻¹ = z / (secRoot z) ∧
    ((cos (principalArccsc z))⁻¹ = z / (R (z ^ 2 - 1)) ↔ RootSide (secRoot z)) := by
  have value : (cos (principalArccsc z))⁻¹ = z / (secRoot z) := by
    rw [principalArccsc, secRoot, (asin_pair z⁻¹).2, ← div_div, div_self hz, one_div]
  refine ⟨value, ?_⟩
  rw [value]
  exact (numerator_div_inj hz).trans (root_eq_iff (secRoot_sq z hz))

#assert_trust kernel sec_acsc

theorem sec_acsc_witness :
    (cos (principalArccsc (-2 : ℂ)))⁻¹ ≠ (-2 : ℂ) / (R ((-2 : ℂ) ^ 2 - 1)) := by
  exact fun h => secRoot_minus_two ((sec_acsc (-2 : ℂ) (by norm_num) (wrong_side_ne_zero secRoot_minus_two)).2.mp h)

#assert_trust kernel sec_acsc_witness

theorem csc_asin (z : ℂ) (_hz : z ≠ 0) :
    (sin (principalArcsin z))⁻¹ = z⁻¹ := by
  exact congrArg Inv.inv (asin_pair z).1

#assert_trust kernel csc_asin

theorem csc_acos (z : ℂ) (_hk : R (1 - z ^ 2) ≠ 0) :
    (sin (principalArccos z))⁻¹ = (R (1 - z ^ 2))⁻¹ := by
  exact congrArg Inv.inv (acos_pair z).1

#assert_trust kernel csc_acos

theorem csc_atan (z : ℂ) (_hz : z ≠ 0) (hd : AtanOpen z) :
    (sin (arctan z))⁻¹ = (R (1 + z ^ 2)) / z := by
  simpa only [inv_div] using congrArg Inv.inv (atan_pair z hd).1

#assert_trust kernel csc_atan

theorem csc_acot (z : ℂ) (hd : AtanOpen z) :
    (sin (fricasArccot z))⁻¹ = R (1 + z ^ 2) := by
  simpa only [inv_inv] using congrArg Inv.inv (fricasAcot_pair z hd).1

#assert_trust kernel csc_acot

theorem csc_acot_dlmf (z : ℂ) (hz : z ≠ 0) (hd : AtanOpen z⁻¹) :
    (sin (principalArccot z))⁻¹ = cotRoot z ∧
    ((sin (principalArccot z))⁻¹ = R (1 + z ^ 2) ↔ RootSide (cotRoot z)) := by
  have value : (sin (principalArccot z))⁻¹ = cotRoot z := by
    rw [principalArccot, cotRoot, (atan_pair z⁻¹ hd).1, inv_div, div_inv_eq_mul, mul_comm]
  refine ⟨value, ?_⟩
  rw [value]
  exact root_eq_iff (cotRoot_sq z hz)

#assert_trust kernel csc_acot_dlmf

theorem csc_acot_dlmf_witness :
    (sin (principalArccot (-2 : ℂ)))⁻¹ ≠ R (1 + (-2 : ℂ) ^ 2) := by
  exact fun h => cotRoot_minus_two ((csc_acot_dlmf (-2 : ℂ) (by norm_num) (by rw [atanOpen_iff]; norm_num)).2.mp h)

#assert_trust kernel csc_acot_dlmf_witness

theorem csc_asec (z : ℂ) (hz : z ≠ 0) (_hk : secRoot z ≠ 0) :
    (sin (principalArcsec z))⁻¹ = z / (secRoot z) ∧
    ((sin (principalArcsec z))⁻¹ = z / (R (z ^ 2 - 1)) ↔ RootSide (secRoot z)) := by
  have value : (sin (principalArcsec z))⁻¹ = z / (secRoot z) := by
    rw [principalArcsec, secRoot, (acos_pair z⁻¹).1, ← div_div, div_self hz, one_div]
  refine ⟨value, ?_⟩
  rw [value]
  exact (numerator_div_inj hz).trans (root_eq_iff (secRoot_sq z hz))

#assert_trust kernel csc_asec

theorem csc_asec_witness :
    (sin (principalArcsec (-2 : ℂ)))⁻¹ ≠ (-2 : ℂ) / (R ((-2 : ℂ) ^ 2 - 1)) := by
  exact fun h => secRoot_minus_two ((csc_asec (-2 : ℂ) (by norm_num) (wrong_side_ne_zero secRoot_minus_two)).2.mp h)

#assert_trust kernel csc_asec_witness

theorem csc_acsc (z : ℂ) (_hz : z ≠ 0) :
    (sin (principalArccsc z))⁻¹ = z := by
  simpa only [inv_inv] using congrArg Inv.inv (asin_pair z⁻¹).1

#assert_trust kernel csc_acsc

end CasAudit.FriCAS
