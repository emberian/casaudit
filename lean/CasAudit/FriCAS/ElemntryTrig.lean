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

end CasAudit.FriCAS
