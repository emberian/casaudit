import CasAudit.FriCAS.Principal

/-! # FriCAS hyperbolic composition rules

The first equality in a conditional rule gives its corrected formula.
The equivalence tests the original source expression on its defined domain.
-/

set_option leancert.trust "kernel"

namespace CasAudit.FriCAS
open Complex

theorem sinh_asinh (z : ℂ) :
    sinh (principalArsinh z) = z := by
  exact (asinh_pair z).1

#assert_trust kernel sinh_asinh

theorem sinh_acosh (z : ℂ) :
    sinh (principalArcosh z) = acoshRoot z ∧
    (sinh (principalArcosh z) = R (z ^ 2 - 1) ↔ RootSide (acoshRoot z)) := by
  have value : sinh (principalArcosh z) = acoshRoot z := by
    fricas_coordinates simp only [(acosh_pair z).1]
  refine ⟨value, ?_⟩
  rw [value]
  exact root_eq_iff (acoshRoot_sq z)

#assert_trust kernel sinh_acosh

theorem sinh_acosh_witness :
    sinh (principalArcosh (-2 + I)) ≠ R ((-2 + I) ^ 2 - 1) := by
  exact fun h => acoshRoot_left ((sinh_acosh (-2 + I)).2.mp h)

#assert_trust kernel sinh_acosh_witness

theorem sinh_atanh (z : ℂ) (hp : 1 + z ≠ 0) (hm : 1 - z ≠ 0) :
    sinh (principalArtanh z) = z / (R (1 - z ^ 2)) := by
  exact (atanh_pair z hp hm).1

#assert_trust kernel sinh_atanh

theorem sinh_acoth (z : ℂ) (hz : z ≠ 0) (hp : 1 + z⁻¹ ≠ 0) (hm : 1 - z⁻¹ ≠ 0) :
    sinh (principalArcoth z) = (secRoot z)⁻¹ ∧
    (sinh (principalArcoth z) = -(R (z ^ 2 - 1))⁻¹ ↔ RootSide (-secRoot z)) := by
  have value : sinh (principalArcoth z) = (secRoot z)⁻¹ := by
    fricas_coordinates simp only [principalArcoth, (atanh_pair z⁻¹ hp hm).1, secRoot]
  refine ⟨value, ?_⟩
  rw [value]
  exact (neg_inv_agrees).trans (root_eq_iff (v := -(secRoot z)) (by simpa only [neg_sq] using secRoot_sq z hz))

#assert_trust kernel sinh_acoth

theorem sinh_acoth_witness :
    sinh (principalArcoth (2 : ℂ)) ≠ -(R ((2 : ℂ) ^ 2 - 1))⁻¹ := by
  exact fun h => neg_secRoot_two ((sinh_acoth (2 : ℂ) (by norm_num) (by norm_num) (by norm_num)).2.mp h)

#assert_trust kernel sinh_acoth_witness

theorem sinh_asech (z : ℂ) (hz : z ≠ 0) :
    sinh (principalArsech z) = (sechRoot z) / z ∧
    (sinh (principalArsech z) = (R (1 - z ^ 2)) / z ↔ RootSide (sechRoot z)) := by
  have value : sinh (principalArsech z) = (sechRoot z) / z := by
    fricas_coordinates simp only [principalArsech, (acosh_pair z⁻¹).1, sechRoot]
  refine ⟨value, ?_⟩
  rw [value]
  exact (div_left_inj' hz).trans (root_eq_iff (sechRoot_sq z hz))

#assert_trust kernel sinh_asech

theorem sinh_asech_witness :
    sinh (principalArsech (-2 : ℂ)) ≠ (R (1 - (-2 : ℂ) ^ 2)) / (-2 : ℂ) := by
  exact fun h => sechRoot_minus_two ((sinh_asech (-2 : ℂ) (by norm_num)).2.mp h)

#assert_trust kernel sinh_asech_witness

theorem sinh_acsch (z : ℂ) (_hz : z ≠ 0) :
    sinh (principalArcsch z) = z⁻¹ := by
  exact (asinh_pair z⁻¹).1

#assert_trust kernel sinh_acsch

theorem cosh_asinh (z : ℂ) :
    cosh (principalArsinh z) = R (z ^ 2 + 1) := by
  exact (asinh_pair z).2

#assert_trust kernel cosh_asinh

theorem cosh_acosh (z : ℂ) :
    cosh (principalArcosh z) = z := by
  exact (acosh_pair z).2

#assert_trust kernel cosh_acosh

theorem cosh_atanh (z : ℂ) (hp : 1 + z ≠ 0) (hm : 1 - z ≠ 0) :
    cosh (principalArtanh z) = (R (1 - z ^ 2))⁻¹ := by
  exact (atanh_pair z hp hm).2

#assert_trust kernel cosh_atanh

theorem cosh_acoth (z : ℂ) (hz : z ≠ 0) (hp : 1 + z⁻¹ ≠ 0) (hm : 1 - z⁻¹ ≠ 0) :
    cosh (principalArcoth z) = z / (secRoot z) ∧
    (cosh (principalArcoth z) = z / (R (z ^ 2 - 1)) ↔ RootSide (secRoot z)) := by
  have value : cosh (principalArcoth z) = z / (secRoot z) := by
    fricas_coordinates simp only [principalArcoth, (atanh_pair z⁻¹ hp hm).2, secRoot]
  refine ⟨value, ?_⟩
  rw [value]
  exact (numerator_div_inj hz).trans (root_eq_iff (secRoot_sq z hz))

#assert_trust kernel cosh_acoth

theorem cosh_acoth_witness :
    cosh (principalArcoth (-2 : ℂ)) ≠ (-2 : ℂ) / (R ((-2 : ℂ) ^ 2 - 1)) := by
  exact fun h => secRoot_minus_two ((cosh_acoth (-2 : ℂ) (by norm_num) (by norm_num) (by norm_num)).2.mp h)

#assert_trust kernel cosh_acoth_witness

theorem cosh_asech (z : ℂ) (_hz : z ≠ 0) :
    cosh (principalArsech z) = z⁻¹ := by
  exact (acosh_pair z⁻¹).2

#assert_trust kernel cosh_asech

theorem cosh_acsch (z : ℂ) (hz : z ≠ 0) :
    cosh (principalArcsch z) = (cschRoot z) / z ∧
    (cosh (principalArcsch z) = (R (z ^ 2 + 1)) / z ↔ RootSide (cschRoot z)) := by
  have value : cosh (principalArcsch z) = (cschRoot z) / z := by
    fricas_coordinates simp only [principalArcsch, (asinh_pair z⁻¹).2, cschRoot]
  refine ⟨value, ?_⟩
  rw [value]
  exact (div_left_inj' hz).trans (root_eq_iff (cschRoot_sq z hz))

#assert_trust kernel cosh_acsch

theorem cosh_acsch_witness :
    cosh (principalArcsch (-2 : ℂ)) ≠ (R ((-2 : ℂ) ^ 2 + 1)) / (-2 : ℂ) := by
  exact fun h => cschRoot_minus_two ((cosh_acsch (-2 : ℂ) (by norm_num)).2.mp h)

#assert_trust kernel cosh_acsch_witness

end CasAudit.FriCAS
