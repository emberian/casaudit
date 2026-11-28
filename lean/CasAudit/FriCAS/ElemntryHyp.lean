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

theorem tanh_asinh (z : ℂ) (_hk : R (z ^ 2 + 1) ≠ 0) :
    tanh (principalArsinh z) = z / (R (z ^ 2 + 1)) := by
  fricas_coordinates simp only [Complex.tanh, (asinh_pair z).1, (asinh_pair z).2]

#assert_trust kernel tanh_asinh

theorem tanh_acosh (z : ℂ) (hz : z ≠ 0) :
    tanh (principalArcosh z) = (acoshRoot z) / z ∧
    (tanh (principalArcosh z) = (R (z ^ 2 - 1)) / z ↔ RootSide (acoshRoot z)) := by
  have value : tanh (principalArcosh z) = (acoshRoot z) / z := by
    fricas_coordinates simp only [Complex.tanh, (acosh_pair z).1, (acosh_pair z).2]
  refine ⟨value, ?_⟩
  rw [value]
  exact (div_left_inj' hz).trans (root_eq_iff (acoshRoot_sq z))

#assert_trust kernel tanh_acosh

theorem tanh_acosh_witness :
    tanh (principalArcosh (-2 + I)) ≠ (R ((-2 + I) ^ 2 - 1)) / (-2 + I) := by
  exact fun h => acoshRoot_left ((tanh_acosh (-2 + I) (by intro he; have := congrArg Complex.im he; norm_num at this)).2.mp h)

#assert_trust kernel tanh_acosh_witness

theorem tanh_atanh (z : ℂ) (hp : 1 + z ≠ 0) (hm : 1 - z ≠ 0) :
    tanh (principalArtanh z) = z := by
  have hn := atanh_root_ne z hp hm
  fricas_coordinates simp only [Complex.tanh, (atanh_pair z hp hm).1, (atanh_pair z hp hm).2]

#assert_trust kernel tanh_atanh

theorem tanh_acoth (z : ℂ) (_hz : z ≠ 0) (hp : 1 + z⁻¹ ≠ 0) (hm : 1 - z⁻¹ ≠ 0) :
    tanh (principalArcoth z) = z⁻¹ := by
  exact tanh_atanh z⁻¹ hp hm

#assert_trust kernel tanh_acoth

theorem tanh_asech (z : ℂ) (hz : z ≠ 0) :
    tanh (principalArsech z) = sechRoot z ∧
    (tanh (principalArsech z) = R (1 - z ^ 2) ↔ RootSide (sechRoot z)) := by
  have value : tanh (principalArsech z) = sechRoot z := by
    fricas_coordinates simp only [principalArsech, Complex.tanh, (acosh_pair z⁻¹).1, (acosh_pair z⁻¹).2, sechRoot]
  refine ⟨value, ?_⟩
  rw [value]
  exact root_eq_iff (sechRoot_sq z hz)

#assert_trust kernel tanh_asech

theorem tanh_asech_witness :
    tanh (principalArsech (-2 : ℂ)) ≠ R (1 - (-2 : ℂ) ^ 2) := by
  exact fun h => sechRoot_minus_two ((tanh_asech (-2 : ℂ) (by norm_num)).2.mp h)

#assert_trust kernel tanh_asech_witness

theorem tanh_acsch (z : ℂ) (hz : z ≠ 0) (_hk : cschRoot z ≠ 0) :
    tanh (principalArcsch z) = (cschRoot z)⁻¹ ∧
    (tanh (principalArcsch z) = (R (z ^ 2 + 1))⁻¹ ↔ RootSide (cschRoot z)) := by
  have value : tanh (principalArcsch z) = (cschRoot z)⁻¹ := by
    fricas_coordinates simp only [principalArcsch, Complex.tanh, (asinh_pair z⁻¹).1, (asinh_pair z⁻¹).2, cschRoot]
  refine ⟨value, ?_⟩
  rw [value]
  exact (inv_inj).trans (root_eq_iff (cschRoot_sq z hz))

#assert_trust kernel tanh_acsch

theorem tanh_acsch_witness :
    tanh (principalArcsch (-2 : ℂ)) ≠ (R ((-2 : ℂ) ^ 2 + 1))⁻¹ := by
  exact fun h => cschRoot_minus_two ((tanh_acsch (-2 : ℂ) (by norm_num) (wrong_side_ne_zero cschRoot_minus_two)).2.mp h)

#assert_trust kernel tanh_acsch_witness

theorem coth_asinh (z : ℂ) (_hz : z ≠ 0) :
    cosh (principalArsinh z) / sinh (principalArsinh z) = (R (z ^ 2 + 1)) / z := by
  fricas_coordinates simp only [(asinh_pair z).1, (asinh_pair z).2]

#assert_trust kernel coth_asinh

theorem coth_acosh (z : ℂ) (_hk : acoshRoot z ≠ 0) :
    cosh (principalArcosh z) / sinh (principalArcosh z) = z / (acoshRoot z) ∧
    (cosh (principalArcosh z) / sinh (principalArcosh z) = z / (R (z ^ 2 - 1)) ↔ RootSide (acoshRoot z)) := by
  have value : cosh (principalArcosh z) / sinh (principalArcosh z) = z / (acoshRoot z) := by
    fricas_coordinates simp only [(acosh_pair z).1, (acosh_pair z).2]
  refine ⟨value, ?_⟩
  rw [value]
  by_cases hz : z = 0
  · subst z
    have hs : RootSide (acoshRoot 0) := by simpa [acoshRoot, R] using root_side (-1)
    simp [hs]
  · exact (numerator_div_inj hz).trans (root_eq_iff (acoshRoot_sq z))

#assert_trust kernel coth_acosh

theorem coth_acosh_witness :
    cosh (principalArcosh (-2 + I)) / sinh (principalArcosh (-2 + I)) ≠ (-2 + I) / (R ((-2 + I) ^ 2 - 1)) := by
  exact fun h => acoshRoot_left ((coth_acosh (-2 + I) (wrong_side_ne_zero acoshRoot_left)).2.mp h)

#assert_trust kernel coth_acosh_witness

theorem coth_atanh (z : ℂ) (_hz : z ≠ 0) (hp : 1 + z ≠ 0) (hm : 1 - z ≠ 0) :
    cosh (principalArtanh z) / sinh (principalArtanh z) = z⁻¹ := by
  have hn := atanh_root_ne z hp hm
  fricas_coordinates simp only [(atanh_pair z hp hm).1, (atanh_pair z hp hm).2]

#assert_trust kernel coth_atanh

theorem coth_acoth (z : ℂ) (hz : z ≠ 0) (hp : 1 + z⁻¹ ≠ 0) (hm : 1 - z⁻¹ ≠ 0) :
    cosh (principalArcoth z) / sinh (principalArcoth z) = z := by
  simpa only [inv_inv] using coth_atanh z⁻¹ (inv_ne_zero hz) hp hm

#assert_trust kernel coth_acoth

theorem coth_asech (z : ℂ) (hz : z ≠ 0) (_hk : sechRoot z ≠ 0) :
    cosh (principalArsech z) / sinh (principalArsech z) = (sechRoot z)⁻¹ ∧
    (cosh (principalArsech z) / sinh (principalArsech z) = (R (1 - z ^ 2))⁻¹ ↔ RootSide (sechRoot z)) := by
  have value : cosh (principalArsech z) / sinh (principalArsech z) = (sechRoot z)⁻¹ := by
    fricas_coordinates simp only [principalArsech, (acosh_pair z⁻¹).1, (acosh_pair z⁻¹).2, sechRoot]
  refine ⟨value, ?_⟩
  rw [value]
  exact (inv_inj).trans (root_eq_iff (sechRoot_sq z hz))

#assert_trust kernel coth_asech

theorem coth_asech_witness :
    cosh (principalArsech (-2 : ℂ)) / sinh (principalArsech (-2 : ℂ)) ≠ (R (1 - (-2 : ℂ) ^ 2))⁻¹ := by
  exact fun h => sechRoot_minus_two ((coth_asech (-2 : ℂ) (by norm_num) (wrong_side_ne_zero sechRoot_minus_two)).2.mp h)

#assert_trust kernel coth_asech_witness

theorem coth_acsch (z : ℂ) (hz : z ≠ 0) :
    cosh (principalArcsch z) / sinh (principalArcsch z) = cschRoot z ∧
    (cosh (principalArcsch z) / sinh (principalArcsch z) = R (z ^ 2 + 1) ↔ RootSide (cschRoot z)) := by
  have value : cosh (principalArcsch z) / sinh (principalArcsch z) = cschRoot z := by
    fricas_coordinates simp only [principalArcsch, (asinh_pair z⁻¹).1, (asinh_pair z⁻¹).2, cschRoot]
  refine ⟨value, ?_⟩
  rw [value]
  exact root_eq_iff (cschRoot_sq z hz)

#assert_trust kernel coth_acsch

theorem coth_acsch_witness :
    cosh (principalArcsch (-2 : ℂ)) / sinh (principalArcsch (-2 : ℂ)) ≠ R ((-2 : ℂ) ^ 2 + 1) := by
  exact fun h => cschRoot_minus_two ((coth_acsch (-2 : ℂ) (by norm_num)).2.mp h)

#assert_trust kernel coth_acsch_witness

theorem sech_asinh (z : ℂ) (_hk : R (z ^ 2 + 1) ≠ 0) :
    (cosh (principalArsinh z))⁻¹ = (R (z ^ 2 + 1))⁻¹ := by
  exact congrArg Inv.inv (asinh_pair z).2

#assert_trust kernel sech_asinh

theorem sech_acosh (z : ℂ) (_hz : z ≠ 0) :
    (cosh (principalArcosh z))⁻¹ = z⁻¹ := by
  exact congrArg Inv.inv (acosh_pair z).2

#assert_trust kernel sech_acosh

theorem sech_atanh (z : ℂ) (hp : 1 + z ≠ 0) (hm : 1 - z ≠ 0) :
    (cosh (principalArtanh z))⁻¹ = R (1 - z ^ 2) := by
  simpa only [inv_inv] using congrArg Inv.inv (atanh_pair z hp hm).2

#assert_trust kernel sech_atanh

theorem sech_acoth (z : ℂ) (hz : z ≠ 0) (hp : 1 + z⁻¹ ≠ 0) (hm : 1 - z⁻¹ ≠ 0) :
    (cosh (principalArcoth z))⁻¹ = (secRoot z) / z ∧
    ((cosh (principalArcoth z))⁻¹ = (R (z ^ 2 - 1)) / z ↔ RootSide (secRoot z)) := by
  have value : (cosh (principalArcoth z))⁻¹ = (secRoot z) / z := by
    rw [principalArcoth, secRoot, (atanh_pair z⁻¹ hp hm).2, inv_inv, mul_div_cancel_left₀ _ hz]
  refine ⟨value, ?_⟩
  rw [value]
  exact (div_left_inj' hz).trans (root_eq_iff (secRoot_sq z hz))

#assert_trust kernel sech_acoth

theorem sech_acoth_witness :
    (cosh (principalArcoth (-2 : ℂ)))⁻¹ ≠ (R ((-2 : ℂ) ^ 2 - 1)) / (-2 : ℂ) := by
  exact fun h => secRoot_minus_two ((sech_acoth (-2 : ℂ) (by norm_num) (by norm_num) (by norm_num)).2.mp h)

#assert_trust kernel sech_acoth_witness

theorem sech_asech (z : ℂ) (_hz : z ≠ 0) :
    (cosh (principalArsech z))⁻¹ = z := by
  simpa only [inv_inv] using congrArg Inv.inv (acosh_pair z⁻¹).2

#assert_trust kernel sech_asech

theorem sech_acsch (z : ℂ) (hz : z ≠ 0) (_hk : cschRoot z ≠ 0) :
    (cosh (principalArcsch z))⁻¹ = z / (cschRoot z) ∧
    ((cosh (principalArcsch z))⁻¹ = z / (R (z ^ 2 + 1)) ↔ RootSide (cschRoot z)) := by
  have value : (cosh (principalArcsch z))⁻¹ = z / (cschRoot z) := by
    rw [principalArcsch, cschRoot, (asinh_pair z⁻¹).2, ← div_div, div_self hz, one_div]
  refine ⟨value, ?_⟩
  rw [value]
  exact (numerator_div_inj hz).trans (root_eq_iff (cschRoot_sq z hz))

#assert_trust kernel sech_acsch

theorem sech_acsch_witness :
    (cosh (principalArcsch (-2 : ℂ)))⁻¹ ≠ (-2 : ℂ) / (R ((-2 : ℂ) ^ 2 + 1)) := by
  exact fun h => cschRoot_minus_two ((sech_acsch (-2 : ℂ) (by norm_num) (wrong_side_ne_zero cschRoot_minus_two)).2.mp h)

#assert_trust kernel sech_acsch_witness

theorem csch_asinh (z : ℂ) (_hz : z ≠ 0) :
    (sinh (principalArsinh z))⁻¹ = z⁻¹ := by
  exact congrArg Inv.inv (asinh_pair z).1

#assert_trust kernel csch_asinh

theorem csch_acosh (z : ℂ) (_hk : acoshRoot z ≠ 0) :
    (sinh (principalArcosh z))⁻¹ = (acoshRoot z)⁻¹ ∧
    ((sinh (principalArcosh z))⁻¹ = (R (z ^ 2 - 1))⁻¹ ↔ RootSide (acoshRoot z)) := by
  have value : (sinh (principalArcosh z))⁻¹ = (acoshRoot z)⁻¹ := by
    rw [(acosh_pair z).1]
  refine ⟨value, ?_⟩
  rw [value]
  exact (inv_inj).trans (root_eq_iff (acoshRoot_sq z))

#assert_trust kernel csch_acosh

theorem csch_acosh_witness :
    (sinh (principalArcosh (-2 + I)))⁻¹ ≠ (R ((-2 + I) ^ 2 - 1))⁻¹ := by
  exact fun h => acoshRoot_left ((csch_acosh (-2 + I) (wrong_side_ne_zero acoshRoot_left)).2.mp h)

#assert_trust kernel csch_acosh_witness

theorem csch_atanh (z : ℂ) (_hz : z ≠ 0) (hp : 1 + z ≠ 0) (hm : 1 - z ≠ 0) :
    (sinh (principalArtanh z))⁻¹ = (R (1 - z ^ 2)) / z := by
  simpa only [inv_div] using congrArg Inv.inv (atanh_pair z hp hm).1

#assert_trust kernel csch_atanh

theorem csch_acoth (z : ℂ) (hz : z ≠ 0) (hp : 1 + z⁻¹ ≠ 0) (hm : 1 - z⁻¹ ≠ 0) :
    (sinh (principalArcoth z))⁻¹ = (secRoot z) ∧
    ((sinh (principalArcoth z))⁻¹ = -(R (z ^ 2 - 1)) ↔ RootSide (-secRoot z)) := by
  have value : (sinh (principalArcoth z))⁻¹ = (secRoot z) := by
    rw [principalArcoth, secRoot, (atanh_pair z⁻¹ hp hm).1, inv_div, div_inv_eq_mul, mul_comm]
  refine ⟨value, ?_⟩
  rw [value]
  exact (neg_agrees).trans (root_eq_iff (v := -(secRoot z)) (by simpa only [neg_sq] using secRoot_sq z hz))

#assert_trust kernel csch_acoth

theorem csch_acoth_witness :
    (sinh (principalArcoth (2 : ℂ)))⁻¹ ≠ -(R ((2 : ℂ) ^ 2 - 1)) := by
  exact fun h => neg_secRoot_two ((csch_acoth (2 : ℂ) (by norm_num) (by norm_num) (by norm_num)).2.mp h)

#assert_trust kernel csch_acoth_witness

theorem csch_asech (z : ℂ) (hz : z ≠ 0) (_hk : sechRoot z ≠ 0) :
    (sinh (principalArsech z))⁻¹ = z / (sechRoot z) ∧
    ((sinh (principalArsech z))⁻¹ = z / (R (1 - z ^ 2)) ↔ RootSide (sechRoot z)) := by
  have value : (sinh (principalArsech z))⁻¹ = z / (sechRoot z) := by
    rw [principalArsech, sechRoot, (acosh_pair z⁻¹).1, ← div_div, div_self hz, one_div]
  refine ⟨value, ?_⟩
  rw [value]
  exact (numerator_div_inj hz).trans (root_eq_iff (sechRoot_sq z hz))

#assert_trust kernel csch_asech

theorem csch_asech_witness :
    (sinh (principalArsech (-2 : ℂ)))⁻¹ ≠ (-2 : ℂ) / (R (1 - (-2 : ℂ) ^ 2)) := by
  exact fun h => sechRoot_minus_two ((csch_asech (-2 : ℂ) (by norm_num) (wrong_side_ne_zero sechRoot_minus_two)).2.mp h)

#assert_trust kernel csch_asech_witness

theorem csch_acsch (z : ℂ) (_hz : z ≠ 0) :
    (sinh (principalArcsch z))⁻¹ = z := by
  simpa only [inv_inv] using congrArg Inv.inv (asinh_pair z⁻¹).1

#assert_trust kernel csch_acsch

/-! The four conditional asech rows have no nonreal counterexamples. On real
inputs the only failing interval is the negative ray strictly below −1. -/

private theorem root_coordinates {z : ℂ} (hz : z.im ≠ 0) :
    0 < (R z).re ∧ 2 * (R z).re * (R z).im = z.im := by
  have him := congrArg Complex.im (root_sq z)
  simp only [sq, mul_im] at him
  refine ⟨?_, by linear_combination him⟩
  rcases root_side z with h | ⟨h, _⟩
  · exact h
  · rw [h] at him
    exact False.elim (hz (by linarith))

theorem sechRoot_side_nonreal {z : ℂ} (hz : z.im ≠ 0) : RootSide (sechRoot z) := by
  let w := z⁻¹
  let a := R (w + 1)
  let b := R (w - 1)
  have zn : z ≠ 0 := by rintro rfl; exact hz rfl
  have hw : w.im ≠ 0 := by
    dsimp [w]; rw [inv_im]; exact div_ne_zero (neg_ne_zero.mpr hz) (normSq_pos.mpr zn).ne'
  have ha : a ^ 2 = w + 1 := root_sq _
  have hb : b ^ 2 = w - 1 := root_sq _
  have ca := root_coordinates (z := w + 1) (by simpa)
  have cb := root_coordinates (z := w - 1) (by simpa)
  change 0 < a.re ∧ 2 * a.re * a.im = (w + 1).im at ca
  change 0 < b.re ∧ 2 * b.re * b.im = (w - 1).im at cb
  simp only [add_im, sub_im, one_im, add_zero, sub_zero] at ca cb
  have an : a ≠ 0 := fun h => by simpa [h] using ca.1
  have bn : b ≠ 0 := fun h => by simpa [h] using cb.1
  have dot : 0 < a.re * b.re + a.im * b.im := by
    apply add_pos_of_pos_of_nonneg (mul_pos ca.1 cb.1)
    have har := ca.1
    have hbr := cb.1
    have ai : a.im = w.im / (2 * a.re) := (eq_div_iff (by positivity : 2 * a.re ≠ 0)).2 (by linear_combination ca.2)
    have bi : b.im = w.im / (2 * b.re) := (eq_div_iff (by positivity : 2 * b.re ≠ 0)).2 (by linear_combination cb.2)
    rw [ai, bi, div_mul_div_comm]
    exact div_nonneg (mul_self_nonneg _) (by positivity)
  have divcoord (u v : ℂ) : (u / v).re = (u.re * v.re + u.im * v.im) / normSq v := by
    simp only [div_eq_mul_inv, mul_re, inv_im, inv_re]
    ring
  have hd : 0 < (a / b + b / a).re := by
    rw [add_re, divcoord, divcoord, mul_comm b.re, mul_comm b.im]
    exact add_pos (div_pos dot (normSq_pos.mpr bn)) (div_pos dot (normSq_pos.mpr an))
  have dn : a / b + b / a ≠ 0 := fun h => by simp [h] at hd
  have hv : sechRoot z = 2 / (a / b + b / a) := by
    apply (eq_div_iff dn).mpr
    change z * (a * b) * (a / b + b / a) = 2
    calc _ = z * (a ^ 2 + b ^ 2) := by field_simp
         _ = 2 := by rw [ha, hb]; dsimp [w]; field_simp; ring
  left
  rw [hv, divcoord]
  simpa using div_pos (mul_pos two_pos hd) (normSq_pos.mpr dn)

#assert_trust kernel sechRoot_side_nonreal

private theorem root_negative_real {u : ℝ} (hu : u ≤ 0) :
    R (u : ℂ) = (Real.sqrt (-u) : ℂ) * I := by
  simpa using root_real_neg (neg_nonneg.mpr hu)

theorem sechRoot_side_real (x : ℝ) (hx : x ≠ 0) :
    RootSide (sechRoot (x : ℂ)) ↔ -1 ≤ x := by
  let a := (1 + x) / x
  let b := (1 - x) / x
  have expand : sechRoot (x : ℂ) = x * (R (a : ℂ) * R (b : ℂ)) := by
    unfold sechRoot acoshRoot a b
    push_cast
    have hc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    congr 3 <;> field_simp
  rw [expand]
  rcases lt_or_gt_of_ne hx with hn | hp
  · have hb : b < 0 := div_neg_of_pos_of_neg (by linarith) hn
    rw [root_negative_real hb.le]
    rcases lt_trichotomy x (-1) with hl | he | hg
    · have ha : 0 < a := div_pos_of_neg_of_neg (by linarith) hn
      rw [root_real ha.le]
      refine iff_of_false ?_ (not_le.mpr hl)
      have hi := mul_neg_of_neg_of_pos hn
        (mul_pos (Real.sqrt_pos_of_pos ha) (Real.sqrt_pos_of_pos (neg_pos.mpr hb)))
      simpa [RootSide, mul_re, mul_im] using hi
    · subst x
      norm_num [a, b, R, RootSide]
    · have ha : a < 0 := div_neg_of_pos_of_neg (by linarith) hn
      rw [root_negative_real ha.le]
      refine iff_of_true ?_ hg.le
      left
      simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
        zero_sub, add_zero, mul_one, sub_zero]
      exact mul_pos_of_neg_of_neg hn (neg_lt_zero.mpr
        (mul_pos (Real.sqrt_pos_of_pos (neg_pos.mpr ha)) (Real.sqrt_pos_of_pos (neg_pos.mpr hb))))
  · have ha : 0 < a := div_pos (by linarith) hp
    rw [root_real ha.le]
    refine iff_of_true ?_ (by linarith)
    by_cases hb : 0 ≤ b
    · rw [root_real hb]
      have hv := mul_nonneg hp.le (mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))
      rcases hv.eq_or_lt with h | h
      · right; simpa [mul_re, mul_im] using h.symm
      · left; simpa [mul_re, mul_im] using h
    · rw [root_negative_real (le_of_not_ge hb)]
      right
      simpa [mul_re, mul_im] using mul_nonneg hp.le
        (mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg (-b)))

#assert_trust kernel sechRoot_side_real

end CasAudit.FriCAS
