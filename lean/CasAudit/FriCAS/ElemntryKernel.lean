import CasAudit.Expr
import LeanCert.Tactic

/-! # The single-radical reading of the FriCAS tables

Each column uses one indeterminate root. Specializing to any field of
characteristic zero covers the quadratic function field and both complex roots
at each regular input. All six entries in a column must exist simultaneously.
-/

set_option leancert.trust "kernel"

namespace CasAudit.FriCAS

variable {F : Type*} [Field F]

/-- The conic and the four quotient/reciprocal identities in source row order. -/
def Column (hyperbolic : Bool) (s c t ct sc cs : F) : Prop :=
  (if hyperbolic then c ^ 2 - s ^ 2 else c ^ 2 + s ^ 2) = 1 ∧
  t = s / c ∧ ct = c / s ∧ sc = c⁻¹ ∧ cs = s⁻¹

/-- Select the defining inverse coordinate from the same six source entries. -/
def InverseColumn (hyperbolic : Bool) (inverse : Fin 6) (y s c t ct sc cs : F) : Prop :=
  Column hyperbolic s c t ct sc cs ∧ ![s, c, t, ct, sc, cs] inverse = y

local macro "check_column" : tactic => `(tactic|
  (refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩
   all_goals try dsimp
   all_goals try field_simp
   all_goals grind))

theorem asin_kernel (y k : F) (_hy : y ≠ 0) (_hk : k ≠ 0) (root : k ^ 2 = 1 - y ^ 2) :
    InverseColumn false 0 y y k (y / k) (k / y) k⁻¹ y⁻¹ := by
  check_column

#assert_trust kernel asin_kernel

theorem acos_kernel (y k : F) (_hy : y ≠ 0) (_hk : k ≠ 0) (root : k ^ 2 = 1 - y ^ 2) :
    InverseColumn false 1 y k y (k / y) (y / k) y⁻¹ k⁻¹ := by
  check_column

#assert_trust kernel acos_kernel

theorem atan_kernel (y k : F) (_hy : y ≠ 0) (_hk : k ≠ 0) (root : k ^ 2 = 1 + y ^ 2) :
    InverseColumn false 2 y (y / k) k⁻¹ y y⁻¹ k (k / y) := by
  check_column

#assert_trust kernel atan_kernel

theorem acot_kernel (y k : F) (_hy : y ≠ 0) (_hk : k ≠ 0) (root : k ^ 2 = 1 + y ^ 2) :
    InverseColumn false 3 y k⁻¹ (y / k) y⁻¹ y (k / y) k := by
  check_column

#assert_trust kernel acot_kernel

theorem asec_kernel (y k : F) (_hy : y ≠ 0) (_hk : k ≠ 0) (root : k ^ 2 = y ^ 2 - 1) :
    InverseColumn false 4 y (k / y) y⁻¹ k k⁻¹ y (y / k) := by
  check_column

#assert_trust kernel asec_kernel

theorem acsc_kernel (y k : F) (_hy : y ≠ 0) (_hk : k ≠ 0) (root : k ^ 2 = y ^ 2 - 1) :
    InverseColumn false 5 y y⁻¹ (k / y) k⁻¹ k (y / k) y := by
  check_column

#assert_trust kernel acsc_kernel

theorem asinh_kernel (y k : F) (_hy : y ≠ 0) (_hk : k ≠ 0) (root : k ^ 2 = y ^ 2 + 1) :
    InverseColumn true 0 y y k (y / k) (k / y) k⁻¹ y⁻¹ := by
  check_column

#assert_trust kernel asinh_kernel

theorem acosh_kernel (y k : F) (_hy : y ≠ 0) (_hk : k ≠ 0) (root : k ^ 2 = y ^ 2 - 1) :
    InverseColumn true 1 y k y (k / y) (y / k) y⁻¹ k⁻¹ := by
  check_column

#assert_trust kernel acosh_kernel

theorem atanh_kernel (y k : F) (_hy : y ≠ 0) (_hk : k ≠ 0) (root : k ^ 2 = 1 - y ^ 2) :
    InverseColumn true 2 y (y / k) k⁻¹ y y⁻¹ k (k / y) := by
  check_column

#assert_trust kernel atanh_kernel

theorem acoth_contradiction [CharZero F] (y k : F) (hy : y ≠ 0) (hk : k ≠ 0) :
    (y / k) / (-k⁻¹) = -y ∧ -y ≠ y := by
  constructor
  · field_simp
  · intro heq
    apply hy
    linear_combination -heq / 2

#assert_trust kernel acoth_contradiction

theorem acoth_kernel_false [CharZero F] (y k : F) (hy : y ≠ 0) (hk : k ≠ 0) :
    ¬ Column true (-k⁻¹) (y / k) y⁻¹ y (k / y) (-k) := by
  intro h
  exact (acoth_contradiction y k hy hk).2 ((acoth_contradiction y k hy hk).1.symm.trans h.2.2.1.symm)

#assert_trust kernel acoth_kernel_false

theorem acoth_kernel_repaired (y k : F) (_hy : y ≠ 0) (_hk : k ≠ 0) (root : k ^ 2 = y ^ 2 - 1) :
    InverseColumn true 3 y k⁻¹ (y / k) y⁻¹ y (k / y) k := by
  check_column

#assert_trust kernel acoth_kernel_repaired

theorem asech_kernel (y k : F) (_hy : y ≠ 0) (_hk : k ≠ 0) (root : k ^ 2 = 1 - y ^ 2) :
    InverseColumn true 4 y (k / y) y⁻¹ k k⁻¹ y (y / k) := by
  check_column

#assert_trust kernel asech_kernel

theorem acsch_kernel (y k : F) (_hy : y ≠ 0) (_hk : k ≠ 0) (root : k ^ 2 = y ^ 2 + 1) :
    InverseColumn true 5 y y⁻¹ (k / y) k⁻¹ k (y / k) y := by
  check_column

#assert_trust kernel acsch_kernel

end CasAudit.FriCAS
