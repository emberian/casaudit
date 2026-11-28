import Lean
import CasAudit.Expr
import CasAudit.Findings.BranchCuts
import CasAudit.Findings.CalculusAndSolvers
import CasAudit.Findings.SpecBridge
import CasAudit.Loci
import CasAudit.Teeth
import CasAudit.VenselaarUniqueness
import CasAudit.FriCAS.ElemntryKernel
import CasAudit.FriCAS.Principal
import CasAudit.FriCAS.ElemntryTrig
import CasAudit.FriCAS.ElemntryHyp
import CasAudit.Liouville.DeriveRatFunc
import CasAudit.Liouville.PolynomialPart
import CasAudit.Liouville.Poles
import CasAudit.Liouville.Risch
import CasAudit.Liouville.Transcendental
import CasAudit.Liouville.PoleReduction
import CasAudit.Liouville.Tower
import CasAudit.Liouville.Constants
import CasAudit.Liouville.Certificates

set_option leancert.trust "kernel"

/-!
# End-to-End AST Refutations and Kernel-Axiom Audit

1. Instantiates `RefutesRewriteOffCut` directly on `CasAudit.CasExpr` trees so the shared
   AST semantics (`eval`, `OffBranchCut`, `EnvSatisfies`) is exercised end-to-end.
2. Checks the 25 findings, the expression semantics and the locus, mutation and IVP
   proofs with `Lean.collectAxioms`. Every audited theorem must use only `propext`,
   `Classical.choice` and `Quot.sound`.
-/

namespace CasAudit.Audit

/-- AST-level `RefutesRewriteOffCut` certificate for FriCAS `normalize(sqrt((1 - z)^2) / (1 - z)) -> -1`. -/
theorem ast_f06_refutes_offcut :
    RefutesRewriteOffCut [(0, VarDom.complexAny)]
      (.div (.sqrt (.powInt (.sub (.intLit 1) (.var 0)) 2)) (.sub (.intLit 1) (.var 0)))
      (.intLit (-1)) := by
  refine ⟨fun _ => 0, ?_, ?_, trivial, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    trivial
  · refine ⟨⟨⟨⟨trivial, trivial⟩, Or.inl (by decide)⟩, ?_⟩, ⟨trivial, trivial⟩, ?_⟩
    · rw [Complex.mem_slitPlane_iff]
      left
      simp [CasExpr.eval]
    · simp [CasExpr.eval]
  · simp [CasExpr.eval]
    norm_num

#assert_trust kernel ast_f06_refutes_offcut

/-- AST-level `RefutesRewriteOffCut` certificate for `log(z^2) - 2*log(z) -> 0` at `z = -2 + I`. -/
theorem ast_f07_refutes_offcut :
    RefutesRewriteOffCut [(0, VarDom.complexAny)]
      (.sub (.log (.powInt (.var 0) 2)) (.mul (.intLit 2) (.log (.var 0))))
      (.intLit 0) := by
  let z : ℂ := -2 + Complex.I
  have hz_im : z.im = 1 := by simp [z]
  have hz2 : z ^ (2 : ℤ) = 3 - 4 * Complex.I := by
    rw [zpow_two]
    apply Complex.ext <;> simp [z] <;> norm_num
  have hz_slit : z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [hz_im]; norm_num))
  have hz2_slit : z ^ (2 : ℤ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [hz2]; norm_num))
  refine ⟨fun _ => z, ?_, ?_, trivial, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    trivial
  · exact ⟨⟨⟨trivial, Or.inl (by decide)⟩, hz2_slit⟩, trivial, trivial, hz_slit⟩
  · intro heq
    have him := congrArg Complex.im heq
    change (Complex.log (z ^ (2 : ℤ)) - (2 : ℂ) * Complex.log z).im = 0 at him
    rw [hz2] at him
    simp only [Complex.sub_im, Complex.mul_im, Complex.log_im] at him
    have harg_pos : 0 < Complex.arg z := by
      have hnn : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr (by rw [hz_im]; norm_num)
      have hne : Complex.arg z ≠ 0 := by
        intro ha0
        rw [Complex.arg_eq_zero_iff] at ha0
        linarith [ha0.2, hz_im]
      exact lt_of_le_of_ne hnn hne.symm
    have harg2_neg : Complex.arg (3 - 4 * Complex.I) < 0 :=
      Complex.arg_neg_iff.mpr (by norm_num)
    norm_num at him
    linarith

#assert_trust kernel ast_f07_refutes_offcut

/-- AST-level `RefutesRewriteOffCut` certificate for Maxima/Sage `arg(z*w) -> arg(z) + arg(w)`. -/
theorem ast_f11_refutes_offcut :
    RefutesRewriteOffCut [(0, VarDom.complexAny), (1, VarDom.complexAny)]
      (.arg (.mul (.var 0) (.var 1)))
      (.add (.arg (.var 0)) (.arg (.var 1))) := by
  let z : ℂ := -2 + Complex.I
  have hz_im : z.im = 1 := by simp [z]
  have hzz : z * z = 3 - 4 * Complex.I := by apply Complex.ext <;> simp [z] <;> norm_num
  have hz_slit : z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [hz_im]; norm_num))
  have hzz_slit : z * z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [hzz]; norm_num))
  refine ⟨fun _ => z, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> trivial
  · exact ⟨⟨trivial, trivial⟩, hzz_slit⟩
  · exact ⟨⟨trivial, hz_slit⟩, ⟨trivial, hz_slit⟩⟩
  · intro heq
    have hre := congrArg Complex.re heq
    simp only [CasExpr.eval, Complex.add_re, Complex.ofReal_re] at hre
    have harg_pos : 0 < Complex.arg z := by
      have hnn : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr (by rw [hz_im]; norm_num)
      have hne : Complex.arg z ≠ 0 := by
        intro ha0
        rw [Complex.arg_eq_zero_iff] at ha0
        linarith [ha0.2, hz_im]
      exact lt_of_le_of_ne hnn hne.symm
    have harg_zz_neg : Complex.arg (z * z) < 0 :=
      Complex.arg_neg_iff.mpr (by rw [hzz]; norm_num)
    linarith

#assert_trust kernel ast_f11_refutes_offcut

/-- Check transitive dependencies, including those of local helper theorems. -/
private def checkAxioms (declName : Lean.Name) : Lean.CoreM Unit := do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := (← Lean.collectAxioms declName).filter fun ax => !allowed.contains ax
  unless extra.isEmpty do
    throwError "{declName} uses disallowed axioms: {extra}"

private def checkFindingAxioms : Lean.CoreM Unit := do
  let env ← Lean.getEnv
  let original := #[`CasAudit.Findings.BranchCuts, `CasAudit.Findings.CalculusAndSolvers]
  let modules := original ++ #[`CasAudit.Expr, `CasAudit.Loci, `CasAudit.Teeth,
    `CasAudit.VenselaarUniqueness, `CasAudit.Findings.SpecBridge,
    `CasAudit.FriCAS.ElemntryKernel, `CasAudit.FriCAS.Principal,
    `CasAudit.FriCAS.ElemntryTrig, `CasAudit.FriCAS.ElemntryHyp,
    `CasAudit.Liouville.DeriveRatFunc, `CasAudit.Liouville.PolynomialPart,
    `CasAudit.Liouville.Poles, `CasAudit.Liouville.Risch,
    `CasAudit.Liouville.Transcendental, `CasAudit.Liouville.PoleReduction,
    `CasAudit.Liouville.Tower, `CasAudit.Liouville.Constants,
    `CasAudit.Liouville.Certificates]
  let mut count : Nat := 0
  for modName in modules do
    let some idx := env.getModuleIdx? modName
      | throwError "missing module {modName}"
    for declName in env.header.moduleData[idx.toNat]!.constNames do
      let info ← Lean.getConstInfo declName
      if original.contains modName && declName.getPrefix == `CasAudit.Findings &&
          declName.getString!.startsWith "f" then
        unless info.isTheorem do throwError "{declName} is not a theorem"
        count := count + 1
      if info.isTheorem then checkAxioms declName
  unless count == 25 do
    throwError "expected 25 verified finding theorems in CasAudit.Findings, found {count}"
  for declName in #[``ast_f06_refutes_offcut, ``ast_f07_refutes_offcut, ``ast_f11_refutes_offcut] do
    checkAxioms declName

run_cmd Lean.Elab.Command.liftCoreM checkFindingAxioms

end CasAudit.Audit
