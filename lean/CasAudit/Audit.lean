import Lean
import CasAudit.Expr
import CasAudit.Findings.BranchCuts
import CasAudit.Findings.CalculusAndSolvers
import CasAudit.Findings.SpecBridge
import CasAudit.Findings.DroppedLeads
import CasAudit.Loci
import CasAudit.Teeth
import CasAudit.VenselaarUniqueness
import CasAudit.FriCAS.ElemntryKernel
import CasAudit.FriCAS.Principal
import CasAudit.FriCAS.ElemntryTrig
import CasAudit.FriCAS.ElemntryHyp
import CasAudit.Maxima.Log
import CasAudit.Maxima.Power
import CasAudit.Maxima.Rpart
import CasAudit.Liouville.DeriveRatFunc
import CasAudit.Liouville.PolynomialPart
import CasAudit.Liouville.Poles
import CasAudit.Liouville.Risch
import CasAudit.Liouville.Transcendental
import CasAudit.Liouville.PoleReduction
import CasAudit.Liouville.Tower
import CasAudit.Liouville.Constants
import CasAudit.Liouville.Certificates
import CasAudit.Liouville.ExpLaurent
import CasAudit.Liouville.RischDE
import CasAudit.Liouville.ExpPoly
import CasAudit.Liouville.Residue
import CasAudit.Liouville.Generated.ExpFamily00
import CasAudit.Liouville.Generated.ExpFamily01
import CasAudit.Liouville.Generated.ExpFamily02
import CasAudit.Liouville.Generated.ExpFamily03
import CasAudit.Liouville.Generated.ExpFamily04
import CasAudit.Liouville.Generated.ExpFamily05

set_option leancert.trust "kernel"

/-!
# End-to-End AST Refutations and Kernel-Axiom Audit

1. Instantiates `RefutesRewriteOffCut` directly on `CasAudit.CasExpr` trees so the shared
   AST semantics (`eval`, `OffBranchCut`, `EnvSatisfies`) is exercised end-to-end.
2. Checks the 28 findings, the expression semantics, the locus, mutation and IVP proofs,
   the FriCAS rule theorems and the Liouville development including the generated
   certificates with `Lean.collectAxioms`. Every audited theorem must use only `propext`,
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

/-- The finding number of a theorem named `fNN_…`. -/
private def findingNumber? (s : String) : Option Nat :=
  match s.toList with
  | 'f' :: a :: b :: '_' :: _ =>
    if a.isDigit && b.isDigit then some ((a.toNat - '0'.toNat) * 10 + (b.toNat - '0'.toNat))
    else none
  | _ => none

private def checkFindingAxioms : Lean.CoreM Unit := do
  let env ← Lean.getEnv
  let findings := #[`CasAudit.Findings.BranchCuts, `CasAudit.Findings.CalculusAndSolvers,
    `CasAudit.Findings.DroppedLeads]
  let modules := findings ++ #[`CasAudit.Expr, `CasAudit.Loci, `CasAudit.Teeth,
    `CasAudit.VenselaarUniqueness, `CasAudit.Findings.SpecBridge,
    `CasAudit.FriCAS.ElemntryKernel, `CasAudit.FriCAS.Principal,
    `CasAudit.FriCAS.ElemntryTrig, `CasAudit.FriCAS.ElemntryHyp,
    `CasAudit.Maxima.Log, `CasAudit.Maxima.Power, `CasAudit.Maxima.Rpart,
    `CasAudit.Liouville.DeriveRatFunc, `CasAudit.Liouville.PolynomialPart,
    `CasAudit.Liouville.Poles, `CasAudit.Liouville.Risch,
    `CasAudit.Liouville.Transcendental, `CasAudit.Liouville.PoleReduction,
    `CasAudit.Liouville.Tower, `CasAudit.Liouville.Constants,
    `CasAudit.Liouville.Certificates, `CasAudit.Liouville.ExpLaurent,
    `CasAudit.Liouville.RischDE, `CasAudit.Liouville.ExpPoly, `CasAudit.Liouville.Residue,
    `CasAudit.Liouville.Generated.ExpFamily00, `CasAudit.Liouville.Generated.ExpFamily01,
    `CasAudit.Liouville.Generated.ExpFamily02, `CasAudit.Liouville.Generated.ExpFamily03,
    `CasAudit.Liouville.Generated.ExpFamily04, `CasAudit.Liouville.Generated.ExpFamily05]
  let mut seen : Array Nat := #[]
  let mut generated : Nat := 0
  for modName in modules do
    let some idx := env.getModuleIdx? modName
      | throwError "missing module {modName}"
    for declName in env.header.moduleData[idx.toNat]!.constNames do
      let info ← Lean.getConstInfo declName
      if findings.contains modName && declName.getPrefix == `CasAudit.Findings then
        if let some n := findingNumber? declName.getString! then
          unless info.isTheorem do throwError "{declName} is not a theorem"
          unless seen.contains n do seen := seen.push n
      if declName.getPrefix == `CasAudit.Liouville.Generated && info.isTheorem then
        generated := generated + 1
      if info.isTheorem then checkAxioms declName
  unless seen.size == 28 && (List.range 28).all (fun i => seen.contains (i + 1)) do
    throwError "expected theorems for findings 1 to 28 in CasAudit.Findings, found {seen}"
  unless generated == 120 do
    throwError "expected 120 generated Liouville certificates, found {generated}"
  for declName in #[``ast_f06_refutes_offcut, ``ast_f07_refutes_offcut, ``ast_f11_refutes_offcut] do
    checkAxioms declName

run_cmd Lean.Elab.Command.liftCoreM checkFindingAxioms

end CasAudit.Audit
