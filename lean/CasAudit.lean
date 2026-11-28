import CasAudit.Expr
import LeanCert

/-!
# CasAudit

Kernel-checked refutations of wrong answers emitted by computer algebra systems.
Each finding pairs an exact CAS input/output transcript (under explicit variable
assumptions and principal-branch conventions) with a Lean 4 theorem proving that
the claimed equality, evaluation, or solution is false on the stated domain.
-/
