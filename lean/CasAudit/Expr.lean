import Mathlib.Tactic.Eqns
import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Domain-Guarded Expression Semantics for `CasAudit`

Provides a concrete AST `CasExpr`, variable-domain assumptions `VarDom`, explicit
partiality guards `DefinedAt` and `OffBranchCut` (preventing Mathlib junk-value
false positives at `1/0`, `log 0`, `Real.sqrt (-1)`, or `Real.log (-2)`, as well as
cut-closure mismatches on inverse trigonometric cuts), and the uniform complex
denotation `eval`.
-/

namespace CasAudit

/-- Declared domain assumption on a symbolic variable in a CAS query. -/
inductive VarDom where
  | complexAny
  | realAny
  | realPos
  | realNonneg
  | realNeg
  | realNonzero
  deriving DecidableEq, Repr

/-- Whether complex value `z` satisfies a declared variable assumption. -/
def VarDom.Satisfied (d : VarDom) (z : ℂ) : Prop :=
  match d with
  | .complexAny  => True
  | .realAny     => z.im = 0
  | .realPos     => z.im = 0 ∧ 0 < z.re
  | .realNonneg  => z.im = 0 ∧ 0 ≤ z.re
  | .realNeg     => z.im = 0 ∧ z.re < 0
  | .realNonzero => z.im = 0 ∧ z.re ≠ 0

/-- First-order symbolic expression grammar shared with the Python IR (`ir.py`). -/
inductive CasExpr where
  | var     : Nat → CasExpr
  | intLit  : Int → CasExpr
  | ratLit  : Int → Nat → CasExpr
  | iUnit   : CasExpr
  | piConst : CasExpr
  | neg     : CasExpr → CasExpr
  | add     : CasExpr → CasExpr → CasExpr
  | sub     : CasExpr → CasExpr → CasExpr
  | mul     : CasExpr → CasExpr → CasExpr
  | div     : CasExpr → CasExpr → CasExpr
  | powInt  : CasExpr → Int → CasExpr
  | powRat  : CasExpr → Int → Nat → CasExpr
  | cpow    : CasExpr → CasExpr → CasExpr
  | sqrt    : CasExpr → CasExpr
  | exp     : CasExpr → CasExpr
  | log     : CasExpr → CasExpr
  | arg     : CasExpr → CasExpr
  | abs     : CasExpr → CasExpr
  | conj    : CasExpr → CasExpr
  | rePart  : CasExpr → CasExpr
  | imPart  : CasExpr → CasExpr
  | sin     : CasExpr → CasExpr
  | cos     : CasExpr → CasExpr
  | tan     : CasExpr → CasExpr
  | asin    : CasExpr → CasExpr
  | acos    : CasExpr → CasExpr
  | atan    : CasExpr → CasExpr
  | sinh    : CasExpr → CasExpr
  | cosh    : CasExpr → CasExpr
  | tanh    : CasExpr → CasExpr
  | asinh   : CasExpr → CasExpr
  | acosh   : CasExpr → CasExpr
  | atanh   : CasExpr → CasExpr
  | acoth   : CasExpr → CasExpr
  | asec    : CasExpr → CasExpr
  | realNthRoot : CasExpr → Nat → CasExpr
  deriving DecidableEq, Repr

/-- NIST DLMF 4.23.19 logarithmic formula on the open cut complement `ℂ \ ((-∞,-1] ∪ [1,∞))`. -/
noncomputable def principalArcsin (z : ℂ) : ℂ :=
  -Complex.I * Complex.log (Complex.I * z + (1 - z ^ 2) ^ ((1 : ℂ) / 2))

/-- NIST DLMF 4.23.22 logarithmic formula on the open cut complement `ℂ \ ((-∞,-1] ∪ [1,∞))`. -/
noncomputable def principalArccos (z : ℂ) : ℂ :=
  (Real.pi : ℂ) / 2 - principalArcsin z

/-- NIST DLMF 4.37.19 principal complex inverse hyperbolic sine on `ℂ \ (-i[1,∞) ∪ i[1,∞))`. -/
noncomputable def principalArsinh (z : ℂ) : ℂ :=
  Complex.log (z + (z ^ 2 + 1) ^ ((1 : ℂ) / 2))

/-- NIST DLMF 4.37.21 principal complex inverse hyperbolic cosine on `ℂ \ (-∞, 1]`. -/
noncomputable def principalArcosh (z : ℂ) : ℂ :=
  Complex.log (z + (z + 1) ^ ((1 : ℂ) / 2) * (z - 1) ^ ((1 : ℂ) / 2))

/-- NIST DLMF 4.37.24 principal complex inverse hyperbolic tangent on `ℂ \ ((-∞,-1] ∪ [1,∞))`. -/
noncomputable def principalArtanh (z : ℂ) : ℂ :=
  ((1 : ℂ) / 2) * (Complex.log (1 + z) - Complex.log (1 - z))

noncomputable def principalArcoth (z : ℂ) : ℂ := principalArtanh (1 / z)

noncomputable def principalArcsec (z : ℂ) : ℂ := principalArccos (1 / z)

/-- Fractional powers on real bases can use the real odd root in real-domain CAS modes. -/
inductive SemProfile where
  | principal
  | realOddRoot
  deriving DecidableEq, Repr

noncomputable def realOddPow (x : ℝ) (p : ℤ) (q : ℕ) : ℝ :=
  Real.sign x ^ p * |x| ^ ((p : ℝ) / q)

noncomputable def SemProfile.powRat : SemProfile → ℂ → ℤ → ℕ → ℂ
  | .principal, z, p, q => z ^ ((p : ℂ) / q)
  | .realOddRoot, z, p, q =>
    if Odd q ∧ z.im = 0 then (realOddPow z.re p q : ℂ) else z ^ ((p : ℂ) / q)

/-- A real root requires a positive degree, a real base and a nonnegative base for even degree. -/
def realRootDomain (z : ℂ) (n : ℕ) : Prop :=
  0 < n ∧ z.im = 0 ∧ (Odd n ∨ 0 ≤ z.re)

/-- Evaluate every subexpression under the same ambient power convention. -/
noncomputable def CasExpr.evalWith (σ : SemProfile) (ρ : Nat → ℂ) : CasExpr → ℂ
  | .var k        => ρ k
  | .intLit n     => (n : ℂ)
  | .ratLit p q   => (p : ℂ) / (q : ℂ)
  | .iUnit        => Complex.I
  | .piConst      => (Real.pi : ℂ)
  | .neg a        => -(a.evalWith σ ρ)
  | .add a b      => a.evalWith σ ρ + b.evalWith σ ρ
  | .sub a b      => a.evalWith σ ρ - b.evalWith σ ρ
  | .mul a b      => a.evalWith σ ρ * b.evalWith σ ρ
  | .div a b      => a.evalWith σ ρ / b.evalWith σ ρ
  | .powInt a n   => (a.evalWith σ ρ) ^ n
  | .powRat a p q => σ.powRat (a.evalWith σ ρ) p q
  | .cpow a b     => (a.evalWith σ ρ) ^ (b.evalWith σ ρ)
  | .sqrt a       => (a.evalWith σ ρ) ^ ((1 : ℂ) / 2)
  | .exp a        => Complex.exp (a.evalWith σ ρ)
  | .log a        => Complex.log (a.evalWith σ ρ)
  | .arg a        => (Complex.arg (a.evalWith σ ρ) : ℂ)
  | .abs a        => (‖a.evalWith σ ρ‖ : ℂ)
  | .conj a       => starRingEnd ℂ (a.evalWith σ ρ)
  | .rePart a     => ((a.evalWith σ ρ).re : ℂ)
  | .imPart a     => ((a.evalWith σ ρ).im : ℂ)
  | .sin a        => Complex.sin (a.evalWith σ ρ)
  | .cos a        => Complex.cos (a.evalWith σ ρ)
  | .tan a        => Complex.tan (a.evalWith σ ρ)
  | .asin a       => principalArcsin (a.evalWith σ ρ)
  | .acos a       => principalArccos (a.evalWith σ ρ)
  | .atan a       => Complex.arctan (a.evalWith σ ρ)
  | .sinh a       => Complex.sinh (a.evalWith σ ρ)
  | .cosh a       => Complex.cosh (a.evalWith σ ρ)
  | .tanh a       => Complex.tanh (a.evalWith σ ρ)
  | .asinh a      => principalArsinh (a.evalWith σ ρ)
  | .acosh a      => principalArcosh (a.evalWith σ ρ)
  | .atanh a      => principalArtanh (a.evalWith σ ρ)
  | .acoth a      => principalArcoth (a.evalWith σ ρ)
  | .asec a       => principalArcsec (a.evalWith σ ρ)
  | .realNthRoot a n =>
    let r := (a.evalWith σ ρ).re
    if Odd n then (realOddPow r 1 n : ℂ) else (r ^ (1 / n : ℝ) : ℝ)

noncomputable def CasExpr.eval (ρ : Nat → ℂ) (e : CasExpr) : ℂ := e.evalWith .principal ρ

/-- Recursive domain-definedness guard ruling out poles and Mathlib junk values. -/
def CasExpr.DefinedAtWith (σ : SemProfile) (ρ : Nat → ℂ) : CasExpr → Prop
  | .var _ | .intLit _ | .iUnit | .piConst => True
  | .ratLit _ q  => 0 < q
  | .neg a | .exp a | .abs a | .conj a | .rePart a | .imPart a
  | .sin a | .cos a | .asin a | .acos a | .sinh a | .cosh a
  | .asinh a | .acosh a | .sqrt a => a.DefinedAtWith σ ρ
  | .add a b | .sub a b | .mul a b => a.DefinedAtWith σ ρ ∧ b.DefinedAtWith σ ρ
  | .div a b     => a.DefinedAtWith σ ρ ∧ b.DefinedAtWith σ ρ ∧ b.evalWith σ ρ ≠ 0
  | .powInt a n  => a.DefinedAtWith σ ρ ∧ (0 ≤ n ∨ a.evalWith σ ρ ≠ 0)
  | .powRat a p q => a.DefinedAtWith σ ρ ∧ 0 < q ∧ (0 < p ∨ a.evalWith σ ρ ≠ 0)
  | .cpow a b    => a.DefinedAtWith σ ρ ∧ b.DefinedAtWith σ ρ ∧ a.evalWith σ ρ ≠ 0
  | .log a | .arg a => a.DefinedAtWith σ ρ ∧ a.evalWith σ ρ ≠ 0
  | .tan a       => a.DefinedAtWith σ ρ ∧ Complex.cos (a.evalWith σ ρ) ≠ 0
  | .tanh a      => a.DefinedAtWith σ ρ ∧ Complex.cosh (a.evalWith σ ρ) ≠ 0
  | .atan a      => a.DefinedAtWith σ ρ ∧ a.evalWith σ ρ ≠ Complex.I ∧ a.evalWith σ ρ ≠ -Complex.I
  | .atanh a     => a.DefinedAtWith σ ρ ∧ a.evalWith σ ρ ≠ 1 ∧ a.evalWith σ ρ ≠ -1
  | .acoth a     => a.DefinedAtWith σ ρ ∧ a.evalWith σ ρ ≠ 0 ∧ a.evalWith σ ρ ≠ 1 ∧ a.evalWith σ ρ ≠ -1
  | .asec a      => a.DefinedAtWith σ ρ ∧ a.evalWith σ ρ ≠ 0
  | .realNthRoot a n => a.DefinedAtWith σ ρ ∧ realRootDomain (a.evalWith σ ρ) n

def CasExpr.DefinedAt (ρ : Nat → ℂ) (e : CasExpr) : Prop := e.DefinedAtWith .principal ρ

/-- Interior guard: every multi-valued elementary operation is evaluated strictly off its
branch cut, guaranteeing agreement across all standard cut-closure conventions. -/
def CasExpr.OffBranchCutWith (σ : SemProfile) (ρ : Nat → ℂ) : CasExpr → Prop
  | .var _ | .intLit _ | .iUnit | .piConst => True
  | .ratLit _ q  => 0 < q
  | .neg a | .exp a | .abs a | .conj a | .rePart a | .imPart a
  | .sin a | .cos a | .sinh a | .cosh a => a.OffBranchCutWith σ ρ
  | .add a b | .sub a b | .mul a b => a.OffBranchCutWith σ ρ ∧ b.OffBranchCutWith σ ρ
  | .div a b     => a.OffBranchCutWith σ ρ ∧ b.OffBranchCutWith σ ρ ∧ b.evalWith σ ρ ≠ 0
  | .powInt a n  => a.OffBranchCutWith σ ρ ∧ (0 ≤ n ∨ a.evalWith σ ρ ≠ 0)
  | .powRat a p q => a.OffBranchCutWith σ ρ ∧ 0 < q ∧
      (match σ with
       | .principal => a.evalWith σ ρ ∈ Complex.slitPlane
       | .realOddRoot => a.evalWith σ ρ ∈ Complex.slitPlane ∨
           (Odd q ∧ (a.evalWith σ ρ).im = 0 ∧ (0 < p ∨ a.evalWith σ ρ ≠ 0)))
  | .cpow a b    => a.OffBranchCutWith σ ρ ∧ b.OffBranchCutWith σ ρ ∧ a.evalWith σ ρ ∈ Complex.slitPlane
  | .sqrt a | .log a | .arg a => a.OffBranchCutWith σ ρ ∧ a.evalWith σ ρ ∈ Complex.slitPlane
  | .tan a       => a.OffBranchCutWith σ ρ ∧ Complex.cos (a.evalWith σ ρ) ≠ 0
  | .tanh a      => a.OffBranchCutWith σ ρ ∧ Complex.cosh (a.evalWith σ ρ) ≠ 0
  | .asin a | .acos a | .atanh a =>
      a.OffBranchCutWith σ ρ ∧ ((a.evalWith σ ρ).im ≠ 0 ∨ (-1 < (a.evalWith σ ρ).re ∧ (a.evalWith σ ρ).re < 1))
  | .atan a | .asinh a =>
      a.OffBranchCutWith σ ρ ∧ ((a.evalWith σ ρ).re ≠ 0 ∨ (-1 < (a.evalWith σ ρ).im ∧ (a.evalWith σ ρ).im < 1))
  | .acosh a     =>
      a.OffBranchCutWith σ ρ ∧ ((a.evalWith σ ρ).im ≠ 0 ∨ 1 < (a.evalWith σ ρ).re)
  | .acoth a | .asec a =>
      a.OffBranchCutWith σ ρ ∧ ((a.evalWith σ ρ).im ≠ 0 ∨ 1 < |(a.evalWith σ ρ).re|)
  | .realNthRoot a n => a.OffBranchCutWith σ ρ ∧ realRootDomain (a.evalWith σ ρ) n

def CasExpr.OffBranchCut (ρ : Nat → ℂ) (e : CasExpr) : Prop := e.OffBranchCutWith .principal ρ

-- Reuse constructor equations so `simp [CasExpr.eval]` and the two guard aliases
-- reduce known syntax and stop at a symbolic subtree.
open Lean Elab Command in
run_cmd
  for (aliasName, impl) in #[(``CasExpr.eval, ``CasExpr.evalWith),
      (``CasExpr.DefinedAt, ``CasExpr.DefinedAtWith), (``CasExpr.OffBranchCut, ``CasExpr.OffBranchCutWith)] do
    let some eqs ← liftTermElabM <| Meta.getEqnsFor? impl
      | throwError "missing constructor equations for {impl}"
    let eqs := if aliasName == ``CasExpr.eval then eqs.push ``SemProfile.powRat.eq_1 else eqs
    let names := eqs.map mkIdent
    elabCommand (← `(attribute [eqns $names*] $(mkIdent aliasName)))

-- Exercise the principal simp interface on a rational power with an unknown sibling.
example (ρ : Nat → ℂ) (e : CasExpr) :
    (CasExpr.mul (.powRat (.intLit 1) 1 3) e).eval ρ = e.eval ρ := by
  simp only [CasExpr.eval, Int.cast_one, Complex.one_cpow, one_mul]

/-- Environment `ρ` satisfies all variable domain declarations in `Γ`. -/
def EnvSatisfies (Γ : List (Nat × VarDom)) (ρ : Nat → ℂ) : Prop :=
  ∀ p ∈ Γ, p.2.Satisfied (ρ p.1)

/-- Cut-closure-independent refutation: both `eIn` and `eOut` are strictly `OffBranchCut` at `ρ`. -/
def RefutesRewriteOffCut (Γ : List (Nat × VarDom)) (eIn eOut : CasExpr) : Prop :=
  ∃ ρ : Nat → ℂ,
    EnvSatisfies Γ ρ ∧
    eIn.OffBranchCut ρ ∧
    eOut.OffBranchCut ρ ∧
    eIn.eval ρ ≠ eOut.eval ρ

/-- General defined-point refutation under Mathlib/DLMF upper-lip closure on `(-∞, 0]`. -/
def RefutesRewriteWith (σ : SemProfile) (Γ : List (Nat × VarDom)) (eIn eOut : CasExpr) : Prop :=
  ∃ ρ : Nat → ℂ,
    EnvSatisfies Γ ρ ∧
    eIn.DefinedAtWith σ ρ ∧
    eOut.DefinedAtWith σ ρ ∧
    eIn.evalWith σ ρ ≠ eOut.evalWith σ ρ

abbrev RefutesRewrite := RefutesRewriteWith .principal

open MeasureTheory Filter
open scoped Topology

/-- Variable 0 approaches the point from above. Other variables keep their ambient values. -/
structure RightLimitRefutation (e : CasExpr) (ρ : Nat → ℂ) (x₀ : ℝ) (proposed : ℂ)
    (σ : SemProfile := .principal) : Prop where
  defined : ∀ᶠ x : ℝ in 𝓝[>] x₀, e.DefinedAtWith σ (Function.update ρ 0 (x : ℂ))
  fails : ¬ Tendsto (fun x : ℝ => e.evalWith σ (Function.update ρ 0 (x : ℂ))) (𝓝[>] x₀) (𝓝 proposed)

/-- Variable 0 is integrated and variable 1 is the parameter, shared with the output formula.
The integral must either diverge or differ from the proposed defined value. -/
structure ParamDefIntRefutation (integrand formula : CasExpr) (params : Set ℝ) (a b : ℝ)
    (σ : SemProfile := .principal) where
  param : ℝ
  admissible : param ∈ params
  env : Nat → ℂ
  param_value : env 1 = param
  formula_defined : formula.DefinedAtWith σ env
  integrand_defined : ∀ᵐ (x : ℝ) ∂volume.restrict (Set.uIoc a b),
    integrand.DefinedAtWith σ (Function.update env 0 (x : ℂ))
  fails : let f := fun x : ℝ => integrand.evalWith σ (Function.update env 0 (x : ℂ))
          ¬ (IntervalIntegrable f volume a b ∧ (∫ x in a..b, f x) = formula.evalWith σ env)

structure SolveSetRealRefutation (e : CasExpr) (ρ : Nat → ℂ) (proposed : Set ℝ)
    (σ : SemProfile := .principal) : Prop where
  differs : {x : ℝ |
    let env := Function.update ρ 0 (x : ℂ)
    e.DefinedAtWith σ env ∧ e.evalWith σ env = 0} ≠ proposed

structure SolveSetComplexRefutation (e : CasExpr) (ρ : Nat → ℂ) (proposed : Set ℂ)
    (σ : SemProfile := .principal) : Prop where
  differs : {z : ℂ |
    let env := Function.update ρ 0 z
    e.DefinedAtWith σ env ∧ e.evalWith σ env = 0} ≠ proposed

structure FirstOrderRealIvpSpec where
  rhs : ℝ → ℝ → ℝ
  s : Set ℝ
  x₀ : ℝ
  y₀ : ℝ
  initial_mem : x₀ ∈ s

namespace FirstOrderRealIvpSpec

def Solves (P : FirstOrderRealIvpSpec) (y : ℝ → ℝ) : Prop :=
  y P.x₀ = P.y₀ ∧ ∀ x ∈ P.s, HasDerivAt y (P.rhs x (y x)) x

def HasSolution (P : FirstOrderRealIvpSpec) : Prop := ∃ y, P.Solves y

def UniqueOn (P : FirstOrderRealIvpSpec) : Prop :=
  ∀ y z, P.Solves y → P.Solves z → Set.EqOn y z P.s

def ResidualFailure (P : FirstOrderRealIvpSpec) (y : ℝ → ℝ) : Prop :=
  ∃ x ∈ P.s, ¬ HasDerivAt y (P.rhs x (y x)) x

end FirstOrderRealIvpSpec

theorem complex_ne_of_re_lt {z w : ℂ} (h : z.re < w.re) : z ≠ w := by
  intro hzw; rw [hzw] at h; exact lt_irrefl _ h

theorem complex_ne_of_im_lt {z w : ℂ} (h : z.im < w.im) : z ≠ w := by
  intro hzw; rw [hzw] at h; exact lt_irrefl _ h

end CasAudit
