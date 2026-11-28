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
false positives at `1/0`, `log 0`, `Real.sqrt (-1)`, or `Real.log (-2)`), and the
uniform principal-branch complex denotation `eval`.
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

/-- First-order symbolic expression grammar shared with the generator. -/
inductive CasExpr where
  | var    : Nat → CasExpr
  | intLit : Int → CasExpr
  | ratLit : Int → Nat → CasExpr
  | iUnit  : CasExpr
  | piConst : CasExpr
  | neg    : CasExpr → CasExpr
  | add    : CasExpr → CasExpr → CasExpr
  | sub    : CasExpr → CasExpr → CasExpr
  | mul    : CasExpr → CasExpr → CasExpr
  | div    : CasExpr → CasExpr → CasExpr
  | powInt : CasExpr → Int → CasExpr
  | powRat : CasExpr → Int → Nat → CasExpr
  | cpow   : CasExpr → CasExpr → CasExpr
  | sqrt   : CasExpr → CasExpr
  | exp    : CasExpr → CasExpr
  | log    : CasExpr → CasExpr
  | arg    : CasExpr → CasExpr
  | abs    : CasExpr → CasExpr
  | conj   : CasExpr → CasExpr
  | rePart : CasExpr → CasExpr
  | imPart : CasExpr → CasExpr
  | sin    : CasExpr → CasExpr
  | cos    : CasExpr → CasExpr
  | tan    : CasExpr → CasExpr
  | asin   : CasExpr → CasExpr
  | acos   : CasExpr → CasExpr
  | atan   : CasExpr → CasExpr
  deriving DecidableEq, Repr

/-- NIST DLMF 4.23.19 principal complex arcsine: `-i * log(i*z + sqrt(1 - z^2))`. -/
noncomputable def principalArcsin (z : ℂ) : ℂ :=
  -Complex.I * Complex.log (Complex.I * z + (1 - z ^ 2) ^ ((1 : ℂ) / 2))

/-- NIST DLMF 4.23.22 principal complex arccosine: `π/2 - arcsin(z)`. -/
noncomputable def principalArccos (z : ℂ) : ℂ :=
  (Real.pi : ℂ) / 2 - principalArcsin z

/-- Principal-branch complex evaluation of `CasExpr`. -/
noncomputable def CasExpr.eval (ρ : Nat → ℂ) : CasExpr → ℂ
  | .var k       => ρ k
  | .intLit n    => (n : ℂ)
  | .ratLit p q  => (p : ℂ) / (q : ℂ)
  | .iUnit       => Complex.I
  | .piConst     => (Real.pi : ℂ)
  | .neg a       => -(a.eval ρ)
  | .add a b     => a.eval ρ + b.eval ρ
  | .sub a b     => a.eval ρ - b.eval ρ
  | .mul a b     => a.eval ρ * b.eval ρ
  | .div a b     => a.eval ρ / b.eval ρ
  | .powInt a n  => (a.eval ρ) ^ n
  | .powRat a p q => (a.eval ρ) ^ ((p : ℂ) / (q : ℂ))
  | .cpow a b    => (a.eval ρ) ^ (b.eval ρ)
  | .sqrt a      => (a.eval ρ) ^ ((1 : ℂ) / 2)
  | .exp a       => Complex.exp (a.eval ρ)
  | .log a       => Complex.log (a.eval ρ)
  | .arg a       => (Complex.arg (a.eval ρ) : ℂ)
  | .abs a       => (‖a.eval ρ‖ : ℂ)
  | .conj a      => starRingEnd ℂ (a.eval ρ)
  | .rePart a    => ((a.eval ρ).re : ℂ)
  | .imPart a    => ((a.eval ρ).im : ℂ)
  | .sin a       => Complex.sin (a.eval ρ)
  | .cos a       => Complex.cos (a.eval ρ)
  | .tan a       => Complex.tan (a.eval ρ)
  | .asin a      => principalArcsin (a.eval ρ)
  | .acos a      => principalArccos (a.eval ρ)
  | .atan a      => Complex.arctan (a.eval ρ)

/-- Recursive domain-definedness guard ruling out poles and Mathlib junk values. -/
def CasExpr.DefinedAt (ρ : Nat → ℂ) : CasExpr → Prop
  | .var _ | .intLit _ | .iUnit | .piConst => True
  | .ratLit _ q  => 0 < q
  | .neg a | .exp a | .abs a | .conj a | .rePart a | .imPart a
  | .sin a | .cos a | .asin a | .acos a => a.DefinedAt ρ
  | .sqrt a      => a.DefinedAt ρ
  | .add a b | .sub a b | .mul a b => a.DefinedAt ρ ∧ b.DefinedAt ρ
  | .div a b     => a.DefinedAt ρ ∧ b.DefinedAt ρ ∧ b.eval ρ ≠ 0
  | .powInt a n  => a.DefinedAt ρ ∧ (0 ≤ n ∨ a.eval ρ ≠ 0)
  | .powRat a p q => a.DefinedAt ρ ∧ 0 < q ∧ (0 < p ∨ a.eval ρ ≠ 0)
  | .cpow a b    => a.DefinedAt ρ ∧ b.DefinedAt ρ ∧ a.eval ρ ≠ 0
  | .log a       => a.DefinedAt ρ ∧ a.eval ρ ≠ 0
  | .arg a       => a.DefinedAt ρ ∧ a.eval ρ ≠ 0
  | .tan a       => a.DefinedAt ρ ∧ Complex.cos (a.eval ρ) ≠ 0
  | .atan a      => a.DefinedAt ρ ∧ a.eval ρ ≠ Complex.I ∧ a.eval ρ ≠ -Complex.I

/-- Stronger interior guard: every logarithm, fractional power, and argument subterm
lies strictly in `Complex.slitPlane` (`ℂ \ (-∞, 0]`), so clockwise vs. counter-clockwise
branch-cut boundary conventions cannot affect the value. -/
def CasExpr.OffBranchCut (ρ : Nat → ℂ) : CasExpr → Prop
  | .var _ | .intLit _ | .iUnit | .piConst => True
  | .ratLit _ q  => 0 < q
  | .neg a | .exp a | .abs a | .conj a | .rePart a | .imPart a
  | .sin a | .cos a => a.OffBranchCut ρ
  | .add a b | .sub a b | .mul a b => a.OffBranchCut ρ ∧ b.OffBranchCut ρ
  | .div a b     => a.OffBranchCut ρ ∧ b.OffBranchCut ρ ∧ b.eval ρ ≠ 0
  | .powInt a n  => a.OffBranchCut ρ ∧ (0 ≤ n ∨ a.eval ρ ≠ 0)
  | .powRat a _ q => a.OffBranchCut ρ ∧ 0 < q ∧ a.eval ρ ∈ Complex.slitPlane
  | .cpow a b    => a.OffBranchCut ρ ∧ b.OffBranchCut ρ ∧ a.eval ρ ∈ Complex.slitPlane
  | .sqrt a      => a.OffBranchCut ρ ∧ a.eval ρ ∈ Complex.slitPlane
  | .log a       => a.OffBranchCut ρ ∧ a.eval ρ ∈ Complex.slitPlane
  | .arg a       => a.OffBranchCut ρ ∧ a.eval ρ ∈ Complex.slitPlane
  | .tan a       => a.OffBranchCut ρ ∧ Complex.cos (a.eval ρ) ≠ 0
  | .asin a | .acos a =>
      a.OffBranchCut ρ ∧ ((a.eval ρ).im ≠ 0 ∨ (-1 < (a.eval ρ).re ∧ (a.eval ρ).re < 1))
  | .atan a      =>
      a.OffBranchCut ρ ∧ ((a.eval ρ).re ≠ 0 ∨ (-1 < (a.eval ρ).im ∧ (a.eval ρ).im < 1))

/-- Environment `ρ` satisfies all variable domain declarations in `Γ`. -/
def EnvSatisfies (Γ : List (Nat × VarDom)) (ρ : Nat → ℂ) : Prop :=
  ∀ p ∈ Γ, p.2.Satisfied (ρ p.1)

/-- A kernel-checked refutation of a CAS simplification `eIn ↦ eOut` under context `Γ`. -/
def RefutesRewrite (Γ : List (Nat × VarDom)) (eIn eOut : CasExpr) : Prop :=
  ∃ ρ : Nat → ℂ,
    EnvSatisfies Γ ρ ∧
    eIn.DefinedAt ρ ∧
    eOut.DefinedAt ρ ∧
    eIn.eval ρ ≠ eOut.eval ρ

/-- Helper: two complex numbers with strictly separated real parts are unequal. -/
theorem complex_ne_of_re_lt {z w : ℂ} (h : z.re < w.re) : z ≠ w := by
  intro hzw
  rw [hzw] at h
  exact lt_irrefl _ h

/-- Helper: two complex numbers with strictly separated imaginary parts are unequal. -/
theorem complex_ne_of_im_lt {z w : ℂ} (h : z.im < w.im) : z ≠ w := by
  intro hzw
  rw [hzw] at h
  exact lt_irrefl _ h

end CasAudit
