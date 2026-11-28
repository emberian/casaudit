import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Derivations on a rational function field

Prescribing the derivative of the indeterminate defines a derivation on the polynomial
ring by the chain rule. The quotient rule extends it to the field of fractions. -/

noncomputable section
namespace CasAudit.Liouville
open Polynomial Differential

variable {F : Type*} [Field F]
local notation "ι" => algebraMap F[X] (RatFunc F)

attribute [local instance 2000] Ring.toIntAlgebra

private def quotientRule (D : Derivation ℤ F[X] F[X]) (p q : F[X]) : RatFunc F :=
  (ι (D p) * ι q - ι p * ι (D q)) / (ι q)^2

private def onFractions (D : Derivation ℤ F[X] F[X]) (x : RatFunc F) : RatFunc F :=
  x.liftOn' (quotientRule D) fun {p q a} hq ha => by
    simp only [quotientRule, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero ha]
    ring

private lemma onFractions_div (D : Derivation ℤ F[X] F[X]) (p q : F[X]) :
    onFractions D (ι p / ι q) = quotientRule D p q :=
  RatFunc.liftOn'_div _ _ _ (by simp [quotientRule]) _

private lemma onFractions_polynomial (D : Derivation ℤ F[X] F[X]) (p : F[X]) :
    onFractions D (ι p) = ι (D p) := by
  simpa [quotientRule] using onFractions_div D p 1

private lemma onFractions_zero (D : Derivation ℤ F[X] F[X]) : onFractions D 0 = 0 := by
  simpa using onFractions_polynomial D 0

private lemma onFractions_add (D : Derivation ℤ F[X] F[X]) (x y : RatFunc F) :
    onFractions D (x + y) = onFractions D x + onFractions D y := by
  induction x using RatFunc.induction_on with | f p q hq
  induction y using RatFunc.induction_on with | f r s hs
  rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hq) (RatFunc.algebraMap_ne_zero hs),
    ← map_mul, ← map_mul, ← map_add, ← map_mul, onFractions_div]
  simp only [onFractions_div, quotientRule, map_add, Derivation.leibniz, smul_eq_mul, map_mul]
  field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero hs]
  ring

private lemma onFractions_mul (D : Derivation ℤ F[X] F[X]) (x y : RatFunc F) :
    onFractions D (x * y) = x * onFractions D y + y * onFractions D x := by
  induction x using RatFunc.induction_on with | f p q hq
  induction y using RatFunc.induction_on with | f r s hs
  rw [div_mul_div_comm, ← map_mul, ← map_mul, onFractions_div]
  simp only [onFractions_div, quotientRule, Derivation.leibniz, smul_eq_mul, map_mul, map_add]
  field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero hs]
  ring

/-- Extend the base derivation with the prescription `X′ = w(X)`. -/
@[reducible] def ratDifferential [Differential F] (w : F[X]) : Differential (RatFunc F) where
  deriv := Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := onFractions (implicitDeriv w)
      map_zero' := onFractions_zero _
      map_add' := onFractions_add _ }) (onFractions_mul _)

lemma deriv_polynomial [Differential F] (w p : F[X]) :
    letI := ratDifferential w
    (ι p)′ = ι (implicitDeriv w p) := by
  change onFractions (implicitDeriv w) (ι p) = _
  exact onFractions_polynomial _ _

lemma ratDifferential_algebra [Differential F] (w : F[X]) :
    letI := ratDifferential w
    DifferentialAlgebra F (RatFunc F) := by
  let := ratDifferential w
  constructor
  intro a
  simpa using deriv_polynomial w (C a)

lemma deriv_X [Differential F] (w : F[X]) :
    letI := ratDifferential w
    (RatFunc.X : RatFunc F)′ = ι w := by
  simpa using deriv_polynomial w X

end CasAudit.Liouville
