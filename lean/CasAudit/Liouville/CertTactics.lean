import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ComputeDegree

/-! # The tactics used by generated certificate files

`poly_deg_le` proves `p.natDegree ≤ d` for an explicit polynomial. `poly_id` proves an identity between explicit polynomials that may contain formal
derivatives and integer casts: differentiate termwise, then `ring`. -/

open Polynomial in
macro "poly_id" : tactic => `(tactic|
  (try simp only [derivative_add, derivative_sub, derivative_neg, derivative_mul,
    derivative_X_pow, derivative_X, derivative_ofNat, derivative_one, derivative_zero,
    derivative_natCast, Nat.cast_ofNat, map_ofNat, Nat.add_one_sub_one, Nat.reduceSub,
    pow_one, pow_zero]
   try push_cast
   try ring
   done))

macro "poly_deg_le" : tactic => `(tactic|
  first | (compute_degree; done) | (compute_degree; norm_num))

/-- Tooth: `poly_id` must not close a false identity. -/
example (h : False) : (Polynomial.X ^ 2 : Polynomial ℚ) = Polynomial.X ^ 2 + 1 := by
  fail_if_success poly_id
  exact h.elim
