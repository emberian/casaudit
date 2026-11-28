import CasAudit.Liouville.ExpPoly
import CasAudit.Liouville.CertTactics

/-! # Generated certificates: family instances 60-79

Written by `repros/risch_family.py`; do not edit. Each theorem is the kernel-checked
verdict of the decision procedure in `src/casaudit/risch_exp.py` for one integrand. -/

noncomputable section
namespace CasAudit.Liouville.Generated
open Differential Polynomial CasAudit.Liouville
attribute [local instance 2000] Ring.toIntAlgebra
universe u v
variable (k : Type u) [Field k] [CharZero k]
local instance ordinaryExpFamily03 : Differential (RatFunc k) := ordinary k
local notation "ι" => algebraMap k[X] (RatFunc k)

/-- `∫ 2*exp(x^2)/(x + 1) dx`, with `t = exp(x^2/2)`: no elementary primitive (simple pole obstruction at `j = 2`). -/
theorem fam_060 :
    letI := exponentialDifferential k (ι (X : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (2 : k[X]) / ι (X + 1 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 2) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (2) (X : k[X]) (2 * X : k[X]) (by poly_id)]
  exact rde_unsolvable_of_simple_pole (2 * X : k[X]) (2 : k[X]) (X + 1 : k[X])
      (X + 1 : k[X]) (1 : k[X])
      (0 : k[X]) (1 : k[X]) (0 : k[X]) (1 : k[X])
      (0 : k[X]) (1 : k[X]) 1 1 2
      (by norm_num) (by norm_num) (by norm_num) (ne_zero_of_eval (0 : k) (by norm_num))
      (by rw [show (X + 1 : k[X]).natDegree = 1 by compute_degree!]; norm_num)
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)

/-- `∫ (-3*x^4 - 6*x^3 - 3*x^2 + 6*x)*exp(-x)/(x^6 + 3*x^4 + 3*x^2 + 1) dx`, with `t = exp(-x)`: elementary, with primitive `3*x^2*exp(-x)/(x^4 + 2*x^2 + 1)`. -/
theorem fam_061 :
    letI := exponentialDifferential k (ι (-1 : k[X]))
    (∑ j ∈ ({1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (3 * X ^ 2 : k[X]) / ι (X ^ 4 + 2 * X ^ 2 + 1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (-3 * X ^ 4 - 6 * X ^ 3 - 3 * X ^ 2 + 6 * X : k[X]) / ι (X ^ 6 + 3 * X ^ 4 + 3 * X ^ 2 + 1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (-1 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (1) (-1 : k[X]) (-1 : k[X]) (by poly_id)]
    exact rde_solution (-1 : k[X]) (-3 * X ^ 4 - 6 * X ^ 3 - 3 * X ^ 2 + 6 * X : k[X]) (X ^ 6 + 3 * X ^ 4 + 3 * X ^ 2 + 1 : k[X])
      (3 * X ^ 2 : k[X]) (X ^ 4 + 2 * X ^ 2 + 1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (2*x^4 - x^3 + 6*x^2 - x + 2)*exp(x)/(x^5 + 2*x^3 + x) dx`, with `t = exp(x)`: no elementary primitive (simple pole obstruction at `j = 1`). -/
theorem fam_062 :
    letI := exponentialDifferential k (ι (1 : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (2 * X ^ 4 - X ^ 3 + 6 * X ^ 2 - X + 2 : k[X]) / ι (X ^ 5 + 2 * X ^ 3 + X : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 1) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (1) (1 : k[X]) (1 : k[X]) (by poly_id)]
  exact rde_unsolvable_of_simple_pole (1 : k[X]) (2 * X ^ 4 - X ^ 3 + 6 * X ^ 2 - X + 2 : k[X]) (X ^ 5 + 2 * X ^ 3 + X : k[X])
      (X : k[X]) (X ^ 4 + 2 * X ^ 2 + 1 : k[X])
      (0 : k[X]) (1 : k[X]) (-X ^ 3 - 2 * X : k[X]) (1 : k[X])
      (-2 * X ^ 3 + X ^ 2 - 6 * X + 1 : k[X]) (1 : k[X]) 1 1 2
      (by norm_num) (by norm_num) (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by rw [show (X : k[X]).natDegree = 1 by compute_degree!]; norm_num)
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)

/-- `∫ (6*x - 3)*exp(3*x^3)/(x^2 - 2*x + 1) + (3*x^2 - 3*x + 3)*exp(-x^3)/x dx`, with `t = exp(x^3)`: no elementary primitive (degree obstruction at `j = 3`). -/
theorem fam_063 :
    letI := exponentialDifferential k (ι (3 * X ^ 2 : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({3, -1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 3 then ι (6 * X - 3 : k[X]) / ι (X ^ 2 - 2 * X + 1 : k[X]) else if j = -1 then ι (3 * X ^ 2 - 3 * X + 3 : k[X]) / ι (X : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (3 * X ^ 2 : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 1
    (by decide) (j₀ := 3) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (3) (3 * X ^ 2 : k[X]) (9 * X ^ 2 : k[X]) (by poly_id)]
  exact rde_unsolvable_of_degree (9 * X ^ 2 : k[X]) (6 * X - 3 : k[X]) (X ^ 2 - 2 * X + 1 : k[X])
      (X - 1 : k[X]) (X - 1 : k[X]) (1 : k[X]) (9 * X ^ 3 - 9 * X ^ 2 - 1 : k[X])
      (0 : k[X]) (-6 * X + 3 : k[X]) (0 : k[X]) (1 : k[X])
      2 1 3 1
      (by norm_num) (ne_zero_of_eval (0 : k) (by norm_num))
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)
      (by compute_degree!) (by poly_deg_le) (by poly_deg_le) (by norm_num)
      (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (-3*x^3 + 3*x^2)*exp(-3*x) + (-2*x^2 + 2*x + 1)*exp(-2*x)/x^2 dx`, with `t = exp(-x)`: elementary, with primitive `x^3*exp(-3*x) + (x - 1)*exp(-2*x)/x`. -/
theorem fam_064 :
    letI := exponentialDifferential k (ι (-1 : k[X]))
    (∑ j ∈ ({3, 2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 3 then ι (X ^ 3 : k[X]) / ι (1 : k[X]) else if j = 2 then ι (X - 1 : k[X]) / ι (X : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({3, 2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 3 then ι (-3 * X ^ 3 + 3 * X ^ 2 : k[X]) / ι (1 : k[X]) else if j = 2 then ι (-2 * X ^ 2 + 2 * X + 1 : k[X]) / ι (X ^ 2 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (-1 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (3) (-1 : k[X]) (-3 : k[X]) (by poly_id)]
    exact rde_solution (-3 : k[X]) (-3 * X ^ 3 + 3 * X ^ 2 : k[X]) (1 : k[X])
      (X ^ 3 : k[X]) (1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)
  · rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl]
    rw [rde_scale k (2) (-1 : k[X]) (-2 : k[X]) (by poly_id)]
    exact rde_solution (-2 : k[X]) (-2 * X ^ 2 + 2 * X + 1 : k[X]) (X ^ 2 : k[X])
      (X - 1 : k[X]) (X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) (ne_zero_of_eval (1 : k) (by norm_num)) (by poly_id)

/-- `∫ -x*exp(3*x^2/2) + (-2*x^5 - 2*x^3 + 2)*exp(x^2)/x^2 dx`, with `t = exp(x^2/2)`: no elementary primitive (degree obstruction at `j = 2`). -/
theorem fam_065 :
    letI := exponentialDifferential k (ι (X : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({3, 2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 3 then ι (-X : k[X]) / ι (1 : k[X]) else if j = 2 then ι (-2 * X ^ 5 - 2 * X ^ 3 + 2 : k[X]) / ι (X ^ 2 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 2) (by decide) (by decide) ?_
  rw [ite_eq_right (by decide), ite_eq_left rfl]
  rw [rde_scale k (2) (X : k[X]) (2 * X : k[X]) (by poly_id)]
  exact rde_unsolvable_of_degree (2 * X : k[X]) (-2 * X ^ 5 - 2 * X ^ 3 + 2 : k[X]) (X ^ 2 : k[X])
      (X : k[X]) (X : k[X]) (1 : k[X]) (2 * X ^ 2 - 1 : k[X])
      (-X ^ 3 : k[X]) (-2 : k[X]) (0 : k[X]) (1 : k[X])
      2 1 2 0
      (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)
      (by compute_degree!) (by poly_deg_le) (by poly_deg_le) (by norm_num)
      (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (x - 1)*exp(2*x^3) + (2*x - 1)*exp(3*x^3) dx`, with `t = exp(x^3)`: no elementary primitive (degree obstruction at `j = 2`). -/
theorem fam_066 :
    letI := exponentialDifferential k (ι (3 * X ^ 2 : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({2, 3} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (X - 1 : k[X]) / ι (1 : k[X]) else if j = 3 then ι (2 * X - 1 : k[X]) / ι (1 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (3 * X ^ 2 : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 2) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (2) (3 * X ^ 2 : k[X]) (6 * X ^ 2 : k[X]) (by poly_id)]
  exact rde_unsolvable_of_degree (6 * X ^ 2 : k[X]) (X - 1 : k[X]) (1 : k[X])
      (1 : k[X]) (1 : k[X]) (0 : k[X]) (6 * X ^ 2 : k[X])
      (0 : k[X]) (-X + 1 : k[X]) (1 : k[X]) (0 : k[X])
      1 1 2 1
      (by norm_num) (ne_zero_of_eval (0 : k) (by norm_num))
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)
      (by compute_degree!) (by poly_deg_le) (by poly_deg_le) (by norm_num)
      (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (8*x^2 - 4*x - 2)*exp(2*x^2 + 2*x) + (-12*x^5 + 6*x^4 - 18*x^3 + 3*x^2 - 6*x - 9)*exp(-2*x^2 - 2*x)/(x^4 + 2*x^2 + 1) dx`, with `t = exp(x^2 + x)`: elementary, with primitive `(2*x - 2)*exp(2*x^2 + 2*x) + (3*x^2 - 3*x + 3)*exp(-2*x^2 - 2*x)/(x^2 + 1)`. -/
theorem fam_067 :
    letI := exponentialDifferential k (ι (2 * X + 1 : k[X]))
    (∑ j ∈ ({-2, 2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -2 then ι (3 * X ^ 2 - 3 * X + 3 : k[X]) / ι (X ^ 2 + 1 : k[X]) else if j = 2 then ι (2 * X - 2 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({-2, 2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -2 then ι (-12 * X ^ 5 + 6 * X ^ 4 - 18 * X ^ 3 + 3 * X ^ 2 - 6 * X - 9 : k[X]) / ι (X ^ 4 + 2 * X ^ 2 + 1 : k[X]) else if j = 2 then ι (8 * X ^ 2 - 4 * X - 2 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (2 * X + 1 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (-2) (2 * X + 1 : k[X]) (-4 * X - 2 : k[X]) (by poly_id)]
    exact rde_solution (-4 * X - 2 : k[X]) (-12 * X ^ 5 + 6 * X ^ 4 - 18 * X ^ 3 + 3 * X ^ 2 - 6 * X - 9 : k[X]) (X ^ 4 + 2 * X ^ 2 + 1 : k[X])
      (3 * X ^ 2 - 3 * X + 3 : k[X]) (X ^ 2 + 1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)
  · rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl]
    rw [rde_scale k (2) (2 * X + 1 : k[X]) (4 * X + 2 : k[X]) (by poly_id)]
    exact rde_solution (4 * X + 2 : k[X]) (8 * X ^ 2 - 4 * X - 2 : k[X]) (1 : k[X])
      (2 * X - 2 : k[X]) (1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (x^5 + 2*x^3 - x^2 + 3*x - 1)*exp(x)/(x^4 + 2*x^2 + 1) dx`, with `t = exp(x)`: elementary, with primitive `(x^3 - x^2 + x - 2)*exp(x)/(x^2 + 1)`. -/
theorem fam_068 :
    letI := exponentialDifferential k (ι (1 : k[X]))
    (∑ j ∈ ({1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (X ^ 3 - X ^ 2 + X - 2 : k[X]) / ι (X ^ 2 + 1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (X ^ 5 + 2 * X ^ 3 - X ^ 2 + 3 * X - 1 : k[X]) / ι (X ^ 4 + 2 * X ^ 2 + 1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (1 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (1) (1 : k[X]) (1 : k[X]) (by poly_id)]
    exact rde_solution (1 : k[X]) (X ^ 5 + 2 * X ^ 3 - X ^ 2 + 3 * X - 1 : k[X]) (X ^ 4 + 2 * X ^ 2 + 1 : k[X])
      (X ^ 3 - X ^ 2 + X - 2 : k[X]) (X ^ 2 + 1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ 3*x^2*exp(-2*x^2) + 2*exp(2*x^2)/(x^3 + x^2) dx`, with `t = exp(x^2)`: no elementary primitive (degree obstruction at `j = -2`). -/
theorem fam_069 :
    letI := exponentialDifferential k (ι (2 * X : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({-2, 2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -2 then ι (3 * X ^ 2 : k[X]) / ι (1 : k[X]) else if j = 2 then ι (2 : k[X]) / ι (X ^ 3 + X ^ 2 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (2 * X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 2
    (by decide) (j₀ := -2) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (-2) (2 * X : k[X]) (-4 * X : k[X]) (by poly_id)]
  exact rde_unsolvable_of_degree (-4 * X : k[X]) (3 * X ^ 2 : k[X]) (1 : k[X])
      (1 : k[X]) (1 : k[X]) (0 : k[X]) (-4 * X : k[X])
      (-3 * X : k[X]) (-3 : k[X]) (1 : k[X]) (0 : k[X])
      1 4 1 0
      (by norm_num) (ne_zero_of_eval (0 : k) (by norm_num))
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)
      (by compute_degree!) (by poly_deg_le) (by poly_deg_le) (by norm_num)
      (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (-6*x - 3)*exp(-2*x)/x^2 + (-3*x^3 - 3*x - 2)*exp(-3*x)/x^3 dx`, with `t = exp(-x)`: elementary, with primitive `3*exp(-2*x)/x + (x^2 + 1)*exp(-3*x)/x^2`. -/
theorem fam_070 :
    letI := exponentialDifferential k (ι (-1 : k[X]))
    (∑ j ∈ ({2, 3} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (3 : k[X]) / ι (X : k[X]) else if j = 3 then ι (X ^ 2 + 1 : k[X]) / ι (X ^ 2 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({2, 3} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (-6 * X - 3 : k[X]) / ι (X ^ 2 : k[X]) else if j = 3 then ι (-3 * X ^ 3 - 3 * X - 2 : k[X]) / ι (X ^ 3 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (-1 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (2) (-1 : k[X]) (-2 : k[X]) (by poly_id)]
    exact rde_solution (-2 : k[X]) (-6 * X - 3 : k[X]) (X ^ 2 : k[X])
      (3 : k[X]) (X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) (ne_zero_of_eval (1 : k) (by norm_num)) (by poly_id)
  · rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl]
    rw [rde_scale k (3) (-1 : k[X]) (-3 : k[X]) (by poly_id)]
    exact rde_solution (-3 : k[X]) (-3 * X ^ 3 - 3 * X - 2 : k[X]) (X ^ 3 : k[X])
      (X ^ 2 + 1 : k[X]) (X ^ 2 : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) (ne_zero_of_eval (1 : k) (by norm_num)) (by poly_id)

/-- `∫ (x^7 + 3*x^5 + x^3 - 5*x)*exp(-x^2)/(x^6 + 3*x^4 + 3*x^2 + 1) + (-4*x^4 - 4*x^2 + 1)*exp(2*x^2)/(x^4 + x^2) dx`, with `t = exp(x^2)`: no elementary primitive (simple pole obstruction at `j = 2`). -/
theorem fam_071 :
    letI := exponentialDifferential k (ι (2 * X : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({-1, 2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (X ^ 7 + 3 * X ^ 5 + X ^ 3 - 5 * X : k[X]) / ι (X ^ 6 + 3 * X ^ 4 + 3 * X ^ 2 + 1 : k[X]) else if j = 2 then ι (-4 * X ^ 4 - 4 * X ^ 2 + 1 : k[X]) / ι (X ^ 4 + X ^ 2 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (2 * X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 1
    (by decide) (j₀ := 2) (by decide) (by decide) ?_
  rw [ite_eq_right (by decide), ite_eq_left rfl]
  rw [rde_scale k (2) (2 * X : k[X]) (4 * X : k[X]) (by poly_id)]
  exact rde_unsolvable_of_simple_pole (4 * X : k[X]) (-4 * X ^ 4 - 4 * X ^ 2 + 1 : k[X]) (X ^ 4 + X ^ 2 : k[X])
      (X ^ 2 + 1 : k[X]) (X ^ 2 : k[X])
      (2 : k[X]) (-X : k[X]) (1 : k[X]) (-1 : k[X])
      (4 * X ^ 2 : k[X]) (1 : k[X]) 2 1 1
      (by norm_num) (by norm_num) (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by rw [show (X ^ 2 + 1 : k[X]).natDegree = 2 by compute_degree!]; norm_num)
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)

/-- `∫ (2*x - 1)*exp(2*x^3) dx`, with `t = exp(x^3)`: no elementary primitive (degree obstruction at `j = 2`). -/
theorem fam_072 :
    letI := exponentialDifferential k (ι (3 * X ^ 2 : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (2 * X - 1 : k[X]) / ι (1 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (3 * X ^ 2 : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 2) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (2) (3 * X ^ 2 : k[X]) (6 * X ^ 2 : k[X]) (by poly_id)]
  exact rde_unsolvable_of_degree (6 * X ^ 2 : k[X]) (2 * X - 1 : k[X]) (1 : k[X])
      (1 : k[X]) (1 : k[X]) (0 : k[X]) (6 * X ^ 2 : k[X])
      (0 : k[X]) (-2 * X + 1 : k[X]) (1 : k[X]) (0 : k[X])
      1 1 2 1
      (by norm_num) (ne_zero_of_eval (0 : k) (by norm_num))
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)
      (by compute_degree!) (by poly_deg_le) (by poly_deg_le) (by norm_num)
      (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (-4*x^3 - 2*x^2 + 2*x + 3)*exp(-x^2)/(x^2 + 2*x + 1) dx`, with `t = exp(-x^2)`: elementary, with primitive `(2*x - 1)*exp(-x^2)/(x + 1)`. -/
theorem fam_073 :
    letI := exponentialDifferential k (ι (-2 * X : k[X]))
    (∑ j ∈ ({1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (2 * X - 1 : k[X]) / ι (X + 1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (-4 * X ^ 3 - 2 * X ^ 2 + 2 * X + 3 : k[X]) / ι (X ^ 2 + 2 * X + 1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (-2 * X : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (1) (-2 * X : k[X]) (-2 * X : k[X]) (by poly_id)]
    exact rde_solution (-2 * X : k[X]) (-4 * X ^ 3 - 2 * X ^ 2 + 2 * X + 3 : k[X]) (X ^ 2 + 2 * X + 1 : k[X])
      (2 * X - 1 : k[X]) (X + 1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (-x^6 + 9*x^5 - 3*x^4 + 9*x^3 - 12*x^2 + 2)*exp(x^3)/(x^6 + 3*x^4 + 3*x^2 + 1) dx`, with `t = exp(x^3)`: no elementary primitive (degree obstruction at `j = 1`). -/
theorem fam_074 :
    letI := exponentialDifferential k (ι (3 * X ^ 2 : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (-X ^ 6 + 9 * X ^ 5 - 3 * X ^ 4 + 9 * X ^ 3 - 12 * X ^ 2 + 2 : k[X]) / ι (X ^ 6 + 3 * X ^ 4 + 3 * X ^ 2 + 1 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (3 * X ^ 2 : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 1) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (1) (3 * X ^ 2 : k[X]) (3 * X ^ 2 : k[X]) (by poly_id)]
  exact rde_unsolvable_of_degree (3 * X ^ 2 : k[X]) (-X ^ 6 + 9 * X ^ 5 - 3 * X ^ 4 + 9 * X ^ 3 - 12 * X ^ 2 + 2 : k[X]) (X ^ 6 + 3 * X ^ 4 + 3 * X ^ 2 + 1 : k[X])
      (X ^ 4 + 2 * X ^ 2 + 1 : k[X]) (X ^ 2 + 1 : k[X]) (4 * X : k[X]) (3 * X ^ 4 + 3 * X ^ 2 - 4 * X : k[X])
      (-X ^ 2 + 9 * X - 2 : k[X]) (2 * X ^ 3 + 3 * X ^ 2 + 6 * X + 3 : k[X]) (6 : k[X]) (-X : k[X])
      6 3 4 3
      (by norm_num) (ne_zero_of_eval (0 : k) (by norm_num))
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)
      (by compute_degree!) (by poly_deg_le) (by poly_deg_le) (by norm_num)
      (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ -exp(-3*x^2)/x dx`, with `t = exp(-x^2)`: no elementary primitive (simple pole obstruction at `j = 3`). -/
theorem fam_075 :
    letI := exponentialDifferential k (ι (-2 * X : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({3} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 3 then ι (-1 : k[X]) / ι (X : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (-2 * X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 3) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (3) (-2 * X : k[X]) (-6 * X : k[X]) (by poly_id)]
  exact rde_unsolvable_of_simple_pole (-6 * X : k[X]) (-1 : k[X]) (X : k[X])
      (X : k[X]) (1 : k[X])
      (0 : k[X]) (1 : k[X]) (0 : k[X]) (1 : k[X])
      (0 : k[X]) (-1 : k[X]) 1 1 1
      (by norm_num) (by norm_num) (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by rw [show (X : k[X]).natDegree = 1 by compute_degree!]; norm_num)
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)

/-- `∫ (x^4 + 3*x^2)*exp(x^2/2) + (4*x^2 + 4*x + 2)*exp(x^2) dx`, with `t = exp(x^2/2)`: elementary, with primitive `x^3*exp(x^2/2) + (2*x + 2)*exp(x^2)`. -/
theorem fam_076 :
    letI := exponentialDifferential k (ι (X : k[X]))
    (∑ j ∈ ({1, 2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (X ^ 3 : k[X]) / ι (1 : k[X]) else if j = 2 then ι (2 * X + 2 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({1, 2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (X ^ 4 + 3 * X ^ 2 : k[X]) / ι (1 : k[X]) else if j = 2 then ι (4 * X ^ 2 + 4 * X + 2 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (X : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (1) (X : k[X]) (X : k[X]) (by poly_id)]
    exact rde_solution (X : k[X]) (X ^ 4 + 3 * X ^ 2 : k[X]) (1 : k[X])
      (X ^ 3 : k[X]) (1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)
  · rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl]
    rw [rde_scale k (2) (X : k[X]) (2 * X : k[X]) (by poly_id)]
    exact rde_solution (2 * X : k[X]) (4 * X ^ 2 + 4 * X + 2 : k[X]) (1 : k[X])
      (2 * X + 2 : k[X]) (1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (3*x^2 - x + 1)*exp(3*x^2/2) + (6*x^4 + 9*x^2 + 4)*exp(x^2)/(x^2 + 1) dx`, with `t = exp(x^2/2)`: no elementary primitive (simple pole obstruction at `j = 2`). -/
theorem fam_077 :
    letI := exponentialDifferential k (ι (X : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({2, 3} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (6 * X ^ 4 + 9 * X ^ 2 + 4 : k[X]) / ι (X ^ 2 + 1 : k[X]) else if j = 3 then ι (3 * X ^ 2 - X + 1 : k[X]) / ι (1 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 2) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (2) (X : k[X]) (2 * X : k[X]) (by poly_id)]
  exact rde_unsolvable_of_simple_pole (2 * X : k[X]) (6 * X ^ 4 + 9 * X ^ 2 + 4 : k[X]) (X ^ 2 + 1 : k[X])
      (X ^ 2 + 1 : k[X]) (1 : k[X])
      (2 : k[X]) (-X : k[X]) (0 : k[X]) (1 : k[X])
      (-6 * X ^ 2 - 3 : k[X]) (1 : k[X]) 2 1 1
      (by norm_num) (by norm_num) (by norm_num) (ne_zero_of_eval (0 : k) (by norm_num))
      (by rw [show (X ^ 2 + 1 : k[X]).natDegree = 2 by compute_degree!]; norm_num)
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)

/-- `∫ (2*x^2 - 2*x + 2)*exp(2*x)/(x^2 - 2*x + 1) + (x^2 - x + 1)*exp(-x)/x^2 dx`, with `t = exp(x)`: no elementary primitive (degree obstruction at `j = 2`). -/
theorem fam_078 :
    letI := exponentialDifferential k (ι (1 : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({2, -1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (2 * X ^ 2 - 2 * X + 2 : k[X]) / ι (X ^ 2 - 2 * X + 1 : k[X]) else if j = -1 then ι (X ^ 2 - X + 1 : k[X]) / ι (X ^ 2 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) _ _ 1
    (by decide) (j₀ := 2) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (2) (1 : k[X]) (2 : k[X]) (by poly_id)]
  exact rde_unsolvable_of_degree (2 : k[X]) (2 * X ^ 2 - 2 * X + 2 : k[X]) (X ^ 2 - 2 * X + 1 : k[X])
      (X - 1 : k[X]) (X - 1 : k[X]) (1 : k[X]) (2 * X - 3 : k[X])
      (X : k[X]) (-3 : k[X]) (0 : k[X]) (1 : k[X])
      2 1 1 0
      (by norm_num) (ne_zero_of_eval (0 : k) (by norm_num))
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)
      (by compute_degree!) (by poly_deg_le) (by poly_deg_le) (by norm_num)
      (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (-2*x^2 - 2*x - 1)*exp(x^2) dx`, with `t = exp(-x^2)`: elementary, with primitive `(-x - 1)*exp(x^2)`. -/
theorem fam_079 :
    letI := exponentialDifferential k (ι (-2 * X : k[X]))
    (∑ j ∈ ({-1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (-X - 1 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({-1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (-2 * X ^ 2 - 2 * X - 1 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (-2 * X : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (-1) (-2 * X : k[X]) (2 * X : k[X]) (by poly_id)]
    exact rde_solution (2 * X : k[X]) (-2 * X ^ 2 - 2 * X - 1 : k[X]) (1 : k[X])
      (-X - 1 : k[X]) (1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

end CasAudit.Liouville.Generated
