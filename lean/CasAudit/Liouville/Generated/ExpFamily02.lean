import CasAudit.Liouville.ExpPoly
import CasAudit.Liouville.CertTactics

/-! # Generated certificates: family instances 40-59

Written by `repros/risch_family.py`; do not edit. Each theorem is the kernel-checked
verdict of the decision procedure in `src/casaudit/risch_exp.py` for one integrand. -/

noncomputable section
namespace CasAudit.Liouville.Generated
open Differential Polynomial CasAudit.Liouville
attribute [local instance 2000] Ring.toIntAlgebra
universe u v
variable (k : Type u) [Field k] [CharZero k]
local instance ordinaryExpFamily02 : Differential (RatFunc k) := ordinary k
local notation "ι" => algebraMap k[X] (RatFunc k)

/-- `∫ (24*x^4 + 40*x^3 + 10*x^2 - 8*x - 4)*exp(2*x^2)/(x^4 + 2*x^3 + x^2) dx`, with `t = exp(x^2)`: elementary, with primitive `(6*x + 4)*exp(2*x^2)/(x^2 + x)`. -/
theorem fam_040 :
    letI := exponentialDifferential k (ι (2 * X : k[X]))
    (∑ j ∈ ({2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (6 * X + 4 : k[X]) / ι (X ^ 2 + X : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (24 * X ^ 4 + 40 * X ^ 3 + 10 * X ^ 2 - 8 * X - 4 : k[X]) / ι (X ^ 4 + 2 * X ^ 3 + X ^ 2 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (2 * X : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (2) (2 * X : k[X]) (4 * X : k[X]) (by poly_id)]
    exact rde_solution (4 * X : k[X]) (24 * X ^ 4 + 40 * X ^ 3 + 10 * X ^ 2 - 8 * X - 4 : k[X]) (X ^ 4 + 2 * X ^ 3 + X ^ 2 : k[X])
      (6 * X + 4 : k[X]) (X ^ 2 + X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) (ne_zero_of_eval (1 : k) (by norm_num)) (by poly_id)

/-- `∫ (-x^5 + x^3 - x^2 + 2*x + 1)*exp(3*x)/(x^4 + 2*x^2 + 1) + (4*x^2 + 1)*exp(2*x)/x dx`, with `t = exp(x)`: no elementary primitive (simple pole obstruction at `j = 2`). -/
theorem fam_041 :
    letI := exponentialDifferential k (ι (1 : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({2, 3} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (4 * X ^ 2 + 1 : k[X]) / ι (X : k[X]) else if j = 3 then ι (-X ^ 5 + X ^ 3 - X ^ 2 + 2 * X + 1 : k[X]) / ι (X ^ 4 + 2 * X ^ 2 + 1 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 2) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (2) (1 : k[X]) (2 : k[X]) (by poly_id)]
  exact rde_unsolvable_of_simple_pole (2 : k[X]) (4 * X ^ 2 + 1 : k[X]) (X : k[X])
      (X : k[X]) (1 : k[X])
      (0 : k[X]) (1 : k[X]) (0 : k[X]) (1 : k[X])
      (-4 * X : k[X]) (1 : k[X]) 1 1 1
      (by norm_num) (by norm_num) (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by rw [show (X : k[X]).natDegree = 1 by compute_degree!]; norm_num)
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)

/-- `∫ (-x^2 + x - 1)*exp(x^3)/x dx`, with `t = exp(x^3)`: no elementary primitive (simple pole obstruction at `j = 1`). -/
theorem fam_042 :
    letI := exponentialDifferential k (ι (3 * X ^ 2 : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (-X ^ 2 + X - 1 : k[X]) / ι (X : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (3 * X ^ 2 : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 1) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (1) (3 * X ^ 2 : k[X]) (3 * X ^ 2 : k[X]) (by poly_id)]
  exact rde_unsolvable_of_simple_pole (3 * X ^ 2 : k[X]) (-X ^ 2 + X - 1 : k[X]) (X : k[X])
      (X : k[X]) (1 : k[X])
      (0 : k[X]) (1 : k[X]) (0 : k[X]) (1 : k[X])
      (-X + 1 : k[X]) (-1 : k[X]) 1 1 1
      (by norm_num) (by norm_num) (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by rw [show (X : k[X]).natDegree = 1 by compute_degree!]; norm_num)
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)

/-- `∫ (4*x^4 + 2*x^2 + 8*x - 4)*exp(x^2)/(x^2 + 2*x + 1) dx`, with `t = exp(x^2)`: elementary, with primitive `(2*x^2 - 2*x + 2)*exp(x^2)/(x + 1)`. -/
theorem fam_043 :
    letI := exponentialDifferential k (ι (2 * X : k[X]))
    (∑ j ∈ ({1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (2 * X ^ 2 - 2 * X + 2 : k[X]) / ι (X + 1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (4 * X ^ 4 + 2 * X ^ 2 + 8 * X - 4 : k[X]) / ι (X ^ 2 + 2 * X + 1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (2 * X : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (1) (2 * X : k[X]) (2 * X : k[X]) (by poly_id)]
    exact rde_solution (2 * X : k[X]) (4 * X ^ 4 + 2 * X ^ 2 + 8 * X - 4 : k[X]) (X ^ 2 + 2 * X + 1 : k[X])
      (2 * X ^ 2 - 2 * X + 2 : k[X]) (X + 1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (6*x^5 - 6*x^3 + 4*x + 2)*exp(2*x^3)/(x^4 + 2*x^3 + x^2) dx`, with `t = exp(x^3)`: no elementary primitive (degree obstruction at `j = 2`). -/
theorem fam_044 :
    letI := exponentialDifferential k (ι (3 * X ^ 2 : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (6 * X ^ 5 - 6 * X ^ 3 + 4 * X + 2 : k[X]) / ι (X ^ 4 + 2 * X ^ 3 + X ^ 2 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (3 * X ^ 2 : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 2) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (2) (3 * X ^ 2 : k[X]) (6 * X ^ 2 : k[X]) (by poly_id)]
  exact rde_unsolvable_of_degree (6 * X ^ 2 : k[X]) (6 * X ^ 5 - 6 * X ^ 3 + 4 * X + 2 : k[X]) (X ^ 4 + 2 * X ^ 3 + X ^ 2 : k[X])
      (X ^ 2 + X : k[X]) (X ^ 2 + X : k[X]) (2 * X + 1 : k[X]) (6 * X ^ 4 + 6 * X ^ 3 - 2 * X - 1 : k[X])
      (X - 1 : k[X]) (-X ^ 2 - 2 * X - 1 : k[X]) (-8 : k[X]) (2 * X + 1 : k[X])
      2 1 4 2
      (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)
      (by compute_degree!) (by poly_deg_le) (by poly_deg_le) (by norm_num)
      (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ exp(-x^3 + 3*x)/x dx`, with `t = exp(-x^3/3 + x)`: no elementary primitive (simple pole obstruction at `j = 3`). -/
theorem fam_045 :
    letI := exponentialDifferential k (ι (-X ^ 2 + 1 : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({3} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 3 then ι (1 : k[X]) / ι (X : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (-X ^ 2 + 1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 3) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (3) (-X ^ 2 + 1 : k[X]) (-3 * X ^ 2 + 3 : k[X]) (by poly_id)]
  exact rde_unsolvable_of_simple_pole (-3 * X ^ 2 + 3 : k[X]) (1 : k[X]) (X : k[X])
      (X : k[X]) (1 : k[X])
      (0 : k[X]) (1 : k[X]) (0 : k[X]) (1 : k[X])
      (0 : k[X]) (1 : k[X]) 1 1 1
      (by norm_num) (by norm_num) (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by rw [show (X : k[X]).natDegree = 1 by compute_degree!]; norm_num)
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)

/-- `∫ (-2*x^4 - 2*x + 2)*exp(2*x^3/3 - 2*x) + (2*x^4 - 2*x^3 + 6*x - 4)*exp(x^3/3 - x) dx`, with `t = exp(-x^3/3 + x)`: elementary, with primitive `(-x^2 - 1)*exp(2*x^3/3 - 2*x) + (2*x^2 - 2*x + 2)*exp(x^3/3 - x)`. -/
theorem fam_046 :
    letI := exponentialDifferential k (ι (-X ^ 2 + 1 : k[X]))
    (∑ j ∈ ({-2, -1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -2 then ι (-X ^ 2 - 1 : k[X]) / ι (1 : k[X]) else if j = -1 then ι (2 * X ^ 2 - 2 * X + 2 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({-2, -1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -2 then ι (-2 * X ^ 4 - 2 * X + 2 : k[X]) / ι (1 : k[X]) else if j = -1 then ι (2 * X ^ 4 - 2 * X ^ 3 + 6 * X - 4 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (-X ^ 2 + 1 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (-2) (-X ^ 2 + 1 : k[X]) (2 * X ^ 2 - 2 : k[X]) (by poly_id)]
    exact rde_solution (2 * X ^ 2 - 2 : k[X]) (-2 * X ^ 4 - 2 * X + 2 : k[X]) (1 : k[X])
      (-X ^ 2 - 1 : k[X]) (1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)
  · rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl]
    rw [rde_scale k (-1) (-X ^ 2 + 1 : k[X]) (X ^ 2 - 1 : k[X]) (by poly_id)]
    exact rde_solution (X ^ 2 - 1 : k[X]) (2 * X ^ 4 - 2 * X ^ 3 + 6 * X - 4 : k[X]) (1 : k[X])
      (2 * X ^ 2 - 2 * X + 2 : k[X]) (1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (-6*x^2 - 7*x - 2)*exp(-2*x)/(x + 1) dx`, with `t = exp(2*x)`: no elementary primitive (simple pole obstruction at `j = -1`). -/
theorem fam_047 :
    letI := exponentialDifferential k (ι (2 : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({-1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (-6 * X ^ 2 - 7 * X - 2 : k[X]) / ι (X + 1 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (2 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) _ _ 1
    (by decide) (j₀ := -1) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (-1) (2 : k[X]) (-2 : k[X]) (by poly_id)]
  exact rde_unsolvable_of_simple_pole (-2 : k[X]) (-6 * X ^ 2 - 7 * X - 2 : k[X]) (X + 1 : k[X])
      (X + 1 : k[X]) (1 : k[X])
      (0 : k[X]) (1 : k[X]) (0 : k[X]) (1 : k[X])
      (-6 * X - 1 : k[X]) (-1 : k[X]) 1 1 1
      (by norm_num) (by norm_num) (by norm_num) (ne_zero_of_eval (0 : k) (by norm_num))
      (by rw [show (X + 1 : k[X]).natDegree = 1 by compute_degree!]; norm_num)
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)

/-- `∫ (3*x + 2)*exp(-2*x^3/3 + 2*x)/(x^2 - 2*x + 1) dx`, with `t = exp(-x^3/3 + x)`: no elementary primitive (degree obstruction at `j = 2`). -/
theorem fam_048 :
    letI := exponentialDifferential k (ι (-X ^ 2 + 1 : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (3 * X + 2 : k[X]) / ι (X ^ 2 - 2 * X + 1 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (-X ^ 2 + 1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 2) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (2) (-X ^ 2 + 1 : k[X]) (-2 * X ^ 2 + 2 : k[X]) (by poly_id)]
  exact rde_unsolvable_of_degree (-2 * X ^ 2 + 2 : k[X]) (3 * X + 2 : k[X]) (X ^ 2 - 2 * X + 1 : k[X])
      (X - 1 : k[X]) (X - 1 : k[X]) (1 : k[X]) (-2 * X ^ 3 + 2 * X ^ 2 + 2 * X - 3 : k[X])
      (0 : k[X]) (-3 * X - 2 : k[X]) (0 : k[X]) (1 : k[X])
      2 1 3 1
      (by norm_num) (ne_zero_of_eval (0 : k) (by norm_num))
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)
      (by compute_degree!) (by poly_deg_le) (by poly_deg_le) (by norm_num)
      (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ 4*x*exp(2*x) dx`, with `t = exp(x)`: elementary, with primitive `(2*x - 1)*exp(2*x)`. -/
theorem fam_049 :
    letI := exponentialDifferential k (ι (1 : k[X]))
    (∑ j ∈ ({2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (2 * X - 1 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (4 * X : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (1 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (2) (1 : k[X]) (2 : k[X]) (by poly_id)]
    exact rde_solution (2 : k[X]) (4 * X : k[X]) (1 : k[X])
      (2 * X - 1 : k[X]) (1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (-x^2 - 2*x + 1)*exp(-x)/(x^3 + 2*x^2 + x) dx`, with `t = exp(-x)`: no elementary primitive (simple pole obstruction at `j = 1`). -/
theorem fam_050 :
    letI := exponentialDifferential k (ι (-1 : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (-X ^ 2 - 2 * X + 1 : k[X]) / ι (X ^ 3 + 2 * X ^ 2 + X : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (-1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 1) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (1) (-1 : k[X]) (-1 : k[X]) (by poly_id)]
  exact rde_unsolvable_of_simple_pole (-1 : k[X]) (-X ^ 2 - 2 * X + 1 : k[X]) (X ^ 3 + 2 * X ^ 2 + X : k[X])
      (X : k[X]) (X ^ 2 + 2 * X + 1 : k[X])
      (0 : k[X]) (1 : k[X]) (-X - 2 : k[X]) (1 : k[X])
      (X + 2 : k[X]) (1 : k[X]) 1 1 1
      (by norm_num) (by norm_num) (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by rw [show (X : k[X]).natDegree = 1 by compute_degree!]; norm_num)
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)

/-- `∫ 2*exp(3*x^2/2)/x^2 dx`, with `t = exp(x^2/2)`: no elementary primitive (degree obstruction at `j = 3`). -/
theorem fam_051 :
    letI := exponentialDifferential k (ι (X : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({3} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 3 then ι (2 : k[X]) / ι (X ^ 2 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 3) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (3) (X : k[X]) (3 * X : k[X]) (by poly_id)]
  exact rde_unsolvable_of_degree (3 * X : k[X]) (2 : k[X]) (X ^ 2 : k[X])
      (X : k[X]) (X : k[X]) (1 : k[X]) (3 * X ^ 2 - 1 : k[X])
      (0 : k[X]) (-2 : k[X]) (0 : k[X]) (1 : k[X])
      2 1 2 0
      (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)
      (by compute_degree!) (by poly_deg_le) (by poly_deg_le) (by norm_num)
      (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ 4*x*exp(x^2) + (4*x^3 + 4*x^2 + 2*x + 1)*exp(-2*x^2)/(x^4 + 2*x^3 + x^2) dx`, with `t = exp(x^2)`: elementary, with primitive `2*exp(x^2) - exp(-2*x^2)/(x^2 + x)`. -/
theorem fam_052 :
    letI := exponentialDifferential k (ι (2 * X : k[X]))
    (∑ j ∈ ({1, -2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (2 : k[X]) / ι (1 : k[X]) else if j = -2 then ι (-1 : k[X]) / ι (X ^ 2 + X : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({1, -2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (4 * X : k[X]) / ι (1 : k[X]) else if j = -2 then ι (4 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1 : k[X]) / ι (X ^ 4 + 2 * X ^ 3 + X ^ 2 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (2 * X : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (1) (2 * X : k[X]) (2 * X : k[X]) (by poly_id)]
    exact rde_solution (2 * X : k[X]) (4 * X : k[X]) (1 : k[X])
      (2 : k[X]) (1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)
  · rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl]
    rw [rde_scale k (-2) (2 * X : k[X]) (-4 * X : k[X]) (by poly_id)]
    exact rde_solution (-4 * X : k[X]) (4 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1 : k[X]) (X ^ 4 + 2 * X ^ 3 + X ^ 2 : k[X])
      (-1 : k[X]) (X ^ 2 + X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) (ne_zero_of_eval (1 : k) (by norm_num)) (by poly_id)

/-- `∫ (-18*x^3 - 10*x^2 + 3)*exp(-2*x^3) + (-4*x^3 - 4)*exp(-x^3)/x^3 dx`, with `t = exp(x^3)`: no elementary primitive (degree obstruction at `j = -1`). -/
theorem fam_053 :
    letI := exponentialDifferential k (ι (3 * X ^ 2 : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({-1, -2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (-4 * X ^ 3 - 4 : k[X]) / ι (X ^ 3 : k[X]) else if j = -2 then ι (-18 * X ^ 3 - 10 * X ^ 2 + 3 : k[X]) / ι (1 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (3 * X ^ 2 : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 2
    (by decide) (j₀ := -1) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (-1) (3 * X ^ 2 : k[X]) (-3 * X ^ 2 : k[X]) (by poly_id)]
  exact rde_unsolvable_of_degree (-3 * X ^ 2 : k[X]) (-4 * X ^ 3 - 4 : k[X]) (X ^ 3 : k[X])
      (X ^ 2 : k[X]) (X : k[X]) (2 : k[X]) (-3 * X ^ 3 - 2 : k[X])
      (4 : k[X]) (4 : k[X]) (0 : k[X]) (1 : k[X])
      3 3 3 0
      (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)
      (by compute_degree!) (by poly_deg_le) (by poly_deg_le) (by norm_num)
      (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ x*exp(-2*x) dx`, with `t = exp(2*x)`: elementary, with primitive `(-x/2 - 1/4)*exp(-2*x)`. -/
theorem fam_054 :
    letI := exponentialDifferential k (ι (2 : k[X]))
    (∑ j ∈ ({-1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (-2 * X - 1 : k[X]) / ι (4 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({-1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (X : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (2 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (-1) (2 : k[X]) (-2 : k[X]) (by poly_id)]
    exact rde_solution (-2 : k[X]) (X : k[X]) (1 : k[X])
      (-2 * X - 1 : k[X]) (4 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (2*x^3 + 5*x^2 + 6*x + 1)*exp(-2*x)/(x^6 + 3*x^4 + 3*x^2 + 1) dx`, with `t = exp(x)`: elementary, with primitive `(-x - 1)*exp(-2*x)/(x^4 + 2*x^2 + 1)`. -/
theorem fam_055 :
    letI := exponentialDifferential k (ι (1 : k[X]))
    (∑ j ∈ ({-2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -2 then ι (-X - 1 : k[X]) / ι (X ^ 4 + 2 * X ^ 2 + 1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({-2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -2 then ι (2 * X ^ 3 + 5 * X ^ 2 + 6 * X + 1 : k[X]) / ι (X ^ 6 + 3 * X ^ 4 + 3 * X ^ 2 + 1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (1 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (-2) (1 : k[X]) (-2 : k[X]) (by poly_id)]
    exact rde_solution (-2 : k[X]) (2 * X ^ 3 + 5 * X ^ 2 + 6 * X + 1 : k[X]) (X ^ 6 + 3 * X ^ 4 + 3 * X ^ 2 + 1 : k[X])
      (-X - 1 : k[X]) (X ^ 4 + 2 * X ^ 2 + 1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (x^2 + 6*x - 2)*exp(6*x)/x^3 dx`, with `t = exp(2*x)`: no elementary primitive (degree obstruction at `j = 3`). -/
theorem fam_056 :
    letI := exponentialDifferential k (ι (2 : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({3} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 3 then ι (X ^ 2 + 6 * X - 2 : k[X]) / ι (X ^ 3 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (2 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 3) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (3) (2 : k[X]) (6 : k[X]) (by poly_id)]
  exact rde_unsolvable_of_degree (6 : k[X]) (X ^ 2 + 6 * X - 2 : k[X]) (X ^ 3 : k[X])
      (X ^ 2 : k[X]) (X : k[X]) (2 : k[X]) (6 * X - 2 : k[X])
      (6 * X + 37 : k[X]) (-2 : k[X]) (0 : k[X]) (1 : k[X])
      3 36 1 0
      (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)
      (by compute_degree!) (by poly_deg_le) (by poly_deg_le) (by norm_num)
      (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ 2*exp(-4*x)/(x + 1) dx`, with `t = exp(2*x)`: no elementary primitive (simple pole obstruction at `j = -2`). -/
theorem fam_057 :
    letI := exponentialDifferential k (ι (2 : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({-2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -2 then ι (2 : k[X]) / ι (X + 1 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (2 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) _ _ 2
    (by decide) (j₀ := -2) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (-2) (2 : k[X]) (-4 : k[X]) (by poly_id)]
  exact rde_unsolvable_of_simple_pole (-4 : k[X]) (2 : k[X]) (X + 1 : k[X])
      (X + 1 : k[X]) (1 : k[X])
      (0 : k[X]) (1 : k[X]) (0 : k[X]) (1 : k[X])
      (0 : k[X]) (1 : k[X]) 1 1 2
      (by norm_num) (by norm_num) (by norm_num) (ne_zero_of_eval (0 : k) (by norm_num))
      (by rw [show (X + 1 : k[X]).natDegree = 1 by compute_degree!]; norm_num)
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)

/-- `∫ (-2*x^3 + x^2 + 2*x - 3)*exp(x^3/3 - x) dx`, with `t = exp(-x^3/3 + x)`: elementary, with primitive `(1 - 2*x)*exp(x^3/3 - x)`. -/
theorem fam_058 :
    letI := exponentialDifferential k (ι (-X ^ 2 + 1 : k[X]))
    (∑ j ∈ ({-1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (-2 * X + 1 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({-1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (-2 * X ^ 3 + X ^ 2 + 2 * X - 3 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (-X ^ 2 + 1 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (-1) (-X ^ 2 + 1 : k[X]) (X ^ 2 - 1 : k[X]) (by poly_id)]
    exact rde_solution (X ^ 2 - 1 : k[X]) (-2 * X ^ 3 + X ^ 2 + 2 * X - 3 : k[X]) (1 : k[X])
      (-2 * X + 1 : k[X]) (1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (-x^7 - 3*x^5 - x^3 - x^2 - 3*x + 3)*exp(2*x)/(x^6 + 3*x^4 + 3*x^2 + 1) dx`, with `t = exp(x)`: elementary, with primitive `(-2*x^5 + x^4 - 4*x^3 + 2*x^2 + 2*x + 5)*exp(2*x)/(4*x^4 + 8*x^2 + 4)`. -/
theorem fam_059 :
    letI := exponentialDifferential k (ι (1 : k[X]))
    (∑ j ∈ ({2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (-2 * X ^ 5 + X ^ 4 - 4 * X ^ 3 + 2 * X ^ 2 + 2 * X + 5 : k[X]) / ι (4 * X ^ 4 + 8 * X ^ 2 + 4 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (-X ^ 7 - 3 * X ^ 5 - X ^ 3 - X ^ 2 - 3 * X + 3 : k[X]) / ι (X ^ 6 + 3 * X ^ 4 + 3 * X ^ 2 + 1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (1 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (2) (1 : k[X]) (2 : k[X]) (by poly_id)]
    exact rde_solution (2 : k[X]) (-X ^ 7 - 3 * X ^ 5 - X ^ 3 - X ^ 2 - 3 * X + 3 : k[X]) (X ^ 6 + 3 * X ^ 4 + 3 * X ^ 2 + 1 : k[X])
      (-2 * X ^ 5 + X ^ 4 - 4 * X ^ 3 + 2 * X ^ 2 + 2 * X + 5 : k[X]) (4 * X ^ 4 + 8 * X ^ 2 + 4 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

end CasAudit.Liouville.Generated
