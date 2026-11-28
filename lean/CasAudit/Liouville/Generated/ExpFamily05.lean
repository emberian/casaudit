import CasAudit.Liouville.ExpPoly
import CasAudit.Liouville.CertTactics

/-! # Generated certificates: family instances 100-119

Written by `repros/risch_family.py`; do not edit. Each theorem is the kernel-checked
verdict of the decision procedure in `src/casaudit/risch_exp.py` for one integrand. -/

noncomputable section
namespace CasAudit.Liouville.Generated
open Differential Polynomial CasAudit.Liouville
attribute [local instance 2000] Ring.toIntAlgebra
universe u v
variable (k : Type u) [Field k] [CharZero k]
local instance ordinaryExpFamily05 : Differential (RatFunc k) := ordinary k
local notation "ι" => algebraMap k[X] (RatFunc k)

/-- `∫ (-3*x^3 + 3*x - 2)*exp(-x^3 + 3*x)/x^3 dx`, with `t = exp(-x^3/3 + x)`: elementary, with primitive `exp(-x^3 + 3*x)/x^2`. -/
theorem fam_100 :
    letI := exponentialDifferential k (ι (-X ^ 2 + 1 : k[X]))
    (∑ j ∈ ({3} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 3 then ι (1 : k[X]) / ι (X ^ 2 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({3} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 3 then ι (-3 * X ^ 3 + 3 * X - 2 : k[X]) / ι (X ^ 3 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (-X ^ 2 + 1 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (3) (-X ^ 2 + 1 : k[X]) (-3 * X ^ 2 + 3 : k[X]) (by poly_id)]
    exact rde_solution (-3 * X ^ 2 + 3 : k[X]) (-3 * X ^ 3 + 3 * X - 2 : k[X]) (X ^ 3 : k[X])
      (1 : k[X]) (X ^ 2 : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) (ne_zero_of_eval (1 : k) (by norm_num)) (by poly_id)

/-- `∫ (8*x^4 + 4*x^3 - 2*x^2 + 10*x + 2)*exp(x^2)/(x^3 + 2*x^2 + x) dx`, with `t = exp(x^2)`: no elementary primitive (simple pole obstruction at `j = 1`). -/
theorem fam_101 :
    letI := exponentialDifferential k (ι (2 * X : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (8 * X ^ 4 + 4 * X ^ 3 - 2 * X ^ 2 + 10 * X + 2 : k[X]) / ι (X ^ 3 + 2 * X ^ 2 + X : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (2 * X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 1) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (1) (2 * X : k[X]) (2 * X : k[X]) (by poly_id)]
  exact rde_unsolvable_of_simple_pole (2 * X : k[X]) (8 * X ^ 4 + 4 * X ^ 3 - 2 * X ^ 2 + 10 * X + 2 : k[X]) (X ^ 3 + 2 * X ^ 2 + X : k[X])
      (X : k[X]) (X ^ 2 + 2 * X + 1 : k[X])
      (0 : k[X]) (1 : k[X]) (-X - 2 : k[X]) (1 : k[X])
      (-8 * X ^ 3 - 4 * X ^ 2 + 2 * X - 10 : k[X]) (1 : k[X]) 1 1 2
      (by norm_num) (by norm_num) (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by rw [show (X : k[X]).natDegree = 1 by compute_degree!]; norm_num)
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)

/-- `∫ (6*x - 3)*exp(-x^2)/(x^2 + x) dx`, with `t = exp(x^2/2)`: no elementary primitive (simple pole obstruction at `j = -2`). -/
theorem fam_102 :
    letI := exponentialDifferential k (ι (X : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({-2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -2 then ι (6 * X - 3 : k[X]) / ι (X ^ 2 + X : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 2
    (by decide) (j₀ := -2) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (-2) (X : k[X]) (-2 * X : k[X]) (by poly_id)]
  exact rde_unsolvable_of_simple_pole (-2 * X : k[X]) (6 * X - 3 : k[X]) (X ^ 2 + X : k[X])
      (X ^ 2 + X : k[X]) (1 : k[X])
      (-4 : k[X]) (2 * X + 1 : k[X]) (0 : k[X]) (1 : k[X])
      (12 : k[X]) (-2 * X - 3 : k[X]) 1 1 9
      (by norm_num) (by norm_num) (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by rw [show (X ^ 2 + X : k[X]).natDegree = 2 by compute_degree!]; norm_num)
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)

/-- `∫ (18*x^4 + 6*x)*exp(2*x^3) dx`, with `t = exp(x^3)`: elementary, with primitive `3*x^2*exp(2*x^3)`. -/
theorem fam_103 :
    letI := exponentialDifferential k (ι (3 * X ^ 2 : k[X]))
    (∑ j ∈ ({2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (3 * X ^ 2 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (18 * X ^ 4 + 6 * X : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (3 * X ^ 2 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (2) (3 * X ^ 2 : k[X]) (6 * X ^ 2 : k[X]) (by poly_id)]
    exact rde_solution (6 * X ^ 2 : k[X]) (18 * X ^ 4 + 6 * X : k[X]) (1 : k[X])
      (3 * X ^ 2 : k[X]) (1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (6*x^4 + 6*x^3 + 4*x^2 + 4*x + 2)*exp(3*x^2/2)/(x + 1) dx`, with `t = exp(x^2/2)`: no elementary primitive (simple pole obstruction at `j = 3`). -/
theorem fam_104 :
    letI := exponentialDifferential k (ι (X : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({3} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 3 then ι (6 * X ^ 4 + 6 * X ^ 3 + 4 * X ^ 2 + 4 * X + 2 : k[X]) / ι (X + 1 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 3) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (3) (X : k[X]) (3 * X : k[X]) (by poly_id)]
  exact rde_unsolvable_of_simple_pole (3 * X : k[X]) (6 * X ^ 4 + 6 * X ^ 3 + 4 * X ^ 2 + 4 * X + 2 : k[X]) (X + 1 : k[X])
      (X + 1 : k[X]) (1 : k[X])
      (0 : k[X]) (1 : k[X]) (0 : k[X]) (1 : k[X])
      (-6 * X ^ 3 - 4 * X : k[X]) (1 : k[X]) 1 1 2
      (by norm_num) (by norm_num) (by norm_num) (ne_zero_of_eval (0 : k) (by norm_num))
      (by rw [show (X + 1 : k[X]).natDegree = 1 by compute_degree!]; norm_num)
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)

/-- `∫ 2*x^2*exp(x^2/2)/(x^2 - 2*x + 1) dx`, with `t = exp(x^2/2)`: no elementary primitive (degree obstruction at `j = 1`). -/
theorem fam_105 :
    letI := exponentialDifferential k (ι (X : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (2 * X ^ 2 : k[X]) / ι (X ^ 2 - 2 * X + 1 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 1) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (1) (X : k[X]) (X : k[X]) (by poly_id)]
  exact rde_unsolvable_of_degree (X : k[X]) (2 * X ^ 2 : k[X]) (X ^ 2 - 2 * X + 1 : k[X])
      (X - 1 : k[X]) (X - 1 : k[X]) (1 : k[X]) (X ^ 2 - X - 1 : k[X])
      (2 : k[X]) (-2 * X - 2 : k[X]) (0 : k[X]) (1 : k[X])
      2 1 2 1
      (by norm_num) (ne_zero_of_eval (0 : k) (by norm_num))
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)
      (by compute_degree!) (by poly_deg_le) (by poly_deg_le) (by norm_num)
      (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (-4*x^2 - 6*x - 1)*exp(-2*x^2 - 2*x) dx`, with `t = exp(x^2 + x)`: elementary, with primitive `(x + 1)*exp(-2*x^2 - 2*x)`. -/
theorem fam_106 :
    letI := exponentialDifferential k (ι (2 * X + 1 : k[X]))
    (∑ j ∈ ({-2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -2 then ι (X + 1 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({-2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -2 then ι (-4 * X ^ 2 - 6 * X - 1 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (2 * X + 1 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (-2) (2 * X + 1 : k[X]) (-4 * X - 2 : k[X]) (by poly_id)]
    exact rde_solution (-4 * X - 2 : k[X]) (-4 * X ^ 2 - 6 * X - 1 : k[X]) (1 : k[X])
      (X + 1 : k[X]) (1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (12*x^2 + 19*x + 8)*exp(4*x)/(x^3 + 2*x^2 + x) dx`, with `t = exp(2*x)`: no elementary primitive (simple pole obstruction at `j = 2`). -/
theorem fam_107 :
    letI := exponentialDifferential k (ι (2 : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (12 * X ^ 2 + 19 * X + 8 : k[X]) / ι (X ^ 3 + 2 * X ^ 2 + X : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (2 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) _ _ 0
    (by decide) (j₀ := 2) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (2) (2 : k[X]) (4 : k[X]) (by poly_id)]
  exact rde_unsolvable_of_simple_pole (4 : k[X]) (12 * X ^ 2 + 19 * X + 8 : k[X]) (X ^ 3 + 2 * X ^ 2 + X : k[X])
      (X : k[X]) (X ^ 2 + 2 * X + 1 : k[X])
      (0 : k[X]) (1 : k[X]) (-X - 2 : k[X]) (1 : k[X])
      (-12 * X - 19 : k[X]) (1 : k[X]) 1 1 8
      (by norm_num) (by norm_num) (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by rw [show (X : k[X]).natDegree = 1 by compute_degree!]; norm_num)
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)

/-- `∫ (2*x^2 + 2)*exp(2*x) dx`, with `t = exp(x)`: elementary, with primitive `(x^2 - x + 3/2)*exp(2*x)`. -/
theorem fam_108 :
    letI := exponentialDifferential k (ι (1 : k[X]))
    (∑ j ∈ ({2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (2 * X ^ 2 - 2 * X + 3 : k[X]) / ι (2 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (2 * X ^ 2 + 2 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (1 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (2) (1 : k[X]) (2 : k[X]) (by poly_id)]
    exact rde_solution (2 : k[X]) (2 * X ^ 2 + 2 : k[X]) (1 : k[X])
      (2 * X ^ 2 - 2 * X + 3 : k[X]) (2 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (4*x^2 - 4*x - 2)*exp(2*x^2)/(x^3 - 3*x^2 + 3*x - 1) dx`, with `t = exp(-x^2)`: elementary, with primitive `exp(2*x^2)/(x^2 - 2*x + 1)`. -/
theorem fam_109 :
    letI := exponentialDifferential k (ι (-2 * X : k[X]))
    (∑ j ∈ ({-2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -2 then ι (1 : k[X]) / ι (X ^ 2 - 2 * X + 1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({-2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -2 then ι (4 * X ^ 2 - 4 * X - 2 : k[X]) / ι (X ^ 3 - 3 * X ^ 2 + 3 * X - 1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (-2 * X : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (-2) (-2 * X : k[X]) (4 * X : k[X]) (by poly_id)]
    exact rde_solution (4 * X : k[X]) (4 * X ^ 2 - 4 * X - 2 : k[X]) (X ^ 3 - 3 * X ^ 2 + 3 * X - 1 : k[X])
      (1 : k[X]) (X ^ 2 - 2 * X + 1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (-x^7 - 3*x^5 + 4*x^4 - 5*x^3 - 8*x^2 + 5*x + 4)*exp(x^2/2)/(x^6 + 3*x^4 + 3*x^2 + 1) dx`, with `t = exp(x^2/2)`: elementary, with primitive `(-x^4 - 2*x^2 + 4*x - 3)*exp(x^2/2)/(x^4 + 2*x^2 + 1)`. -/
theorem fam_110 :
    letI := exponentialDifferential k (ι (X : k[X]))
    (∑ j ∈ ({1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (-X ^ 4 - 2 * X ^ 2 + 4 * X - 3 : k[X]) / ι (X ^ 4 + 2 * X ^ 2 + 1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 1 then ι (-X ^ 7 - 3 * X ^ 5 + 4 * X ^ 4 - 5 * X ^ 3 - 8 * X ^ 2 + 5 * X + 4 : k[X]) / ι (X ^ 6 + 3 * X ^ 4 + 3 * X ^ 2 + 1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (X : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (1) (X : k[X]) (X : k[X]) (by poly_id)]
    exact rde_solution (X : k[X]) (-X ^ 7 - 3 * X ^ 5 + 4 * X ^ 4 - 5 * X ^ 3 - 8 * X ^ 2 + 5 * X + 4 : k[X]) (X ^ 6 + 3 * X ^ 4 + 3 * X ^ 2 + 1 : k[X])
      (-X ^ 4 - 2 * X ^ 2 + 4 * X - 3 : k[X]) (X ^ 4 + 2 * X ^ 2 + 1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ exp(-x^2)/(x^2 + x) dx`, with `t = exp(x^2)`: no elementary primitive (simple pole obstruction at `j = -1`). -/
theorem fam_111 :
    letI := exponentialDifferential k (ι (2 * X : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({-1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (1 : k[X]) / ι (X ^ 2 + X : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (2 * X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 1
    (by decide) (j₀ := -1) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (-1) (2 * X : k[X]) (-2 * X : k[X]) (by poly_id)]
  exact rde_unsolvable_of_simple_pole (-2 * X : k[X]) (1 : k[X]) (X ^ 2 + X : k[X])
      (X ^ 2 + X : k[X]) (1 : k[X])
      (-4 : k[X]) (2 * X + 1 : k[X]) (0 : k[X]) (1 : k[X])
      (0 : k[X]) (1 : k[X]) 1 1 1
      (by norm_num) (by norm_num) (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by rw [show (X ^ 2 + X : k[X]).natDegree = 2 by compute_degree!]; norm_num)
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)

/-- `∫ 3*exp(3*x) dx`, with `t = exp(x)`: elementary, with primitive `exp(3*x)`. -/
theorem fam_112 :
    letI := exponentialDifferential k (ι (1 : k[X]))
    (∑ j ∈ ({3} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 3 then ι (1 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({3} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 3 then ι (3 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (1 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (3) (1 : k[X]) (3 : k[X]) (by poly_id)]
    exact rde_solution (3 : k[X]) (3 : k[X]) (1 : k[X])
      (1 : k[X]) (1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (2*x^2 - 4*x + 4)*exp(-2*x) dx`, with `t = exp(2*x)`: elementary, with primitive `(-x^2 + x - 3/2)*exp(-2*x)`. -/
theorem fam_113 :
    letI := exponentialDifferential k (ι (2 : k[X]))
    (∑ j ∈ ({-1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (-2 * X ^ 2 + 2 * X - 3 : k[X]) / ι (2 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({-1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (2 * X ^ 2 - 4 * X + 4 : k[X]) / ι (1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (2 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (-1) (2 : k[X]) (-2 : k[X]) (by poly_id)]
    exact rde_solution (-2 : k[X]) (2 * X ^ 2 - 4 * X + 4 : k[X]) (1 : k[X])
      (-2 * X ^ 2 + 2 * X - 3 : k[X]) (2 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (2*x + 2)*exp(-2*x^2)/x^3 dx`, with `t = exp(x^2)`: no elementary primitive (degree obstruction at `j = -2`). -/
theorem fam_114 :
    letI := exponentialDifferential k (ι (2 * X : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({-2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -2 then ι (2 * X + 2 : k[X]) / ι (X ^ 3 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (2 * X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 2
    (by decide) (j₀ := -2) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (-2) (2 * X : k[X]) (-4 * X : k[X]) (by poly_id)]
  exact rde_unsolvable_of_degree (-4 * X : k[X]) (2 * X + 2 : k[X]) (X ^ 3 : k[X])
      (X ^ 2 : k[X]) (X : k[X]) (2 : k[X]) (-4 * X ^ 2 - 2 : k[X])
      (0 : k[X]) (-2 * X - 2 : k[X]) (0 : k[X]) (1 : k[X])
      3 1 2 1
      (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)
      (by compute_degree!) (by poly_deg_le) (by poly_deg_le) (by norm_num)
      (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

/-- `∫ (-12*x^3 - 2*x^2 + 7*x - 3)*exp(-2*x^2 - 2*x)/(x^3 - 3*x^2 + 3*x - 1) + (-8*x^3 + 2*x + 2)*exp(-x^2 - x)/x^2 dx`, with `t = exp(x^2 + x)`: elementary, with primitive `(3*x + 2)*exp(-2*x^2 - 2*x)/(x^2 - 2*x + 1) + (4*x - 2)*exp(-x^2 - x)/x`. -/
theorem fam_115 :
    letI := exponentialDifferential k (ι (2 * X + 1 : k[X]))
    (∑ j ∈ ({-2, -1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -2 then ι (3 * X + 2 : k[X]) / ι (X ^ 2 - 2 * X + 1 : k[X]) else if j = -1 then ι (4 * X - 2 : k[X]) / ι (X : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({-2, -1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -2 then ι (-12 * X ^ 3 - 2 * X ^ 2 + 7 * X - 3 : k[X]) / ι (X ^ 3 - 3 * X ^ 2 + 3 * X - 1 : k[X]) else if j = -1 then ι (-8 * X ^ 3 + 2 * X + 2 : k[X]) / ι (X ^ 2 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (2 * X + 1 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (-2) (2 * X + 1 : k[X]) (-4 * X - 2 : k[X]) (by poly_id)]
    exact rde_solution (-4 * X - 2 : k[X]) (-12 * X ^ 3 - 2 * X ^ 2 + 7 * X - 3 : k[X]) (X ^ 3 - 3 * X ^ 2 + 3 * X - 1 : k[X])
      (3 * X + 2 : k[X]) (X ^ 2 - 2 * X + 1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)
  · rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl]
    rw [rde_scale k (-1) (2 * X + 1 : k[X]) (-2 * X - 1 : k[X]) (by poly_id)]
    exact rde_solution (-2 * X - 1 : k[X]) (-8 * X ^ 3 + 2 * X + 2 : k[X]) (X ^ 2 : k[X])
      (4 * X - 2 : k[X]) (X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) (ne_zero_of_eval (1 : k) (by norm_num)) (by poly_id)

/-- `∫ (x^4 + 3*x^3 + 2*x^2 - 3*x - 1)*exp(-x)/(x^4 + 2*x^3 + x^2) dx`, with `t = exp(x)`: elementary, with primitive `(-x^2 - 2*x + 1)*exp(-x)/(x^2 + x)`. -/
theorem fam_116 :
    letI := exponentialDifferential k (ι (1 : k[X]))
    (∑ j ∈ ({-1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (-X ^ 2 - 2 * X + 1 : k[X]) / ι (X ^ 2 + X : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({-1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 - 3 * X - 1 : k[X]) / ι (X ^ 4 + 2 * X ^ 3 + X ^ 2 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (1 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (-1) (1 : k[X]) (-1 : k[X]) (by poly_id)]
    exact rde_solution (-1 : k[X]) (X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 - 3 * X - 1 : k[X]) (X ^ 4 + 2 * X ^ 3 + X ^ 2 : k[X])
      (-X ^ 2 - 2 * X + 1 : k[X]) (X ^ 2 + X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) (ne_zero_of_eval (1 : k) (by norm_num)) (by poly_id)

/-- `∫ (4*x - 2)*exp(x^2) + (2*x^2 + 2)*exp(-2*x^2)/(x^3 + x^2) dx`, with `t = exp(-x^2)`: no elementary primitive (simple pole obstruction at `j = 2`). -/
theorem fam_117 :
    letI := exponentialDifferential k (ι (-2 * X : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({2, -1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = 2 then ι (2 * X ^ 2 + 2 : k[X]) / ι (X ^ 3 + X ^ 2 : k[X]) else if j = -1 then ι (4 * X - 2 : k[X]) / ι (1 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by
  refine exp_poly_no_elementary k (-2 * X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) _ _ 1
    (by decide) (j₀ := 2) (by decide) (by decide) ?_
  rw [ite_eq_left rfl]
  rw [rde_scale k (2) (-2 * X : k[X]) (-4 * X : k[X]) (by poly_id)]
  exact rde_unsolvable_of_simple_pole (-4 * X : k[X]) (2 * X ^ 2 + 2 : k[X]) (X ^ 3 + X ^ 2 : k[X])
      (X + 1 : k[X]) (X ^ 2 : k[X])
      (0 : k[X]) (1 : k[X]) (-X + 1 : k[X]) (1 : k[X])
      (-2 * X + 2 : k[X]) (1 : k[X]) 1 1 4
      (by norm_num) (by norm_num) (by norm_num) (ne_zero_of_eval (1 : k) (by norm_num))
      (by rw [show (X + 1 : k[X]).natDegree = 1 by compute_degree!]; norm_num)
      (by poly_id) (by poly_id) (by poly_id) (by poly_id)

/-- `∫ (-4*x^4 - 2*x^3 + 2*x + 1)*exp(-x^2)/(x^4 + 2*x^3 + x^2) dx`, with `t = exp(x^2)`: elementary, with primitive `(2*x - 1)*exp(-x^2)/(x^2 + x)`. -/
theorem fam_118 :
    letI := exponentialDifferential k (ι (2 * X : k[X]))
    (∑ j ∈ ({-1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (2 * X - 1 : k[X]) / ι (X ^ 2 + X : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({-1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (-4 * X ^ 4 - 2 * X ^ 3 + 2 * X + 1 : k[X]) / ι (X ^ 4 + 2 * X ^ 3 + X ^ 2 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (2 * X : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (-1) (2 * X : k[X]) (-2 * X : k[X]) (by poly_id)]
    exact rde_solution (-2 * X : k[X]) (-4 * X ^ 4 - 2 * X ^ 3 + 2 * X + 1 : k[X]) (X ^ 4 + 2 * X ^ 3 + X ^ 2 : k[X])
      (2 * X - 1 : k[X]) (X ^ 2 + X : k[X]) (ne_zero_of_eval (1 : k) (by norm_num)) (ne_zero_of_eval (1 : k) (by norm_num)) (by poly_id)

/-- `∫ (-x^5 + 3*x^4 - 3*x^3 + 3*x^2 - 4*x - 2)*exp(x)/(x^3 - 3*x^2 + 3*x - 1) dx`, with `t = exp(-x)`: elementary, with primitive `(-x^4 + 4*x^3 - 7*x^2 + 8*x - 2)*exp(x)/(x^2 - 2*x + 1)`. -/
theorem fam_119 :
    letI := exponentialDifferential k (ι (-1 : k[X]))
    (∑ j ∈ ({-1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (-X ^ 4 + 4 * X ^ 3 - 7 * X ^ 2 + 8 * X - 2 : k[X]) / ι (X ^ 2 - 2 * X + 1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =
      ∑ j ∈ ({-1} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -1 then ι (-X ^ 5 + 3 * X ^ 4 - 3 * X ^ 3 + 3 * X ^ 2 - 4 * X - 2 : k[X]) / ι (X ^ 3 - 3 * X ^ 2 + 3 * X - 1 : k[X]) else 0) j) *
        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by
  refine exp_poly_antiderivative k (-1 : k[X]) _ _ _ ?_
  intro j hj
  simp only [Finset.mem_singleton] at hj
  rcases hj with rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [rde_scale k (-1) (-1 : k[X]) (1 : k[X]) (by poly_id)]
    exact rde_solution (1 : k[X]) (-X ^ 5 + 3 * X ^ 4 - 3 * X ^ 3 + 3 * X ^ 2 - 4 * X - 2 : k[X]) (X ^ 3 - 3 * X ^ 2 + 3 * X - 1 : k[X])
      (-X ^ 4 + 4 * X ^ 3 - 7 * X ^ 2 + 8 * X - 2 : k[X]) (X ^ 2 - 2 * X + 1 : k[X]) (ne_zero_of_eval (0 : k) (by norm_num)) (ne_zero_of_eval (0 : k) (by norm_num)) (by poly_id)

end CasAudit.Liouville.Generated
