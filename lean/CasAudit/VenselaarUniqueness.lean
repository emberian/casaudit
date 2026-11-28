import CasAudit.Expr
import CasAudit.Findings.CalculusAndSolvers
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option leancert.trust "kernel"

namespace CasAudit.Findings

open Set

/-- On the positive branch, the reciprocal square root satisfies u' = u - x.
The integrating factor makes exp(-x) (u - (1 + x)) constant on the whole interval. -/
theorem venselaar_unique_on_convex {s : Set ℝ} (hs : Convex ℝ s) (h₀ : 0 ∈ s)
    (y : ℝ → ℝ) (hinit : y 0 = 1) (hpos : ∀ x ∈ s, 0 < y x)
    (hode : ∀ x ∈ s, HasDerivAt y (2 * y x * (x * Real.sqrt (y x) - 1)) x) :
    EqOn y venselaarTrue s := by
  let u := fun x => (Real.sqrt (y x))⁻¹
  let w := fun x => Real.exp (-x) * (u x - (1 + x))
  have hw (x : ℝ) (hx : x ∈ s) : HasDerivAt w 0 x := by
    have hy := hpos x hx
    have hr := (Real.sqrt_pos.mpr hy).ne'
    have hu : HasDerivAt u (u x - x) x := by
      convert ((hode x hx).sqrt hy.ne').inv hr using 1
      dsimp [u]
      rw [← Real.sq_sqrt hy.le]
      simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
      field_simp
      ring
    have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * -1) x :=
      (hasDerivAt_id x).neg.exp
    have hd : HasDerivAt w ((Real.exp (-x) * -1) * (u x - (1 + x)) +
        Real.exp (-x) * (u x - x - 1)) x := he.mul (hu.sub ((hasDerivAt_id x).const_add 1))
    convert hd using 1
    ring
  intro x hx
  have hbound := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : ℝ)) (fun t ht => (hw t ht).hasDerivWithinAt)
    (C := 0) (by simp) h₀ hx
  have hw₀ : w 0 = 0 := by simp [w, u, hinit]
  have hwx : w x = 0 := norm_le_zero_iff.mp (by simpa only [hw₀, sub_zero, zero_mul] using hbound)
  have hu : (Real.sqrt (y x))⁻¹ = 1 + x :=
    sub_eq_zero.mp ((mul_eq_zero.mp hwx).resolve_left (Real.exp_ne_zero _))
  rw [venselaarTrue, ← hu, zpow_neg, zpow_ofNat, inv_pow, inv_inv, Real.sq_sqrt (hpos x hx).le]

#assert_trust kernel venselaar_unique_on_convex

noncomputable def venselaarIvp : FirstOrderRealIvpSpec where
  rhs x y := 2 * y * (x * Real.sqrt y - 1)
  s := Ioi (-1)
  x₀ := 0
  y₀ := 1
  initial_mem := by norm_num

theorem venselaarTrue_solves : venselaarIvp.Solves venselaarTrue := by
  obtain ⟨hi, hd, _⟩ := f22_maxima_sage_sympy_venselaar_ivp_false
  refine ⟨hi, fun x hx => ?_⟩
  change HasDerivAt venselaarTrue (2 * venselaarTrue x * (x * Real.sqrt (venselaarTrue x) - 1)) x
  rw [← hd x hx]
  apply DifferentiableAt.hasDerivAt
  have hn : 1 + x ≠ 0 := by change -1 < x at hx; linarith
  exact (((hasDerivAt_id x).const_add 1).differentiableAt.zpow (m := -2) (Or.inl hn))

#assert_trust kernel venselaarTrue_solves

theorem venselaar_ivp_unique (y : ℝ → ℝ) (hy : venselaarIvp.Solves y)
    (hp : ∀ x ∈ Ioi (-1 : ℝ), 0 < y x) : EqOn y venselaarTrue (Ioi (-1)) :=
  venselaar_unique_on_convex (convex_Ioi _) venselaarIvp.initial_mem y hy.1 hp hy.2

#assert_trust kernel venselaar_ivp_unique

/-- The CAS denominator is negative everywhere. Its absolute value in the principal
square root gives exactly the opposite sign on the x sqrt(y) term. -/
theorem venselaarCas_solves_conjugate_ode (x : ℝ) :
    deriv venselaarCas x = 2 * venselaarCas x * (-x * Real.sqrt (venselaarCas x) - 1) := by
  let g := fun t : ℝ => t + 1 - 2 * Real.exp t
  have hg : g x < 0 := by
    dsimp [g]
    linarith [Real.add_one_le_exp x, Real.exp_pos x]
  have hd : HasDerivAt g (1 - 2 * Real.exp x) x :=
    ((hasDerivAt_id x).add_const 1).sub ((Real.hasDerivAt_exp x).const_mul 2)
  change deriv (fun t => g t ^ (-2 : ℤ)) x =
    2 * g x ^ (-2 : ℤ) * (-x * Real.sqrt (g x ^ (-2 : ℤ)) - 1)
  rw [deriv_inv_sq hd hg.ne, sqrt_inv_sq, abs_of_neg hg, zpow_neg, zpow_ofNat]
  field_simp [hg.ne]
  dsimp [g]
  ring

#assert_trust kernel venselaarCas_solves_conjugate_ode

end CasAudit.Findings
