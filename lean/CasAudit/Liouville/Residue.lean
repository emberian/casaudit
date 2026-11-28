import CasAudit.Liouville.Certificates
import CasAudit.Liouville.ExpLaurent

/-! # A simple pole at a linear factor in an exponential extension

`t′ = s t` over `F`, no new constants. For `f = N / (t - a)` with `a ≠ 0` in `F`, an
elementary primitive forces the residue `N(a) / (s a - a′)` to be a constant
(`no_elementary_of_linear_residue`): this is the Rothstein–Trager condition at one linear
factor of the denominator. Instance: `x / (exp x - 1)` (`x_div_exp_sub_one_no_elementary`). -/

noncomputable section
namespace CasAudit.Liouville
open Polynomial Differential
attribute [local instance 2000] Ring.toIntAlgebra
universe u v

section General
variable {F : Type u} [Field F] [Differential F] [CharZero F]
variable [Differential (RatFunc F)] [DifferentialAlgebra F (RatFunc F)]
  [ContainConstants F (RatFunc F)]
local notation "ι" => algebraMap F[X] (RatFunc F)

theorem no_elementary_of_linear_residue {s : F}
    (hX : (RatFunc.X : RatFunc F)′ = RatFunc.C s * RatFunc.X) (a : F) (ha : a ≠ 0) (N : F[X])
    (obstruction : ¬ ∃ z : F, z′ = 0 ∧ N.eval a = z * (s * a - a′))
    {K : Type v} [Field K] [Differential K] [Algebra (RatFunc F) K]
    (tower : IsElementaryExtension (RatFunc F) K) :
    ¬ ∃ w : K, w′ = algebraMap (RatFunc F) K (ι N / ι (X - C a)) := by
  rintro ⟨w, hw⟩
  have hx : (RatFunc.X : RatFunc F)′ = ι (affine 0 s) := by simpa [affine] using hX
  set p : F[X] := X - C a with hpdef
  have hirr : Irreducible p := irreducible_X_sub_C a
  have hp : Prime p := hirr.prime
  have hp0 : ι p ≠ 0 := RatFunc.algebraMap_ne_zero hp.ne_zero
  have hpX : p ≠ X := by
    intro e
    have := congrArg (fun q : F[X] => q.coeff 0) e
    simp [hpdef] at this
    exact ha this
  have hn : ¬p ∣ implicitDeriv (affine 0 s) p :=
    exponential_normal s hx (monic_X_sub_C a) hirr hpX
  obtain ⟨I, _, c, hc, u, v, h⟩ := tower.isLiouville.isLiouville
    (ι N / ι p) (Fin 0) (fun _ => 0) (by simp) (fun _ => 1) w (by simpa using hw.symm)
  have hbase (i : I) := mem_range_of_deriv_eq_zero F (hc i)
  choose d hd using hbase
  have hd0 (i : I) : (d i)′ = 0 := by
    have h1 := hc i
    rw [← hd i, deriv_algebraMap] at h1
    exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F (RatFunc F))).mp h1
  have h' : ι N / ι p = ∑ i, RatFunc.C (d i) * logDeriv (u i) + v′ := by
    simpa only [← RatFunc.algebraMap_eq_C, hd] using h
  have hf : ¬p ∣ (ι p * (ι N / ι p)).denom := by
    rw [mul_div_cancel₀ _ hp0]
    simpa using hp.not_dvd_one
  have hres := residue_at_simple_pole hp hx hn d u v _ hf h'
  set z : F := ∑ i, d i * (poleExponent p (u i) : F) with hz
  have hz0 : z′ = 0 := by simp [hz, Derivation.leibniz, hd0]
  have hDp : implicitDeriv (affine 0 s) p = C s * X - C a′ := by
    rw [hpdef, map_sub]
    simp [affine]
  have hform : ι N / ι p - RatFunc.C z * logDeriv (ι p) =
      ι (N - C z * (C s * X - C a′)) / ι p := by
    rw [logDeriv, deriv_poly_of_X hx, hDp]
    simp only [map_sub, map_mul, RatFunc.algebraMap_C]
    field_simp
  rw [hform] at hres
  have hcross := (RatFunc.num_mul_eq_mul_denom_iff
    (x := ι (N - C z * (C s * X - C a′)) / ι p) hp.ne_zero).mpr rfl
  have hdvd : p ∣ N - C z * (C s * X - C a′) := by
    have h2 : p ∣ (N - C z * (C s * X - C a′)) *
        (ι (N - C z * (C s * X - C a′)) / ι p).denom := by
      rw [← hcross]
      exact dvd_mul_left p _
    exact (hp.dvd_or_dvd h2).resolve_right hres
  apply obstruction
  refine ⟨z, hz0, ?_⟩
  have hroot := dvd_iff_isRoot.mp hdvd
  simp only [IsRoot.def, eval_sub, eval_mul, eval_C, eval_X] at hroot
  exact sub_eq_zero.mp hroot

#assert_trust kernel no_elementary_of_linear_residue

end General

section Example
variable (k : Type u) [Field k] [CharZero k]
local instance residueOrdinary : Differential (RatFunc k) := ordinary k

/-- `∫ x / (exp x - 1) dx` has no primitive in any constant-preserving elementary tower
over `k(x)(t)`, `t′ = t`. The residue at `t = 1` is `x`, which is not a constant. -/
theorem x_div_exp_sub_one_no_elementary :
    letI := exponentialDifferential k 1
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (algebraMap (RatFunc k)[X] (RatFunc (RatFunc k)) (C (RatFunc.X : RatFunc k)) /
          algebraMap (RatFunc k)[X] (RatFunc (RatFunc k)) (X - C 1)) := by
  let := exponentialDifferential k 1
  let := ratDifferential_algebra (affine 0 (1 : RatFunc k))
  have : ContainConstants (RatFunc k) (RatFunc (RatFunc k)) := exp_x_containConstants k
  intro K _ _ _ ht
  refine no_elementary_of_linear_residue (exponential_X k 1) 1 one_ne_zero _ ?_ ht
  rintro ⟨z, hz, he⟩
  simp only [eval_C, mul_one, Derivation.map_one_eq_zero, sub_zero] at he
  have h1 : (RatFunc.X : RatFunc k)′ = 0 := by rw [he]; exact hz
  rw [ordinary_X] at h1
  exact one_ne_zero h1

#assert_trust kernel x_div_exp_sub_one_no_elementary

end Example
end CasAudit.Liouville
