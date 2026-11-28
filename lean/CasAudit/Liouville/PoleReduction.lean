import CasAudit.Liouville.Poles
import CasAudit.Liouville.Transcendental

/-! # Denominators in Liouville representations

Localize at each monic irreducible. A logarithmic derivative has at worst a simple
pole there. A primitive with a pole of positive order would contribute a higher pole
at every irreducible which does not divide its differential. -/

noncomputable section
namespace CasAudit.Liouville
open Polynomial Differential
attribute [local instance 2000] Ring.toIntAlgebra
variable {F : Type*} [Field F] {p : F[X]}
local notation "ι" => algebraMap F[X] (RatFunc F)

/-- The local ring inside the rational function field at an irreducible polynomial. -/
private def regularAt (hp : Prime p) : Subalgebra F (RatFunc F) where
  carrier := {x | ¬p ∣ x.denom}
  algebraMap_mem' c := by simpa [RatFunc.algebraMap_eq_C] using hp.not_dvd_one
  zero_mem' := by simpa using hp.not_dvd_one
  one_mem' := by simpa using hp.not_dvd_one
  mul_mem' {x y} hx hy h := (hp.dvd_mul.mp (h.trans (x.denom_mul_dvd y))).elim hx hy
  add_mem' {x y} hx hy h := (hp.dvd_mul.mp (h.trans (x.denom_add_dvd y))).elim hx hy

private lemma regular_poly (hp : Prime p) (a : F[X]) : ι a ∈ regularAt hp := by
  change ¬p ∣ (ι a).denom
  simpa using hp.not_dvd_one

private lemma regular_div (hp : Prime p) (a : F[X]) {b : F[X]} (hb : ¬p ∣ b) :
    ι a / ι b ∈ regularAt hp := fun h => hb (h.trans (RatFunc.denom_div_dvd a b))

variable [Differential F] [Differential (RatFunc F)] [DifferentialAlgebra F (RatFunc F)]
variable {b s : F}

omit [Differential F] [DifferentialAlgebra F (RatFunc F)] in
private lemma decompose_log (hp : Prime p) (q : F[X]) (hq : q ≠ 0) :
    ∃ r : F[X], ¬p ∣ r ∧ logDeriv (ι q) =
      (multiplicity p q : RatFunc F) * logDeriv (ι p) + logDeriv (ι r) := by
  obtain ⟨r,hr,hnd⟩ := (hp.finiteMultiplicity_iff_ne_zero.mpr hq).exists_eq_pow_mul_and_not_dvd
  have har : r ≠ 0 := fun e => hnd (e ▸ dvd_zero _)
  refine ⟨r, hnd, ?_⟩
  conv_lhs => rw [hr, map_mul, map_pow, logDeriv_mul _ _ (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hp.ne_zero))
    (RatFunc.algebraMap_ne_zero har), logDeriv_pow]

private lemma weighted_log_regular (hp : Prime p) (hx : (RatFunc.X : RatFunc F)′ = ι (affine b s))
    {w : RatFunc F} (hw : w ∈ regularAt hp) (hwp : w * logDeriv (ι p) ∈ regularAt hp)
    (u : RatFunc F) : w * logDeriv u ∈ regularAt hp := by
  have poly (q : F[X]) (hq : q ≠ 0) : w * logDeriv (ι q) ∈ regularAt hp := by
    obtain ⟨r,hr,he⟩ := decompose_log hp q hq
    rw [he, mul_add, mul_left_comm w]
    have hrlog : logDeriv (ι r) ∈ regularAt hp := by
      rw [logDeriv, deriv_poly_of_X hx]
      exact regular_div hp _ hr
    exact (regularAt hp).add_mem ((regularAt hp).mul_mem ((regularAt hp).natCast_mem _) hwp)
      ((regularAt hp).mul_mem hw hrlog)
  by_cases hu : u = 0
  · simp [hu]
  have he := logDeriv_div (ι u.num) (ι u.denom) (RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hu))
    (RatFunc.algebraMap_ne_zero u.denom_ne_zero)
  rw [u.num_div_denom] at he
  rw [he, mul_sub]
  exact (regularAt hp).sub_mem (poly _ (RatFunc.num_ne_zero hu)) (poly _ u.denom_ne_zero)

private lemma log_regular_iff (hp : Prime p) (hx : (RatFunc.X : RatFunc F)′ = ι (affine b s)) :
    logDeriv (ι p) ∈ regularAt hp ↔ p ∣ implicitDeriv (affine b s) p := by
  rw [logDeriv, deriv_poly_of_X hx]
  constructor
  · intro h
    let x := ι (implicitDeriv (affine b s) p) / ι p
    have he := (RatFunc.num_mul_eq_mul_denom_iff (x := x) hp.ne_zero).mpr rfl
    exact (hp.dvd_mul.mp (he ▸ dvd_mul_left p x.num)).resolve_right h
  · rintro ⟨q,hq⟩
    rw [hq, map_mul, mul_div_cancel_left₀ _ (RatFunc.algebraMap_ne_zero hp.ne_zero)]
    exact regular_poly hp _

/-- At a normal prime a pole of order `n+1` differentiates to a pole of order
`n+2`. Both displayed cofactors are coprime to the uniformizer. -/
theorem derivative_of_pole [CharZero F] (hp : Prime p)
    (hx : (RatFunc.X : RatFunc F)′ = ι (affine b s)) (hn : ¬p ∣ implicitDeriv (affine b s) p)
    (n : ℕ) (a q : F[X]) (ha : ¬p ∣ a) (hq : ¬p ∣ q) :
    ∃ N : F[X], ¬p ∣ N ∧ (ι a / (ι p ^ (n+1) * ι q))′ =
      ι N / (ι p ^ (n+2) * ι q ^ 2) := by
  let D := implicitDeriv (affine b s)
  let m : F := n+1
  let N := p * (D a * q - a * D q) - C m * a * q * D p
  have hm : m ≠ 0 := by
    change (n : F) + 1 ≠ 0
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hcm : ¬p ∣ C m := fun h => hp.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr hm.isUnit))
  have hnN : ¬p ∣ N := by
    intro hd
    have ht := dvd_sub (dvd_mul_right p (D a * q - a * D q)) hd
    have hbad : p ∣ C m * a * q * D p := by simpa [N] using ht
    simp only [hp.dvd_mul, hcm, ha, hq, D, hn, or_self] at hbad
  refine ⟨N, hnN, ?_⟩
  rw [Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, deriv_poly_of_X hx, N, D, m,
    map_sub, map_mul, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
  have hpn := RatFunc.algebraMap_ne_zero hp.ne_zero
  have hqn := RatFunc.algebraMap_ne_zero (show q ≠ 0 from fun e => hq (e ▸ dvd_zero _))
  simp only [pow_succ]
  field_simp [hpn,hqn]
  ring

/-- If multiplication by the uniformizer makes the derivative regular, a pole of
the primitive can occur only at an irreducible dividing its own differential. -/
private lemma special_of_simple_deriv [CharZero F] (hp : Prime p)
    (hx : (RatFunc.X : RatFunc F)′ = ι (affine b s))
    (y : RatFunc F) (hy : p ∣ y.denom) (hd : ι p * y′ ∈ regularAt hp) :
    p ∣ implicitDeriv (affine b s) p := by
  by_contra hnormal
  have hn : ¬ p ∣ y.num := fun h => hp.not_isUnit (y.isCoprime_num_denom.isUnit_of_dvd' h hy)
  have hfin := hp.finiteMultiplicity_iff_ne_zero.mpr y.denom_ne_zero
  obtain ⟨q, he, hq⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  obtain ⟨n, hm⟩ := Nat.exists_eq_succ_of_ne_zero ((multiplicity_ne_zero hfin).mpr hy)
  rw [hm] at he
  have hrep : y = ι y.num / (ι p ^ (n+1) * ι q) := by
    simpa only [← map_pow, ← map_mul, ← he] using y.num_div_denom.symm
  obtain ⟨N, hN, hder⟩ := derivative_of_pole hp hx hnormal n y.num q hn hq
  let d := p ^ (n+1) * q^2
  have hq0 : q ≠ 0 := fun e => hq (e ▸ dvd_zero _)
  have hd0 : d ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq0)
  have hdvd : p ∣ d := dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero n)) _
  have heq : ι p * y′ = ι N / ι d := by
    conv_lhs => rhs; rw [hrep, hder]
    simp only [d, map_mul, map_pow, pow_succ]
    field_simp [RatFunc.algebraMap_ne_zero hp.ne_zero, RatFunc.algebraMap_ne_zero hq0]
  have hcross := (RatFunc.num_mul_eq_mul_denom_iff hd0).mpr heq
  have hprod : p ∣ N * (ι p * y′).denom := hcross ▸ dvd_mul_of_dvd_right hdvd _
  exact (hp.dvd_mul.mp hprod).elim hN hd

/-- Finite poles of the primitive are special at every prime where the integrand has at
most a simple pole. -/
theorem denominator_factor_special_of_simple [CharZero F] (hp : Prime p)
    (hx : (RatFunc.X : RatFunc F)′ = ι (affine b s))
    {I : Type*} [Fintype I] (c : I → F) (u : I → RatFunc F) (v f : RatFunc F)
    (hf : ¬p ∣ (ι p * f).denom)
    (h : f = ∑ i, RatFunc.C (c i) * logDeriv (u i) + v′) (hd : p ∣ v.denom) :
    p ∣ implicitDeriv (affine b s) p := by
  apply special_of_simple_deriv hp hx v hd
  rw [show v′ = f - ∑ i, RatFunc.C (c i) * logDeriv (u i) by rw [h]; abel, mul_sub, Finset.mul_sum]
  apply (regularAt hp).sub_mem hf
  apply (regularAt hp).sum_mem
  intro i _
  rw [mul_left_comm]
  apply (regularAt hp).mul_mem ((regularAt hp).algebraMap_mem _)
  apply weighted_log_regular hp hx (regular_poly hp _)
  rw [logDeriv, mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero hp.ne_zero), deriv_poly_of_X hx]
  exact regular_poly hp _

/-- Finite poles of the primitive in any polynomial Liouville identity are special. -/
theorem denominator_factor_special [CharZero F] (hp : Prime p)
    (hx : (RatFunc.X : RatFunc F)′ = ι (affine b s))
    {I : Type*} [Fintype I] (c : I → F) (u : I → RatFunc F) (v : RatFunc F) (a : F[X])
    (h : ι a = ∑ i, RatFunc.C (c i) * logDeriv (u i) + v′) (hd : p ∣ v.denom) :
    p ∣ implicitDeriv (affine b s) p :=
  denominator_factor_special_of_simple hp hx c u v (ι a)
    ((regularAt hp).mul_mem (regular_poly hp _) (regular_poly hp _)) h hd


private lemma deriv_regular (hp : Prime p) (hx : (RatFunc.X : RatFunc F)′ = ι (affine b s))
    {v : RatFunc F} (hv : ¬p ∣ v.denom) : v′ ∈ regularAt hp := by
  let D := implicitDeriv (affine b s)
  have he : v′ = ι (D v.num * v.denom - v.num * D v.denom) / ι (v.denom ^ 2) := by
    conv_lhs => rw [← v.num_div_denom, Derivation.leibniz_div]
    simp only [smul_eq_mul, deriv_poly_of_X hx, map_sub, map_mul, map_pow, D]
    ring
  rw [he]
  exact regular_div hp _ (fun h => hv (hp.dvd_of_dvd_pow h))

/-- If the integrand is regular at every normal prime, the entire logarithmic sum of a
Liouville identity is in the base. Its value is the sum of the leading logarithmic
derivatives and degree terms. -/
theorem log_sum_eq_base_of_regular [CharZero F] (hx : (RatFunc.X : RatFunc F)′ = ι (affine b s))
    {I : Type*} [Fintype I] (c : I → F) (u : I → RatFunc F) (v f : RatFunc F)
    (hf : ∀ q : F[X], Prime q → ¬q ∣ implicitDeriv (affine b s) q → ¬q ∣ f.denom)
    (h : f = ∑ i, RatFunc.C (c i) * logDeriv (u i) + v′) :
    ∑ i, RatFunc.C (c i) * logDeriv (u i) =
      RatFunc.C (∑ i, c i * (logDeriv (u i).num.leadingCoeff + s * (u i).intDegree)) := by
  let L := ∑ i, RatFunc.C (c i) * logDeriv (u i)
  have reg (p : F[X]) (hp : Prime p) : L ∈ regularAt hp := by
    by_cases hs : p ∣ implicitDeriv (affine b s) p
    · apply (regularAt hp).sum_mem
      intro i _
      apply (regularAt hp).mul_mem ((regularAt hp).algebraMap_mem _)
      simpa using weighted_log_regular hp hx ((regularAt hp).one_mem)
        (by simpa using (log_regular_iff hp hx).mpr hs) (u i)
    · have hfp : f ∈ regularAt hp := hf p hp hs
      have hv := mt (denominator_factor_special_of_simple hp hx c u v f
        ((regularAt hp).mul_mem (regular_poly hp _) hfp) h) hs
      have he : L = f - v′ := by rw [h]; dsimp [L]; abel
      rw [he]
      exact (regularAt hp).sub_mem hfp (deriv_regular hp hx hv)
  have hd : L.denom = 1 := by
    apply L.monic_denom.eq_one_of_isUnit
    by_contra hn
    obtain ⟨p,hp,hpd⟩ := WfDvdMonoid.exists_irreducible_factor hn L.denom_ne_zero
    exact reg p hp.prime hpd
  have hL : ι L.num = L := by simpa [hd] using L.num_div_denom
  have eqn := project_liouville hx c u 0 L.num (by simpa [L] using hL)
  simp only [map_zero, add_zero] at eqn
  change L = _
  rw [← hL, eqn, RatFunc.algebraMap_C]

/-- In a polynomial Liouville identity the entire logarithmic sum is in the base. -/
theorem log_sum_eq_base [CharZero F] (hx : (RatFunc.X : RatFunc F)′ = ι (affine b s))
    {I : Type*} [Fintype I] (c : I → F) (u : I → RatFunc F) (v : RatFunc F) (a : F[X])
    (h : ι a = ∑ i, RatFunc.C (c i) * logDeriv (u i) + v′) :
    ∑ i, RatFunc.C (c i) * logDeriv (u i) =
      RatFunc.C (∑ i, c i * (logDeriv (u i).num.leadingCoeff + s * (u i).intDegree)) :=
  log_sum_eq_base_of_regular hx c u v (ι a) (fun _ hq _ => regular_poly hq a) h

omit [Differential F] [Differential (RatFunc F)] [DifferentialAlgebra F (RatFunc F)] in
private lemma laurent_regular (hp : Prime p) (hX : ¬p ∣ X) (a : F[X]) (m : ℕ) :
    ι a / RatFunc.X ^ m ∈ regularAt hp := by
  rw [← RatFunc.algebraMap_X, ← map_pow]
  exact regular_div hp a (fun h => hX (hp.dvd_of_dvd_pow h))

omit [Differential (RatFunc F)] [DifferentialAlgebra F (RatFunc F)] in
private lemma X_dvd_exponential_deriv (s : F) {q : F[X]} (h : X ∣ q) :
    X ∣ implicitDeriv (affine 0 s) q := by
  rw [X_dvd_iff] at h ⊢
  simp [coeff_affine, h]

/-- The logarithmic sum of a Liouville identity for a Laurent polynomial in an
exponential generator is in the base. -/
theorem log_sum_eq_base_laurent [CharZero F] {I : Type*} [Fintype I]
    (c : I → F) (u : I → RatFunc F) (v : RatFunc F) (a : F[X]) (m : ℕ) (s : F)
    (hx : (RatFunc.X : RatFunc F)′ = ι (affine 0 s))
    (h : ι a / RatFunc.X ^ m = ∑ i, RatFunc.C (c i) * logDeriv (u i) + v′) :
    ∑ i, RatFunc.C (c i) * logDeriv (u i) =
      RatFunc.C (∑ i, c i * (logDeriv (u i).num.leadingCoeff + s * (u i).intDegree)) :=
  log_sum_eq_base_of_regular hx c u v _ (fun _ hq hn => laurent_regular hq (fun hqX =>
    hn (hqX.trans (X_dvd_exponential_deriv s (hq.irreducible.dvd_symm irreducible_X hqX)))) a m) h

/-- A pole of `y` of order at least `n+1` at a normal prime gives `y′ + S y` a pole of
order at least `n+2` there, for polynomial `S`. -/
theorem rde_pole [CharZero F] (hp : Prime p)
    (hx : (RatFunc.X : RatFunc F)′ = ι (affine b s)) (hn : ¬p ∣ implicitDeriv (affine b s) p)
    (y : RatFunc F) (S : F[X]) (n : ℕ) (hy : p ^ (n+1) ∣ y.denom) :
    p ^ (n+2) ∣ (y′ + ι S * y).denom := by
  have hpy : p ∣ y.denom := (dvd_pow_self p (Nat.succ_ne_zero n)).trans hy
  have hnum : ¬ p ∣ y.num := fun h => hp.not_isUnit (y.isCoprime_num_denom.isUnit_of_dvd' h hpy)
  have hfin := hp.finiteMultiplicity_iff_ne_zero.mpr y.denom_ne_zero
  obtain ⟨q, he, hq⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ((multiplicity_ne_zero hfin).mpr hpy)
  rw [hk] at he
  have hnk : n ≤ k := by
    by_contra hlt
    exact hfin.not_pow_dvd_of_multiplicity_lt (m := n+1) (by omega) hy
  have hq0 : q ≠ 0 := fun e => hq (e ▸ dvd_zero _)
  have hrep : y = ι y.num / (ι p ^ (k+1) * ι q) := by
    simpa only [← map_pow, ← map_mul, ← he] using y.num_div_denom.symm
  obtain ⟨N, hN, hder⟩ := derivative_of_pole hp hx hn k y.num q hnum hq
  let N₂ := N + S * y.num * p * q
  have hN₂ : ¬ p ∣ N₂ := fun h =>
    hN ((dvd_add_left (show p ∣ S * y.num * p * q from ⟨S * y.num * q, by ring⟩)).mp h)
  let d := p ^ (k+2) * q ^ 2
  have hd0 : d ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq0)
  have heq : y′ + ι S * y = ι N₂ / ι d := by
    conv_lhs => rw [hrep, hder]
    simp only [N₂, d, map_add, map_mul, map_pow, pow_succ]
    field_simp [RatFunc.algebraMap_ne_zero hp.ne_zero, RatFunc.algebraMap_ne_zero hq0]
  have hcross := (RatFunc.num_mul_eq_mul_denom_iff hd0).mpr heq
  have hdvd : p ^ (k+2) ∣ N₂ * (y′ + ι S * y).denom :=
    hcross ▸ dvd_mul_of_dvd_right (dvd_mul_right (p ^ (k+2)) (q ^ 2)) _
  exact (pow_dvd_pow p (by omega)).trans (hp.pow_dvd_of_dvd_mul_left (k+2) hN₂ hdvd)

/-- Where `y` is regular, so is `y′ + S y`. -/
theorem rde_regular (hp : Prime p) (hx : (RatFunc.X : RatFunc F)′ = ι (affine b s))
    (y : RatFunc F) (S : F[X]) (hy : ¬p ∣ y.denom) : ¬p ∣ (y′ + ι S * y).denom :=
  (regularAt hp).add_mem (deriv_regular hp hx hy) ((regularAt hp).mul_mem (regular_poly hp S) hy)

/-- Signed order, with zero weight for the zero logarithmic derivative. -/
noncomputable def poleExponent (p : F[X]) (x : RatFunc F) : ℤ := by
  classical
  exact if x = 0 then 0 else (multiplicity p x.num : ℤ) - multiplicity p x.denom

private lemma log_remainder_regular (hp : Prime p)
    (hx : (RatFunc.X : RatFunc F)′ = ι (affine b s)) (x : RatFunc F) :
    logDeriv x - RatFunc.C (poleExponent p x : F) * logDeriv (ι p) ∈ regularAt hp := by
  classical
  by_cases hz : x = 0
  · simp [hz, poleExponent]
  obtain ⟨a,ha,he⟩ := decompose_log hp x.num (RatFunc.num_ne_zero hz)
  obtain ⟨d,hd,hf⟩ := decompose_log hp x.denom x.denom_ne_zero
  have hlog := logDeriv_div (ι x.num) (ι x.denom)
    (RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hz)) (RatFunc.algebraMap_ne_zero x.denom_ne_zero)
  rw [x.num_div_denom, he, hf] at hlog
  have rem (r : F[X]) (hr : ¬p ∣ r) : logDeriv (ι r) ∈ regularAt hp := by
    rw [logDeriv, deriv_poly_of_X hx]
    exact regular_div hp _ hr
  convert (regularAt hp).sub_mem (rem a ha) (rem d hd) using 1
  simp [hlog, poleExponent, hz]
  ring

/-- At a normal irreducible the signed exponents in the logarithmic sum cancel,
with their given constant weights. -/
theorem residue_cancellation [CharZero F] (hp : Prime p)
    (hx : (RatFunc.X : RatFunc F)′ = ι (affine b s)) (hn : ¬p ∣ implicitDeriv (affine b s) p)
    {I : Type*} [Fintype I] (c : I → F) (u : I → RatFunc F) (v : RatFunc F) (a : F[X])
    (h : ι a = ∑ i, RatFunc.C (c i) * logDeriv (u i) + v′) :
    ∑ i, c i * (poleExponent p (u i) : F) = 0 := by
  let R := regularAt hp
  let z := ∑ i, c i * (poleExponent p (u i) : F)
  have hbase := log_sum_eq_base hx c u v a h
  have hs : ∑ i, RatFunc.C (c i) * logDeriv (u i) ∈ R := hbase ▸ R.algebraMap_mem _
  have hr := R.sum_mem (t := Finset.univ) (fun i _ =>
    R.mul_mem (R.algebraMap_mem (c i)) (log_remainder_regular hp hx (u i)))
  have hz : RatFunc.C z * logDeriv (ι p) ∈ R := by
    convert R.sub_mem hs hr using 1
    simp only [z, map_sum, Finset.sum_mul, map_mul, mul_sub, ← mul_assoc, RatFunc.algebraMap_eq_C,
      Finset.sum_sub_distrib, sub_sub_cancel]
  change z = 0
  by_contra he
  apply hn
  apply (log_regular_iff hp hx).mp
  have hm := R.mul_mem (R.algebraMap_mem z⁻¹) hz
  change RatFunc.C z⁻¹ * (RatFunc.C z * logDeriv (ι p)) ∈ R at hm
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ he, map_one, one_mul] at hm

/-- Residue criterion. At a normal prime `p` where the integrand has at most a simple
pole, subtracting `z p′/p` leaves no pole at `p`, where `z = ∑ cᵢ ordₚ(uᵢ)`. -/
theorem residue_at_simple_pole [CharZero F] (hp : Prime p)
    (hx : (RatFunc.X : RatFunc F)′ = ι (affine b s)) (hn : ¬p ∣ implicitDeriv (affine b s) p)
    {I : Type*} [Fintype I] (c : I → F) (u : I → RatFunc F) (v f : RatFunc F)
    (hf : ¬p ∣ (ι p * f).denom)
    (h : f = ∑ i, RatFunc.C (c i) * logDeriv (u i) + v′) :
    ¬p ∣ (f - RatFunc.C (∑ i, c i * (poleExponent p (u i) : F)) * logDeriv (ι p)).denom := by
  have hv : ¬p ∣ v.denom := mt (denominator_factor_special_of_simple hp hx c u v f hf h) hn
  have hr := (regularAt hp).sum_mem (t := Finset.univ) (fun i _ =>
    (regularAt hp).mul_mem ((regularAt hp).algebraMap_mem (c i))
      (log_remainder_regular hp hx (u i)))
  have hsum := (regularAt hp).add_mem hr (deriv_regular hp hx hv)
  have he : f - RatFunc.C (∑ i, c i * (poleExponent p (u i) : F)) * logDeriv (ι p) =
      (∑ i, algebraMap F (RatFunc F) (c i) *
        (logDeriv (u i) - RatFunc.C (poleExponent p (u i) : F) * logDeriv (ι p))) + v′ := by
    rw [h]
    simp only [map_sum, Finset.sum_mul, map_mul, mul_sub, ← mul_assoc, RatFunc.algebraMap_eq_C,
      Finset.sum_sub_distrib]
    abel
  rw [he]
  exact hsum

section Reduction
variable [CharZero F] [ContainConstants F (RatFunc F)]
variable {I : Type*} [Fintype I]

/-- In a primitive adjunction the rational part of a polynomial Liouville
identity has no finite poles. -/
theorem primitive_denominator_one (c : I → F) (u : I → RatFunc F) (v : RatFunc F) (a : F[X])
    (h : ι a = ∑ i, RatFunc.C (c i) * logDeriv (u i) + v′)
    (b : F) (hx : (RatFunc.X : RatFunc F)′ = ι (affine b 0)) :
    v.denom = 1 := by
  apply v.monic_denom.eq_one_of_isUnit
  by_contra hn
  obtain ⟨p,hm,hi,hp⟩ := exists_monic_irreducible_factor v.denom hn
  exact primitive_normal b hx hm hi (denominator_factor_special hi.prime hx c u v a h hp)

/-- In an exponential adjunction the rational part of a Liouville identity for a
Laurent polynomial is again a Laurent polynomial. Its only possible finite pole is at zero. -/
theorem exponential_laurent_of_laurent (c : I → F) (u : I → RatFunc F) (v : RatFunc F)
    (a : F[X]) (m : ℕ)
    (h : ι a / RatFunc.X ^ m = ∑ i, RatFunc.C (c i) * logDeriv (u i) + v′)
    (s : F) (hx : (RatFunc.X : RatFunc F)′ = ι (affine 0 s)) :
    ∃ (n : ℕ) (q : F[X]), v = ι q / RatFunc.X ^ n := by
  obtain ⟨r,hr,hnd⟩ := ((prime_X (R := F)).finiteMultiplicity_iff_ne_zero.mpr v.denom_ne_zero).exists_eq_pow_mul_and_not_dvd
  have hu : IsUnit r := by
    by_contra hn
    obtain ⟨p,hm,hi,hp⟩ := exists_monic_irreducible_factor r hn
    have hpq : p ∣ v.denom := hr ▸ dvd_mul_of_dvd_right hp _
    have hpX : ¬p ∣ X := fun hpX => hnd ((hi.dvd_symm irreducible_X hpX).trans hp)
    have hspecial := denominator_factor_special_of_simple hi.prime hx c u v _
      ((regularAt hi.prime).mul_mem (regular_poly hi.prime _) (laurent_regular hi.prime hpX a m))
      h hpq
    exact exponential_normal s hx hm hi (fun e => hnd (e ▸ hp)) hspecial
  have hm : r.Monic := by
    have ht := v.monic_denom
    rw [Monic.def, hr, leadingCoeff_mul, (monic_X.pow _).leadingCoeff, one_mul] at ht
    exact ht
  rw [hm.eq_one_of_isUnit hu, mul_one] at hr
  refine ⟨multiplicity X v.denom, v.num, ?_⟩
  calc
    v = ι v.num / ι v.denom := v.num_div_denom.symm
    _ = _ := by conv_lhs => rhs; rw [hr, map_pow, RatFunc.algebraMap_X]

/-- In an exponential adjunction the rational part is Laurent polynomial. Its only
possible finite pole is at zero. -/
theorem exponential_laurent (c : I → F) (u : I → RatFunc F) (v : RatFunc F) (a : F[X])
    (h : ι a = ∑ i, RatFunc.C (c i) * logDeriv (u i) + v′)
    (s : F) (hx : (RatFunc.X : RatFunc F)′ = ι (affine 0 s)) :
    ∃ (n : ℕ) (q : F[X]), v = ι q / RatFunc.X ^ n :=
  exponential_laurent_of_laurent c u v a 0 (by simpa using h) s hx

end Reduction

section Base
variable [CharZero F] [ContainConstants F (RatFunc F)]
variable {I : Type*} [Fintype I]

omit [ContainConstants F (RatFunc F)] in
private lemma derivative_in_base (c : I → F) (u : I → RatFunc F) (v : RatFunc F) (a : F)
    (h : RatFunc.C a = ∑ i, RatFunc.C (c i) * logDeriv (u i) + v′)
    (hx : (RatFunc.X : RatFunc F)′ = ι (affine b s)) :
    ∃ d : F, v′ = RatFunc.C d := by
  have he := log_sum_eq_base hx c u v (C a) h
  rw [he] at h
  refine ⟨a - ∑ i, c i * (logDeriv (u i).num.leadingCoeff + s * (u i).intDegree), ?_⟩
  rw [map_sub, h]
  abel

/-- For a base-field integrand in a primitive extension the original rational part
is affine in the generator, and its slope is constant. -/
theorem primitive_linear (c : I → F) (u : I → RatFunc F) (v : RatFunc F) (a : F)
    (h : RatFunc.C a = ∑ i, RatFunc.C (c i) * logDeriv (u i) + v′)
    (b : F) (hx : (RatFunc.X : RatFunc F)′ = ι (affine b 0)) :
    ∃ k d : F, k′ = 0 ∧ v = RatFunc.C k * RatFunc.X + RatFunc.C d := by
  have hq := primitive_denominator_one c u v (C a) h b hx
  have hv : ι v.num = v := by simpa [hq] using v.num_div_denom
  obtain ⟨d, hd⟩ := derivative_in_base c u v a h hx
  have hp : implicitDeriv (affine b 0) v.num = C d := by
    apply RatFunc.algebraMap_injective F
    rw [← deriv_poly_of_X hx, hv, hd, RatFunc.algebraMap_C]
  obtain ⟨k, hk, he⟩ := primitive_polynomial_slope hx hp
  have hder : derivative (v.num - C k * X) = 0 := by simp [← he]
  have hf := eq_C_of_derivative_eq_zero hder
  refine ⟨k, (v.num - C k * X).coeff 0, hk, ?_⟩
  calc
    v = ι v.num := hv.symm
    _ = _ := by simpa [add_comm] using congrArg ι (sub_eq_iff_eq_add.mp hf)

/-- In an exponential adjunction preserving constants the rational part for a
base-field integrand already belongs to the base. -/
theorem exponential_rational_part_in_base (c : I → F) (u : I → RatFunc F) (v : RatFunc F) (a : F)
    (h : RatFunc.C a = ∑ i, RatFunc.C (c i) * logDeriv (u i) + v′)
    (s : F) (hx : (RatFunc.X : RatFunc F)′ = ι (affine 0 s)) :
    ∃ d : F, v = RatFunc.C d := by
  obtain ⟨d, hd⟩ := derivative_in_base c u v a h hx
  have he := congrArg polynomialPart hd
  change polynomialPart v′ = polynomialPart (ι (C d)) at he
  rw [polynomialPart_deriv hx, polynomialPart_polynomial] at he
  let k := (polynomialPart v).coeff 0
  have hk : k′ = d := by simpa [coeff_affine, k] using congrArg (·.coeff 0) he
  have hz : (v - algebraMap F (RatFunc F) k)′ = 0 := by
    rw [map_sub, deriv_algebraMap, hk, hd, RatFunc.algebraMap_eq_C, sub_self]
  obtain ⟨r, hr⟩ := mem_range_of_deriv_eq_zero F hz
  exact ⟨r + k, by rw [map_add]; exact sub_eq_iff_eq_add.mp hr.symm⟩

end Base

#assert_trust kernel derivative_of_pole
#assert_trust kernel residue_cancellation
#assert_trust kernel primitive_linear
#assert_trust kernel exponential_laurent
#assert_trust kernel log_sum_eq_base_laurent
#assert_trust kernel rde_pole
#assert_trust kernel residue_at_simple_pole
#assert_trust kernel exponential_rational_part_in_base

end CasAudit.Liouville
