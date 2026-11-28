# Deciding `∫ ∑ⱼ aⱼ(x)·exp(j·g(x)) dx` with a certificate either way

## The class

`g` is a nonconstant polynomial with rational coefficients, `j` runs over a finite set of nonzero integers, and each `aⱼ` is a rational function of `x` over ℚ. Examples: `exp(x²)`, `exp(x)/x`, `(2x²+1)·exp(x²)`, `exp(−x²)/(x−1)² + x·exp(2x²)`.

The differential field is `k(x)(t)` with `x′ = 1` and `t′ = g′·t`, for any field `k` of characteristic zero; `t` stands for `exp(g)`. "Elementary primitive" means: a primitive in some finite tower of algebraic, logarithmic and exponential extensions of that field in which no step adds a constant. For algebraically closed `k` this is the textbook notion. The identification of `t` with the function `exp(g(x))` is not formalised.

## The theorems

All in `CasAudit.Liouville`.

| Statement | Theorem |
|---|---|
| A Liouville representation of `∑ⱼ aⱼ tʲ` over `F(t)`, `t′ = s t`, yields for every `j ≠ 0` a `y ∈ F` with `y′ + j s y = aⱼ` | `laurent_risch_equations` |
| If one such equation has no solution in `F`, there is no elementary primitive | `no_elementary_of_laurent_sum` |
| If every such equation has a solution `yⱼ`, then `(∑ⱼ yⱼ tʲ)′ = ∑ⱼ aⱼ tʲ` | `laurent_sum_antiderivative` |
| Adjoining `exp(g)` to `k(x)` for a polynomial `g′ ≠ 0` adds no constants | `polynomialExp_containConstants` |
| Both directions over `k(x)(exp g)` | `exp_poly_no_elementary`, `exp_poly_antiderivative` |
| The two verdicts cannot both hold for one integrand | `verdicts_exclusive` |

The first row is the content. Its proof: at every irreducible `p ≠ t` the integrand is regular, so the rational part `v` of the representation has no pole there (`denominator_factor_special_of_simple`) and is a Laurent polynomial in `t` (`exponential_laurent_of_laurent`); the logarithmic part lies in `F` (`log_sum_eq_base_laurent`); comparing coefficients of `tʲ` gives the equations. [`ExpLaurent.lean`](../lean/CasAudit/Liouville/ExpLaurent.lean) · [`PoleReduction.lean`](../lean/CasAudit/Liouville/PoleReduction.lean)

So the class reduces to: decide `y′ + S y = A/D` over `k(x)`, where `S = j·g′` is a nonzero polynomial and `A/D` is in lowest terms.

## The three certificates for one equation

[`RischDE.lean`](../lean/CasAudit/Liouville/RischDE.lean). Every hypothesis is an identity between explicit integer polynomials, a Bézout relation, or a degree bound.

| Outcome | Data | Theorem | Why |
|---|---|---|---|
| Solution | `P`, `Q` with `D·(P′Q − PQ′ + SPQ) = A·Q²` | `rde_solution` | `y = P/Q` |
| Simple pole | `D = pₛ·E`, `pₛ` nonconstant, Bézout relations for `(pₛ, pₛ′)`, `(pₛ, E)`, `(pₛ, A)` | `rde_unsolvable_of_simple_pole` | at an irreducible factor of `pₛ` the right side has a pole of order exactly 1; a pole of order `m ≥ 1` in `y` gives order `m+1` in `y′ + Sy` (`rde_pole`), and no pole gives none |
| Degree | `c₀Q = uD + vD′`, `D = QR`, `Q′R = TQ`, `M = SR − T`, `R P₀′ + M P₀ = cA + ρ`, `ρ ≠ 0`, `deg ρ < deg M`, `deg R ≤ deg M` | `rde_unsolvable_of_degree` | every solution is `P/Q` (`rde_denom_dvd`), `P` satisfies `R P′ + M P = A` (`rde_poly_form`), and `P ↦ R P′ + M P` raises degree by exactly `deg M` (`poly_ode_unsolvable`) |

The procedure in [`src/casaudit/risch_exp.py`](../src/casaudit/risch_exp.py) (`decide_rde`): take the squarefree factorisation of `D`. If some factor has multiplicity one, emit the simple-pole certificate. Otherwise set `Q = ∏ pᵢ^(eᵢ−1)`, `R = D/Q`, solve `R P′ + M P = A` from the top coefficient down, and emit the solution if the remainder vanishes and the degree certificate if it does not. Since `S ≠ 0`, `deg M = deg S + deg R ≥ deg R`, so one of the three always applies. That last sentence is an argument, not a theorem: the Lean side proves each certificate sound and proves nothing about the procedure. A planted error in any certificate field is rejected ([`repros/test_risch_exp.py`](../repros/test_risch_exp.py): 9 known verdicts, 34 mutations).

## The family

[`repros/risch_family.py`](../repros/risch_family.py) generates 120 integrands from a fixed seed: nine exponents `g`, one or two terms with `j ∈ {±1, ±2, 3}`, and coefficients that are (a) random small rational functions, (b) of the form `y′ + j g′ y` for a random `y`, or (c) such a derivative plus a small perturbation. Each is decided and written as one Lean theorem; the six generated modules [`Generated/ExpFamily00`–`05`](../lean/CasAudit/Liouville/Generated/) are part of the default build, and the axiom gate requires exactly 120 of them.

A non-integrability theorem reads, for instance (`fam_000`):

```lean
theorem fam_000 :
    letI := exponentialDifferential k (ι (X : k[X]))
    ∀ {K : Type v} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],
      IsElementaryExtension (RatFunc (RatFunc k)) K →
      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K
        (∑ j ∈ ({-2} : Finset ℤ), RatFunc.C ((fun j : ℤ => if j = -2 then
            ι (2 * X - 1 : k[X]) / ι (X ^ 2 - 2 * X + 1 : k[X]) else 0) j) *
          (RatFunc.X : RatFunc (RatFunc k)) ^ j)
```

that is, `(2x−1)·exp(−x²)/(x−1)²` with `t = exp(x²/2)`. An integrability theorem states the derivative of an explicit element of `k(x)(t)`.

## What the four systems answered

Run of 2026-11-28; full rows in [`repros/output/risch_family.json`](../repros/output/risch_family.json), full report in [`repros/output/risch_family_report.md`](../repros/output/risch_family_report.md). 50 integrands are certified elementary, 70 certified not.

| System | Of 50 elementary: closed elementary form | special functions | integral left | Of 70 non-elementary: integral left | special functions | elementary form | failed or timed out |
|---|---:|---:|---:|---:|---:|---:|---:|
| SymPy `integrate` | 50 | 0 | 0 | 32 | 23 | 0 | 15 |
| Maxima `integrate` | 37 | 10 | 3 | 48 | 22 | 0 | 0 |
| FriCAS `integrate` | 50 | 0 | 0 | 29 | 41 | 0 | 0 |
| Sage `integrate` | 42 | 8 | 0 | 38 | 24 | 0 | 8 |

- **No system returned an elementary closed form for a certified non-elementary integrand**, and no returned closed form was shown to be wrong.
- **Maxima left an integral sign on three integrands that have an elementary primitive**: `fam_004` `(-24x³−28x²−8x−4)·exp(−2x²−2x)/x²` (primitive `(6x+4)·exp(−2x²−2x)/x`), `fam_007` `(-12x²−20x−7)·exp(−4x)/(x+1)²` (primitive `(3x+2)·exp(−4x)/(x+1)`), and `fam_119` (primitive `(−x⁴+4x³−7x²+8x−2)·exp(x)/(x−1)²`). Each primitive is a kernel-checked theorem of the same name.
- Maxima (10) and Sage (8) answered a further 18 elementary cases with `erf` or incomplete gamma functions where a rational multiple of the exponential suffices; these answers are correct, not elementary.
- SymPy's `risch_integrate` returned `NonElementaryIntegral` on 64 of the 70 non-elementary integrands and on none of the 50 elementary ones: every such claim it made in this family is confirmed by a certificate. On the other 6 it made no claim (5) or raised (1).
- Four Maxima answers in `gamma_incomplete(a, −c·x³)` (`fam_042`, `072`, `094`, `103`) fail the mpmath derivative check, on and off the real axis, while Maxima's own numerical `diff(F,x) − f` is below `10⁻¹¹` at the same points. That is a difference between the two libraries' branch of the incomplete gamma function at negative argument, not an established Maxima error; it was not resolved.
- 8 closed forms (all SymPy, containing `exp_polar`) could not be evaluated by the checker and are unchecked.

## Reading the comparison

An answer is classed by pattern: `unevaluated` if an integral sign remains, `special` if it names `erf`, `Ei`, an incomplete gamma function or similar, otherwise `elementary`. Each closed form is then differentiated numerically (mpmath, 50 digits) at `x = 0.7, 1.3, 2.1`, and if that fails at three points just off the real axis, and compared with the integrand; the tolerance is `10⁻¹⁵` relative. A special-function answer to an integrand with an elementary primitive is not wrong, and is listed separately from an unevaluated integral. Sage's `integrate` calls Maxima first, so the Sage and Maxima columns are not independent.

To rerun: `python3 repros/risch_family.py cas out.json` with `maxima`, `fricas` and `sage` on `PATH`, then `python3 repros/risch_family.py report out.json`.

## One step outside the class

[`Residue.lean`](../lean/CasAudit/Liouville/Residue.lean): for `f = N/(t − a)` with `a ≠ 0` in `F`, an elementary primitive forces `N(a) = z·(s a − a′)` for a constant `z` (`no_elementary_of_linear_residue`). With `s = 1`, `a = 1`, `N = x`: `x/(exp x − 1)` has no elementary primitive (`x_div_exp_sub_one_no_elementary`). This is the Rothstein–Trager condition at one linear factor. The general lemma behind it, `residue_at_simple_pole`, holds for logarithmic generators too. No procedure emits these yet; see [`OPEN.md`](../OPEN.md).
