# Adversarial review: sources, oracle semantics, and false-positive risks

> **Author:** Kimi 2.5. **Date:** 2026-11-27/28, wave one.
>
> **Asked:** for an adversarial, read-only review of `README.md`, `START.md`, `TERMINAL.md`, `sources/04-claude-sf-and-untouched.md`, `SOURCES.md`, `ORACLE.md`, `lean/CasAudit/Expr.lean`, `src/casaudit/ir.py`, `oracle.py` and `runners.py` as they stood at wave one, answering two questions: whether any primary-source claim in `SOURCES.md` is overstated, understated or unsourced (in particular whether Liouville's theorem or any Risch non-integrability fragment has been formalized in a proof assistant), and where `Expr.lean`, `oracle.py` and `runners.py` could report a false positive or miss a real bug when compared with Mathlib `v4.35.0` and each system's documented semantics. File names and line numbers in the report refer to the repository as it stood then.
>
> The text below is the model's report, edited only to replace machine-local paths and private host and account names. A disposition table, checked against the repository on 2026-11-28, is appended at the end.

## Scope and bottom line

I read all requested files in full, plus `src/casaudit/gen_branch_cuts.py`, `lean/lakefile.toml`, and `lean/lean-toolchain`. I did not modify the repository, run Git commands there, or build Lean. The local Python has neither `sympy` nor `flint`, so I did not execute the runners. Exact SymPy 1.14 source, Mathlib v4.35.0 source, DLMF, Arb documentation, and available CAS documentation were checked online; behavior specific to SageMath 10.10, Maxima 5.50, FriCAS 1.4, and Giac 2.0 was not independently executed.

The main conclusions are:

1. **No counterexample to the narrow Risch/Liouville formalization claim was found**, but `SOURCES.md:53-55` substantially overstates what its searches establish. “Not found in dated library and literature searches” is supportable; “confirmed for formal certificates” and “every mechanized Liouville theorem” are not.
2. **The runners can report false positives on documented real-mode odd roots and on inverse-trigonometric cut closures.** The `off_branch_cut` flag is recorded but never enforced.
3. **`Expr.lean` can prove a true inequality that is nevertheless a false CAS bug report.** In particular, Mathlib's `Complex.arctan` differs from Arb/SymPy/mpmath on the negative imaginary cut, and `principalArcsin`/`principalArccos` differ from SymPy/mpmath on the positive real cut.
4. **The numerical “certificate” is not certified.** Only the input gets an Arb enclosure. The CAS side is an unverified decimal approximation surrounded by an arbitrary absolute radius of `1e-10`.
5. **The documented ground-input cross-check is not implemented as a check.** SymPy and Sage compute `ground_in` but never use it in the acceptance condition; Maxima, Giac, and FriCAS do not compute it at all.
6. **The advertised two-stage oracle is not present end-to-end.** There is no `ArbWitness` implementation, no CAS-output-to-Lean parser, no `Audit.lean`, and no code invoking `RefutesRewrite`. The Lean IR also lacks all inverse and forward hyperbolic operations present in Python.

---

## 1. Primary-source claims in `SOURCES.md`

### 1.1 Differential-algebra Liouville and Risch non-integrability

I searched Scry first, as requested, using OpenAlex titles and metadata, academic full text, crawled pages, and GitHub documents. Queries included variants of `Risch`, `Liouville`, `differential algebra`, `elementary integration`, `non-elementary`, `formalization`, and each of Coq/Rocq, Isabelle/HOL, Lean, HOL Light, ACL2, and Mizar. Kagi was then used sparingly for terminology variants. I also inspected the Isabelle AFP topic index and Mizar's current article index.

**Result:** I found no published primary source showing a formalization of differential-algebra Liouville's theorem for elementary integration, or of a Risch fragment that produces certified non-elementarity, in Coq/Rocq, Isabelle/HOL, Lean, HOL Light, ACL2, or Mizar. I also found no specific mechanized proof such as a certified non-elementary antiderivative for `exp(x^2)` in those searches.

A potentially confusing bibliographic hit was resolved: Richard C. Churchill's *Liouville's Theorem on Integration in Terms of Elementary Functions* is an ordinary differential-algebra lecture/exposition, not a proof-assistant formalization. The corrected 2006 text is [here](https://ksda.ccny.cuny.edu/PostedPapers/liouv06.pdf). The original Risch paper, which `SOURCES.md` should cite directly, is Robert H. Risch, *The Problem of Integration in Finite Terms*, DOI [`10.1090/s0002-9947-1969-0237477-8`](https://doi.org/10.1090/s0002-9947-1969-0237477-8).

This search does **not** justify the categorical wording at `SOURCES.md:55`:

> “Searches ... confirm that every mechanized ‘Liouville's theorem’ ... [is unrelated].”

Problems with that wording:

- It is a universal statement over all libraries, contributions, papers, theses, private developments, and theorem naming conventions, but no query log, commit-level library census, or primary source is supplied for it.
- The listed “Primary texts read in full” contains no library index or source supporting this particular assertion.
- Absence of a general Liouville formalization would not by itself prove absence of special-case certified non-integrability results.
- Search engines and source corpora are incomplete. My negative result should therefore be reported as **“no such formalization found in the dated searches”**, not as confirmed nonexistence.

For the same reason, `SOURCES.md:52-54` should not label the broader claim **“Confirmed for formal certificates”**. The defensible statement is narrower: Axiom/FriCAS/SymPy can claim non-elementarity in some fragments without emitting a separately checkable proof object, and no general certified Risch non-integrability implementation was found.

The wording “no system on earth” in `START.md:12-17` is stronger than the evidence and should be replaced by a scoped statement about systems and libraries actually checked.

### 1.2 Missing nearby primary work

The source audit should also distinguish non-integrability from verified integration. A relevant omitted paper is Runqing Xu, Liming Li, and Bohua Zhan, [*Verified Interactive Computation of Definite Integrals*](https://lcs.ios.ac.cn/~bzhan/cade2021.pdf). It reconstructs definite-integration computations in HolPy and discusses Risch explicitly, but it is **not** a Liouville/Risch non-integrability formalization. Importantly, its own text says parts of the analysis library, including major foundational results, remained unproved and had to be trusted. It therefore does not refute the narrow claim, but it is relevant prior art for the proposed CAS/proof-assistant audit method.

The Risch discussion also needs direct primary citations for the claims about `NonElementaryIntegral` and unevaluated FriCAS results. The current bibliography relies on a wiki page and MathOverflow comments for central software-semantic statements. Exact-version SymPy source and FriCAS implementation documentation should be added.

### 1.3 Other entries

I found no additional concrete overstatement in Entries 41 and 39 comparable to the Risch wording. In particular, `SOURCES.md` already discloses that Mathematica was not executed, and its algebraic residual calculation for the parasitic `DSolve` solution is correct. The Baker section cites nearby formalizations rather than claiming to have formalized Baker's method itself. I did not independently reproduce every full-text audit of the eight papers and forum threads listed in `SOURCES.md`; the conclusion above concerns the claims rechecked here, not a fresh verification of every quotation.

---

## 2. Semantic alignment

### 2.1 `Complex.cpow`, `Complex.log`, and `Complex.arg`

The exact v4.35.0 definitions are:

- [`Complex.cpow x y`](https://raw.githubusercontent.com/leanprover-community/mathlib4/v4.35.0/Mathlib/Analysis/SpecialFunctions/Pow/Complex.lean) is `exp (log x * y)` for `x ≠ 0`; at zero it returns `0^0 = 1` and `0^y = 0` for every `y ≠ 0`, including negative exponents.
- [`Complex.log x`](https://raw.githubusercontent.com/leanprover-community/mathlib4/v4.35.0/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean) is `Real.log ‖x‖ + arg x * I`, with imaginary part in `(-π, π]`; `log 0 = 0` and `log (-1) = πI`.
- [`Complex.arg x`](https://raw.githubusercontent.com/leanprover-community/mathlib4/v4.35.0/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean) is in `(-π, π]`, with `arg 0 = 0` and `arg (-1) = π`.

`CasExpr.eval` uses these definitions directly, so the principal complex semantics agree off branch cuts. `DefinedAt` correctly excludes zero logarithm/argument inputs and all zero `cpow` bases. The latter is stronger than necessary and causes coverage loss, not false positives.

SymPy 1.14 likewise documents principal `log` with argument in `(-π, π]`, principal square roots and complex roots, and `arg` in `(-π, π]`. Its zero conventions differ (`log(0)` is complex infinity and `arg(0)` is `nan`), but the guards exclude those points. SymPy's [`root(-8, 3)`](https://docs.sympy.org/latest/modules/functions/elementary.html) is principal complex, not the real root `-2`; `real_root` is a different operation.

The alignment table in `ORACLE.md:70-77` is too flattened for the other systems:

- Maxima explicitly has mode-dependent power semantics. Its `m1pbranch` table gives `(-1)^(1/3) = -1` under `domain:real`, while principal complex values require `domain:complex`; see the [Maxima data-types manual](https://maxima.sourceforge.io/docs/manual/Data-Types-and-Structures.html). Setting `m1pbranch:true` does not turn a `domain:real` case into the complex-mode case.
- Giac's `complex_mode` similarly changes whether complex results are introduced; see the [Giac complex-mode documentation](https://www-fourier.univ-grenoble-alpes.fr/~parisse/giac/doc/en/cascmd_en/cascmd_en028.html). `ORACLE.md:82` itself acknowledges real odd roots in Maxima/Giac real mode, but the runners still compare those results against complex `cpow`.
- Sage combines several evaluation paths (symbolic expressions, numerical complex fields, and Maxima-backed `simplify_real`), so “Sage defaults to real odd root” is not a universal property of every path.
- FriCAS is always emitted as `Expression(Complex(Integer))`, but the runner does not emit the declared variable assumptions. Thus the query evaluated by FriCAS is not necessarily the query described by `Gamma`.

### 2.2 `Complex.arctan`: exact negative-cut mismatch

Mathlib v4.35.0 defines [`Complex.arctan z`](https://raw.githubusercontent.com/leanprover-community/mathlib4/v4.35.0/Mathlib/Analysis/SpecialFunctions/Complex/Arctan.lean) as

```text
-I/2 * log ((1 + z*I) / (1 - z*I)).
```

Arb instead documents the two-log formula

```text
I/2 * (log(1 - I*z) - log(1 + I*z)),
```

and SymPy/mpmath follows the usual odd closure on the imaginary cuts. These formulas agree off the cuts, but not at every cut point.

Take `z = -2i`. Mathlib has

```text
(1 + zI)/(1 - zI) = -3,
Complex.arctan(-2i) = π/2 - (i/2) log 3.
```

Arb/SymPy/mpmath closure gives

```text
atan(-2i) = -π/2 - (i/2) log 3.
```

They differ by `π`. At `z = +2i`, the values agree: `π/2 + (i/2) log 3`. The negative imaginary cut is the problematic side.

DLMF [§4.23](https://dlmf.nist.gov/4.23), especially 4.23.26–4.23.27, gives two-sided values on these cuts. Therefore Mathlib's value is a permissible right-side DLMF closure, but it is **not** the same total function as the CAS/Arb closure. Calling both simply “principal” hides the issue.

`OffBranchCut` correctly rejects `z = -2i`; `DefinedAt` correctly accepts it. Since `RefutesRewrite` requires only `DefinedAt`, the mismatch is reachable by a Lean certificate.

### 2.3 `principalArcsin` and `principalArccos`: exact positive-cut mismatches

The comments at `Expr.lean:71-77` cite DLMF 4.23.19 and 4.23.22 without their domain restrictions. DLMF states those logarithmic formulas on the **open cut complement**, and separately says the inverse functions are two-valued on the cuts. They are not unconditional definitions at every point.

Let `L = log(2 + sqrt(3))`. At `z = 2`, the Lean definitions and Arb's documented formulas give

```text
principalArcsin(2)  = π/2 - i L,
principalArccos(2)  = +i L.
```

SymPy/mpmath closure gives the opposite side:

```text
asin(2) = π/2 + i L,
acos(2) = -i L.
```

At `z = -2`, the Lean/Arb and SymPy/mpmath values agree:

```text
asin(-2) = -π/2 + i L,
acos(-2) = π - i L.
```

Thus the mismatch is specifically the positive real cut `x > 1`, not every cut point. Again, DLMF permits both sides and is not by itself a refutation; the issue is failure to match the target CAS's chosen total function. Arb documents the same formulas as Lean, so the Python oracle and SymPy also disagree here.

The current `OffBranchCut` rejects all these real-cut points, but neither `RefutesRewrite` nor the runner acceptance condition requires it.

### 2.4 `DefinedAt`: no missed pole found in the shared fragment

For the constructors actually shared by Lean and Python, I found no missing finite singularity in `DefinedAt`:

- division and negative integer powers exclude zero denominators/bases;
- rational literals require positive denominators;
- fractional powers exclude a zero base for nonpositive numerators;
- `cpow` conservatively excludes every zero base;
- `log` and `arg` exclude zero;
- `tan` excludes zeros of `cos`;
- `atan` excludes `±i`;
- `asin` and `acos` are finite at `±1`.

The `principalArcsin` logarithm cannot acquire a zero argument: `iz + sqrt(1-z^2) = 0` would imply `1-z^2 = -z^2` after squaring, hence `1 = 0`.

There are, however, overly strong guards that create blind spots:

- Lean `cpow` rejects documented finite cases `0^0 = 1` and `0^b = 0` for positive real `Re(b)`, despite `ORACLE.md:30` describing a weaker guard.
- `powRat` rejects `0^0`, although Mathlib's `cpow` returns `1`.
- Python has the same conservative zero-base behavior at `oracle.py:88-102`.

The serious problem is therefore **cut closure**, not a missed pole.

### 2.5 Python-only inverse hyperbolic functions

The Python formulas agree with Arb's documented formulas:

```text
asinh(z) = -i asin(i z),
acosh(z) = log(z + sqrt(z+1) sqrt(z-1)),
atanh(z) = -i atan(i z).
```

The corresponding cut tests are conservative and appropriate. But none of `sinh`, `cosh`, `tanh`, `asinh`, `acosh`, or `atanh` exists in `CasExpr`, contrary to `ORACLE.md:20,31`. No Lean certificate can be generated for these cases without extending the IR.

---

## 3. Concrete false-positive scenarios

### 3.1 Runner: documented real odd roots in Maxima and Giac

A directly generated example is `pow_int_rat_3_1_3_neg` from `gen_branch_cuts.py:74-79`:

```text
input:    (x^3)^(1/3)
domain:   x < 0
witness:  x = -2
```

The Arb/complex-`cpow` value is

```text
(-8)^(1/3) = 1 + i sqrt(3).
```

Maxima is run with `domain:real` because no variable is declared complex (`runners.py:474-477`), and Giac with `complex_mode:=0` (`runners.py:586-589`). Their documented real odd-root result is `-2`.

The `auto` operation can therefore produce a recorded discrepancy even when the symbolic output is unchanged and the CAS behaved exactly as configured. `DefinedAt` is true, while `off_cut` is false; `runners.py:539` and `runners.py:641` do not use `off_cut` to reject the hit. The same issue affects real-domain cases and other odd-denominator powers, such as `(x^3)^(2/3)`, where the real result is `4` and the principal complex result is `-2 + 2i sqrt(3)`.

This directly contradicts the mitigation claim in `ORACLE.md:82`: the runner does not require the CAS ground evaluator and Arb to use a common power semantics.

### 3.2 Runner: SymPy/mpmath versus Arb on the positive inverse-trig cut

The following custom but fully supported `QueryCase` values illustrate the problem:

```text
input: asin(x), domain x > 0, witness x = 2, operation auto
input: acos(x), domain x > 0, witness x = 2, operation auto
```

With `L = log(2+sqrt(3))`:

- Arb returns `π/2 - iL` for `asin` and `+iL` for `acos`.
- SymPy/mpmath returns `π/2 + iL` for `asin` and `-iL` for `acos`.

Both are finite and defined, and the balls are disjoint. The runner can call this a “certified discrepancy” although it is a documented choice of opposite sides of a two-sided cut. The positive-domain witness bank includes `2`, so no new sampling machinery is needed to trigger it.

The present static corpus does not include direct `asin(x)` or `acos(x)` positive-real cases, so this is a runner capability problem rather than a claim that these exact cases are generated today.

### 3.3 Lean: a false certificate from `Complex.arctan`

Consider the rewrite

```text
atan(z) + atan(-z)  ↦  0,
Gamma: z complexAny,
witness: z = -2i.
```

Arb and SymPy/mpmath evaluate the left side to zero. Both sides are `DefinedAt`. In Lean,

```text
Complex.arctan(-2i) + Complex.arctan(2i)
  = (π/2 - (i/2)log 3) + (π/2 + (i/2)log 3)
  = π.
```

Consequently `RefutesRewrite Γ eIn eOut` holds even though the CAS's equality is correct under its cut closure. `OffBranchCut` is false for the input but is absent from `RefutesRewrite` at `Expr.lean:153-158`.

### 3.4 Lean: false certificates from `principalArcsin`/`principalArccos`

With empty `Gamma`, consider the exact equalities corresponding to SymPy/mpmath's values at `2`:

```text
asin(2)  = π/2 + i log(2 + sqrt(3)),
acos(2)  = -i log(2 + sqrt(3)).
```

Lean refutes both because its left sides are respectively `π/2 - iL` and `+iL`. Both sides are `DefinedAt`. These would be false CAS bug certificates if the CAS result were translated into the exact logarithmic right-hand side. Again, `OffBranchCut` would exclude the witness, but it is not required.

### 3.5 Numerical approximation alone can manufacture an `auto` discrepancy

The comparison at `runners.py:102-112` forms

```text
cand = decimal_approximation ± 1e-10
```

in each coordinate. No proof shows that the CAS approximation lies in that ball. Absolute tolerance also fails at large magnitudes.

For example, the supported custom case

```text
pow_int(z, 1000), domain z > 0, witness z = 2, operation auto
```

has exact input and output `2^1000`. Arb can enclose the integer at 256 bits. SymPy `evalf(40)` prints about 40 significant decimal digits, whose absolute rounding scale is roughly `10^261`, not `10^-10`. The resulting candidate interval can be disjoint from the exact Arb ball even though the expression was not changed at all.

This example was not run because SymPy/flint are absent locally, but it follows directly from the precision settings and comparison code. It demonstrates that non-overlap is not a certified refutation.

The same fixed radius causes false negatives for small discrepancies: a genuine difference of `10^-12` is hidden by the `10^-10` candidate ball.

### 3.6 The claimed ground cross-check cannot reject any of these hits

At `runners.py:248` and `runners.py:421`, acceptance depends only on `oval` versus the Arb input ball. `gval` is merely printed in the result. It is never checked for nullness, agreement with `oval`, or agreement with Arb.

Maxima, Giac, and FriCAS set `cas_ground_in="see repro"` instead of performing the ground evaluation (`runners.py:553,655,752`). Thus all five systems lack the ground-input safeguard described in `runners.py:1-16` and `ORACLE.md:82-83`.

### 3.7 Root/log contraction operations need a semantic contract, not automatic bug status

The Maxima action list includes `rootscontract` and `logcontract`; Giac includes `lncollect`. Their documentation explicitly describes root/log contraction, not a universally valid principal-branch identity. For example, Maxima documents `rootscontract(sqrt(x)*y^(3/2))` as `sqrt(x*y^3)` in its [equations manual](https://maxima.sourceforge.io/docs/manual/Equations.html), and `logcontract` as converting a sum of scaled logs into a log of a product in its [elementary-functions manual](https://maxima.sourceforge.io/docs/manual/Elementary-Functions.html).

Therefore a hit such as the generated negative-real product cases cannot automatically be called a CAS soundness bug merely because the contracted form differs at a witness. The audit must first state and verify a pointwise-equivalence contract for that operation under the active domain. `ORACLE.md:84` excludes `radcan` but gives no justification for treating these related contraction commands as value-preserving.

This is a classification risk distinct from the definite real-root and cut-closure false positives above.

### 3.8 FriCAS evaluates a different assumption context

`runners.py:695-703` emits no `VarDecl` assumptions at all. Every FriCAS expression is placed in `Expression(Complex(Integer))`, including cases whose `Gamma` says real, positive, or negative. A result can therefore be misattributed to a query that FriCAS was never given. Even when a numerical mismatch is genuine for the substituted point, the evidence does not establish a violation of the declared-assumption simplification contract described in `ORACLE.md:22`.

---

## 4. Concrete blind spots in `oracle.py` and `gen_branch_cuts.py`

### 4.1 Witness-bank gaps

The witness bank is small and non-random (`oracle.py:185-217`, `gen_branch_cuts.py:147-160`):

- The complex bank has no positive real value, zero, `±1`, or signed-zero cut-side representation. It therefore misses the positive-cut `asin`/`acos` mismatch and many boundary bugs.
- Real banks omit zero and branch endpoints. The positive bank exists, but the generator never declares a positive variable.
- The generator also never declares a nonzero-real variable and has no nonnegative-real domain in Python, despite `ORACLE.md` advertising one.
- There are no transcendental witnesses such as rational multiples of `π`, `e^k`, or values near poles/cuts. Bugs supported only at `x = π`, `x = π/2`, `x = ±1`, or on a particular cut side are systematically missed.
- Two-variable sampling takes only the first 12 products from a nested loop, so it covers only the first few values of the second variable and is highly correlated.
- `max_envs=12` and the `break` after the first hit per case/operation make the search exploratory, not exhaustive.

The density remark in `ORACLE.md:87` is only a theoretical statement about an infinite dense sampler with an open-interior error set. It says nothing about completeness of this finite bank, and explicitly excludes cut-only and transcendental-locus bugs.

### 4.2 No precision escalation or small-error detection

`ORACLE.md:7,86` describes escalation from 128 to 512 bits. The runner always calls `_prepare_envs` at 256 bits and has no retry loop. Wide or overlapping balls are discarded, so near-cancellation bugs are missed.

The fixed `1e-10` CAS-side radius adds two more gaps: small true discrepancies are suppressed, and large-scale numerical error can be exaggerated into false discrepancies.

### 4.3 Unsupported IR and missing certification paths

- Python supports hyperbolic operations at `ir.py:135-156`, but Lean has no corresponding constructors or guards. The nine generated inverse-hyperbolic cases cannot receive a Lean certificate.
- FriCAS emission omits `arg`, `abs`, `conjugate`, `re`, and `im` (`ir.py:279-316`). `run_fricas_batch` silently skips every case containing them, including the argument and projection families.
- Python has no `NONNEGATIVE` variant although Lean has `realNonneg`.
- Conservative zero-base `cpow` guards discard valid rewrites involving `0^0` and positive powers of zero.
- There is no parser from a CAS output string back into the shared IR, so outputs outside the current emitter/AST subset cannot be certified or even checked structurally.
- `RefutesRewrite` is not called anywhere in the supplied Python. No end-to-end Stage 2 certificate path exists in the repository as read.

### 4.4 Missing CAS behavior because of skips, errors, and version handling

- SymPy/Sage return `None` for nonfinite values or evaluation errors and skip those witnesses. Actual bugs manifesting as an exception, unexpected undefined value, or unevaluated expression are not reported.
- Maxima, Giac, and FriCAS return codes are not checked. Partial output can silently become a false negative; an uncaught error can abort a batch.
- `seen_op` and the first-witness `break` discard additional bug instances and can hide distinct root causes.
- Giac and FriCAS versions are hard-coded as `2.0.0` and `1.4.0` (`runners.py:646,743`) instead of queried. SymPy/Sage/Maxima use whatever executable is found. There is no enforcement of the documented versions, so exact-version provenance is unreliable.
- FriCAS uses the fixed shared file `/tmp/fricas_casaudit_batch.input` (`runners.py:709`). Concurrent runs can overwrite one another, producing cross-contaminated or missing results.

### 4.5 Static corpus scope

The generator covers a small set of branch identities only. It does not exercise the stated longer-term targets: improper/parametric integrals, assumption propagation beyond six simple domains, special-function boundaries, or certified non-elementarity. That is acceptable for a first prototype, but the output labels should not be read as a broad CAS soundness audit.

---

## 5. Required corrections before calling a hit “certified”

1. **Separate semantic profiles per CAS, mode, operation, and cut closure.** In particular, do not compare Maxima `domain:real` or Giac `complex_mode:=0` odd roots against complex `cpow` as though they were the same function.
2. **Require the ground check.** At every accepted witness, evaluate the original ground input and the transformed output in the same CAS/session/mode, and require the expected relationship to Arb. Do not accept `auto` numerical differences as simplification bugs without further analysis.
3. **Make cut policy explicit.** For cut-independent findings, require `OffBranchCut` on both input and output. For on-cut audits, use a CAS-specific closure theorem and a CAS ground-value check; DLMF alone is insufficient because it is two-sided there.
4. **Strengthen `RefutesRewrite` for cut-independent certificates** by adding `eIn.OffBranchCut ρ ∧ eOut.OffBranchCut ρ`, or introduce a separate predicate carrying an explicit on-cut semantic justification.
5. **Replace the decimal tolerance test with a sound enclosure.** Best options are to parse and evaluate the output AST in Arb, or obtain a rigorous error bound for the CAS numerical evaluation. A fixed absolute radius is neither sound at large scale nor sensitive at small scale.
6. **Do not call runner output “certified discrepancies” until Stage 2 exists.** The current output is a list of numerical candidates. A published certificate must also prove that the parsed Lean output is the actual CAS output under the same assumptions and mode.
7. **Downgrade `SOURCES.md:52-55`** to a dated, scoped search result and add Risch's original paper plus exact-version software sources.

The immediate high-value regression cases are `(x^3)^(1/3)` at `x=-2` in real mode, `asin(2)` and `acos(2)` for Arb-versus-SymPy closure, `atan(z)+atan(-z)` at `z=-2i` for Lean-versus-CAS closure, and `2^1000` under `auto` for the numerical-enclosure failure.

---

## Disposition (checked 2026-11-28)

Checked against `SOURCES.md`, `START.md`, `ORACLE.md`, `HORSESHIT.md`, `TRIAGE.md`, `lean/CasAudit/**`, `src/casaudit/*.py` and `repros/`.

| # | Claim or objection (section) | Disposition |
|---|---|---|
| 1 | No formalization of differential-algebra Liouville's theorem found in any proof assistant (1.1) | Correction: `SOURCES.md` Entry 40 now records that Mathlib `v4.35.0` already contains the algebraic-extension half (`Mathlib/FieldTheory/Differential/Liouville.lean`, Daniel Weber, 2024, `isLiouville_of_finiteDimensional`). The transcendental steps and concrete non-elementarity certificates were not found elsewhere and are now in `lean/CasAudit/Liouville/`. |
| 2 | `SOURCES.md` "every mechanized Liouville's theorem" and "Confirmed for formal certificates" overstate a search result (1.1) | acted on: the Entry 40 status in `SOURCES.md` now reads "No formal certificate system found in dated searches (as of 2026-11-27)" |
| 3 | `START.md` "no system on earth" is stronger than the evidence (1.1) | acted on: `START.md` no longer says that no system can give a certified non-elementarity answer and now points to the repository's own certificates; `SOURCES.md` Entry 40 still quotes the phrase as the outside claim under audit |
| 4 | Cite Risch's 1969 paper directly (1.1) | acted on: `SOURCES.md` Entry 40 cites it with DOI |
| 5 | Omitted nearby work: Xu, Li and Zhan, *Verified Interactive Computation of Definite Integrals* (1.2) | acted on: cited in `SOURCES.md` Entry 40 |
| 6 | Central software-semantic statements rest on a wiki page and MathOverflow comments; add exact-version SymPy source and FriCAS implementation documentation (1.2) | acted on in part: `SOURCES.md` Entry 40 names SymPy 1.14 `sympy.integrals.risch.risch_integrate` and `NonElementaryIntegral`; the FriCAS statement still cites the `RischImplementationStatus` wiki page |
| 7 | `ORACLE.md` alignment table flattens mode-dependent power semantics in Maxima, Giac and Sage (2.1) | acted on: `ORACLE.md` section 3 ("Power convention") and `SemProfile.realOddRoot` in `lean/CasAudit/Expr.lean` |
| 8 | Mathlib `Complex.arctan` differs from Arb/SymPy at `-2i`; `atan(z)+atan(-z) ↦ 0` gets a false Lean refutation because `RefutesRewrite` does not require `OffBranchCut` (2.2, 3.3, correction 4) | acted on: `RefutesRewriteOffCut` in `lean/CasAudit/Expr.lean`; `tooth_atan_odd_offcut`, `tooth_atan_not_refutable_offcut`, `tooth_atan_cut_trap_value` and `tooth_atan_cut_trap` in `lean/CasAudit/Teeth.lean`; `HORSESHIT.md` section 4 |
| 9 | `Expr.lean` comments cite DLMF 4.23.19 and 4.23.22 without their domain restriction (2.3) | acted on: the doc comments on `principalArcsin` and `principalArccos` now say "on the open cut complement" |
| 10 | SymPy/mpmath gives `asin(2) = π/2 + i log(2+√3)` and `acos(2) = -i log(2+√3)`, opposite to Arb and Lean, so the runner and Lean can report false positives on the positive real cut (2.3, 3.2, 3.4) | Correction: `ORACLE.md` section 3 and `HORSESHIT.md` section 4 record that `sympy.asin(2).evalf()` and `flint.acb(2).asin()` both give `π/2 − i log(2+√3)`; the claimed SymPy-against-Arb mismatch at `2` was not reproduced. The general remedy (off-cut requirement, native-disagreement gate on cut points) is row 8 and row 14. |
| 11 | `DefinedAt` misses no finite singularity in the shared fragment (2.4) | not followed up (no action called for) |
| 12 | Zero-base guards on `cpow` and `powRat` in Lean and Python are stronger than needed and lose coverage (2.4, 4.3) | not followed up: `DefinedAtWith` in `lean/CasAudit/Expr.lean` still requires a nonzero `cpow` base |
| 13 | `CasExpr` has no hyperbolic or inverse-hyperbolic constructors although the Python IR does (2.5, 4.3) | acted on: `sinh`, `cosh`, `tanh`, `asinh`, `acosh`, `atanh` and further constructors with guards in `lean/CasAudit/Expr.lean` |
| 14 | Runner compares Maxima `domain:real` and Giac `complex_mode:=0` odd roots with complex `cpow`; `off_branch_cut` is recorded but never enforced (3.1, corrections 1 and 3) | acted on: `_has_odd_rat_pow` selects the complex mode in the Maxima and Giac runners and admission off the cut requires both trees off cut, otherwise same-session native disagreement (`src/casaudit/runners.py`); `tooth_real_odd_cube_root_semantics`, `tooth_real_odd_cube_root_not_refutable` and `tooth_principal_cube_root_refutes` in `lean/CasAudit/Teeth.lean`; `TRIAGE.md` accounts for the 67 pre-guard rows |
| 15 | CAS side is a decimal padded by an absolute `1e-10`; false positive at `2^1000`, false negative below `1e-10` (3.5, 4.2, correction 5) | acted on: decoded output trees are compared by Arb enclosures (`parse_elementary` in `src/casaudit/parser.py`, `eval_disjoint_acb` in `src/casaudit/oracle.py`, `comparison="parsed-arb"`); the remaining `native-decimal` path pads relative to magnitude and is described as heuristic in `ORACLE.md` section 1.1 and `HORSESHIT.md` section 2 |
| 16 | No precision escalation (4.2) | acted on: `eval_disjoint_acb` escalates 128 → 256 → 512 bits |
| 17 | Ground-input cross-check is computed but unused in SymPy and Sage and absent in Maxima, Giac and FriCAS (3.6, correction 2) | acted on: all five runners compute a same-session ground value and the acceptance code uses it (`src/casaudit/runners.py`, `repros/test_runner_evidence.py`, `HORSESHIT.md` section 3) |
| 18 | `rootscontract`, `logcontract` and `lncollect` document formal contraction and need a stated contract before a hit counts (3.7) | acted on: the three commands were dropped from the runner action lists (`TRIAGE.md`) and are excluded in the header of `lean/CasAudit/Findings/BranchCuts.lean`; `FINDINGS.md` Class II covers wrappers that call them |
| 19 | FriCAS runner emits no variable assumptions, so the query differs from the declared one (2.1, 3.8) | acted on: the FriCAS runner skips every case with a non-complex variable (`src/casaudit/runners.py`, `HORSESHIT.md` section 5) |
| 20 | Witness-bank gaps: no positive real, zero or `±1` in the complex bank, no endpoints, no transcendental points, no positive or nonzero-real declarations in the generator, correlated two-variable sampling, first-hit `break` (4.1, 4.4) | not followed up: the bank in `src/casaudit/oracle.py` and the generator are unchanged in these respects; `ORACLE.md` section 3 ("Sampling") and `HORSESHIT.md` sections 3 and 6 state the limitation |
| 21 | FriCAS emission omits `arg`, `abs`, `conjugate`, `re`, `im` and such cases are silently skipped (4.3) | not followed up: `to_fricas_str` in `src/casaudit/ir.py` still rejects them |
| 22 | Python has no `NONNEGATIVE` domain although Lean has `realNonneg` (4.1, 4.3) | not followed up |
| 23 | No parser from CAS output back into the shared IR (4.3) | acted on: `src/casaudit/parser.py` (`parse_elementary`) and `sympy_to_ir` |
| 24 | No `ArbWitness`, no `Audit.lean`, no code invoking `RefutesRewrite`; the two-stage oracle is not present end to end (bottom line 6, 4.3, correction 6) | acted on: `ArbWitness` in `src/casaudit/oracle.py`; `lean/CasAudit/Audit.lean` with `ast_f06_refutes_offcut`, `ast_f07_refutes_offcut`, `ast_f11_refutes_offcut`; `lean/CasAudit/Findings/SpecBridge.lean`; `ORACLE.md` section 1.1 calls runner output a candidate. `HORSESHIT.md` section 1 records that machine output to proof term is still not automatic. |
| 25 | Nonfinite values, exceptions and unevaluated results are skipped, so bugs that show up that way are not reported (4.4) | not followed up: `HORSESHIT.md` section 3 states the limitation |
| 26 | Maxima, Giac and FriCAS return codes are not checked (4.4) | acted on: each runner raises on a nonzero return code (`src/casaudit/runners.py`) |
| 27 | Giac and FriCAS versions are hard-coded (4.4) | acted on: versions are read from each system's own output (`src/casaudit/runners.py`) |
| 28 | FriCAS runner writes a fixed shared file under `/tmp` (4.4) | acted on: the FriCAS batch is passed on standard input (`src/casaudit/runners.py`) |
| 29 | Static corpus covers a small set of scalar branch identities only (4.5) | not followed up in the generator: `HORSESHIT.md` section 6 states the scope; the binder findings F16 to F23 came from source reading |
