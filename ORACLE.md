# The Oracle: Mathlib + Certified Ball/Interval Arithmetic (`LeanCert`, `Arb`)

For compilers, differential testing compares two implementations of one operational semantics (or an unoptimized reference evaluator against an optimizing pipeline) on closed ground inputs. Computer algebra systems have neither a shared denotational specification nor ground inputs: they rewrite open symbolic expressions containing multi-valued elementary and special functions under ambient or declared symbol assumptions.

In `casaudit`, the oracle is a **two-stage semantic refuter** backed by Mathlib's complex/real analysis and two certified real/complex interval engines:

1. **Stage 1 — Fast Certified Complex Ball Filter (`Arb` / `flint.acb`)**: evaluates candidate `(input, cas_output)` pairs on rational and Gaussian-rational environments $\rho \in \mathbb{Q}(i)^k$ using midpoint-radius complex balls at 128-bit precision (escalating to 512-bit when balls touch), enforcing explicit domain and branch-cut-interior guards on intermediate balls.
2. **Stage 2 — Kernel-Checked Refutation (`Lean 4.35.0` + `Mathlib v4.35.0` + `LeanCert`)**: translates confirmed counterexamples into Lean theorems proving that at a concrete witness $\rho$ satisfying every assumption given to the CAS, both expressions are well-defined and evaluate to unequal values in $\mathbb{C}$ (or $\mathbb{R}$), using foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

---

## 1. Concrete Data Structures

### 1.1 Expression IR and Domain Context (`src/casaudit/ir.py`, `lean/CasAudit/Expr.lean`)

Both the Python generator and the Lean verifier share a typed first-order expression tree `CasExpr`:

- **Atoms:** `Var(idx)`, `IntLit(n)`, `RatLit(p, q)` ($q > 0, \gcd(p,q)=1$), `I` ($i \in \mathbb{C}$), `Pi` ($\pi$).
- **Field operations:** `Neg`, `Add`, `Sub`, `Mul`, `Div`, `PowInt(e, n)` ($n \in \mathbb{Z}$).
- **Principal-branch elementary operations:** `Sqrt(e)`, `PowRat(e, p, q)` ($q \ge 2$), `Cpow(a, b)`, `Exp(e)`, `Log(e)`, `Arg(e)`, `Abs(e)`, `Conj(e)`, `Re(e)`, `Im(e)`, `Sin`, `Cos`, `Tan`, `Asin`, `Acos`, `Atan`, `Sinh`, `Cosh`, `Tanh`, `Asinh`, `Acosh`, `Atanh`.

Each variable carries an explicit `VarDomain` (`ComplexAny`, `RealAny`, `RealPos`, `RealNonneg`, `RealNeg`, `RealNonzero`), emitted both as native CAS declarations (`Symbol(..., real=True/negative=True)`, `SR.var(..., domain=...)` + `assume(...)`, Maxima `domain: complex; declare(z, complex)` or `assume(...)`, Giac `complex_mode` / `assume(...)`) and as Lean hypotheses (`EnvSatisfies Γ ρ`).

### 1.2 Partiality and Slit-Plane Guards (`DefinedAt`, `OffBranchCut`)

Mathlib's functions are total (`1 / 0 = 0`, `Complex.log 0 = 0`, `Complex.arg 0 = 0`, `Real.sqrt (-1) = 0`, `Real.log (-2) = Real.log 2`). Translating a CAS rewrite directly into an unguarded Mathlib inequality would manufacture false positives at poles and negative reals.

Instead:
- Every `CasExpr` is interpreted uniformly in `ℂ` (`eval : (Nat → ℂ) → CasExpr → ℂ`), embedding real variables via `(x : ℝ) : ℂ` so `Sqrt(-4)` is `(-4 : ℂ) ^ (1/2 : ℂ) = 2*I`, never `Real.sqrt (-4) = 0`.
- `DefinedAt ρ e : Prop` recursively asserts that no subexpression hits a pole or undefined base (`eval ρ b ≠ 0` for `Div a b`, `eval ρ a ≠ 0` for `Log a` and `Arg a`, `eval ρ a ≠ 0 ∨ 0 < (eval ρ b).re` for `Cpow a b`, `Complex.cos (eval ρ a) ≠ 0` for `Tan a`, `eval ρ a ≠ ±I` for `Atan a`, `eval ρ a ≠ ±1` for `Atanh a`).
- `OffBranchCut ρ e : Prop` strengthens `DefinedAt` by requiring arguments of `Log`, `Sqrt`, `PowRat`, `Cpow`, and `Arg` to lie in `Complex.slitPlane` ($\mathbb{C} \setminus (-\infty, 0]$), arguments of `Asin`/`Acos` outside $(-\infty, -1] \cup [1, \infty)$, `Acosh` outside $(-\infty, 1]$, and `Atanh` outside $(-\infty, -1] \cup [1, \infty)$. When `OffBranchCut` holds at $\rho$, clockwise vs. counter-clockwise closure conventions on branch cuts agree identically.

### 1.3 Complex Ball Witness (`ArbWitness` via `flint.acb`)

In `src/casaudit/oracle.py`, an `ArbWitness` stores:
- Exact environment $\rho : \text{Name} \to \mathbb{Q}(i)$ (pairs of `fractions.Fraction`).
- Precision $p \in \{128, 256, 512\}$ bits.
- `ball_in, ball_out : flint.acb` — rectangular midpoint-radius enclosures $[m_{\text{re}} \pm r_{\text{re}}] + [m_{\text{im}} \pm r_{\text{im}}]i$.
- Boolean flags `defined_ok` (every divisor / log-base ball strictly excludes $0$) and `off_cut` (every branch-cut argument ball strictly lies in the open slit domain, e.g., `ball.real > 0` or `not ball.imag.contains(0)` for $(-\infty, 0]$).
- Certified separation: `not ball_in.overlaps(ball_out)` implies $\llbracket e_{\text{in}} \rrbracket(\rho) \neq \llbracket e_{\text{out}} \rrbracket(\rho)$.

### 1.4 Kernel Certificate (`LeanCert` in `trust := "kernel"` mode)

By default, `LeanCert`'s `interval_decide` closes its Boolean certificate check with `native_decide`, adding a compiler-trust auxiliary axiom (`_native.native_decide.ax_*`). Every proof module in `lean/CasAudit/` sets:

```lean
set_option leancert.trust "kernel"
```

and pins every published refutation theorem with `#assert_trust kernel <thm>` plus a module-wide `Lean.collectAxioms` check in `lean/CasAudit/Audit.lean`. Real transcendental bounds needed in proofs (such as `0 < Real.sin 1` in `F14` and `693/1000 < Real.log 2` in `F15`) are discharged by `LeanCert` rational/dyadic Taylor enclosures inside Lean's kernel (`interval_decide` with zero `native_decide` and zero `sorry`), while quadrant/argument separations at Gaussian-integer witnesses such as $z = -2 + i$ (`F07`, `F10`, `F11`) are discharged algebraically via `Complex.arg` sign lemmas and `linarith`.

---

## 2. Estimated Stage Costs (Pending `repros/measure_costs.py` Benchmark Table)

| Stage | Operation | Typical Cost | Throughput / Scaling Bottleneck |
|---|---|---:|---|
| **Generator + `Arb` filter** | Evaluate `(e_in, e_out)` at 1 witness in `flint.acb` (128-bit) | ~30–70 µs | ~15k–30k checks/s/core in Python; negligible RAM (< 50 MB) |
| **CAS Simplification (batched)** | 1 expression through persistent worker (`SymPy` / `Maxima` / `FriCAS` / `Giac` / `Sage`) | 0.5–20 ms | Process startup dominates if unbatched (Sage ~2.2 s, FriCAS ~0.3 s, SymPy ~0.25 s); persistent JSON-line workers amortize startup to 0 |
| **CAS Internal Witness Check** | Substitute $\rho$ into `e_in` and `e_out` inside the target CAS | 0.5–8 ms | Catches AST printer/parser mismatches before touching Lean |
| **Lean Algebraic Proof** | `Complex.cpow` / `Complex.log` / `norm_num` / `ring` on warm `.lake` | 50–300 ms / thm | Module import of `Mathlib` + `LeanCert` adds ~1.5 s per file; batching theorems per module amortizes import cost |
| **Lean Kernel Interval Proof** | `interval_decide` (`leancert.trust = "kernel"`, Taylor depth 15–20, prec `-80`) | 150–800 ms / ineq | Kernel `Bool` reduction scales linearly in Taylor depth $\times$ bit-length; stays < 1 s for point inequalities |

---

## 3. Semantic Alignment & Failure Modes

### 3.1 Principal-Branch Alignment Across Systems and Mathlib

| Function | Mathlib (`ℂ`) | DLMF / `Arb` (`acb`) | SymPy 1.14 / Sage 10.10 / Giac 2.0 | Maxima 5.50 (`domain: complex`) / FriCAS 1.4 |
|---|---|---|---|---|
| `arg(z)` ($z \neq 0$) | `Complex.arg z` $\in (-\pi, \pi]$, `arg(-1) = π` | $(-\pi, \pi]$, `arg(-1) = π` | $(-\pi, \pi]$, `arg(-1) = π` | `carg(-1) = π` |
| `log(z)` ($z \neq 0$) | `Real.log ‖z‖ + arg z * I` | Cut $(-\infty, 0]$, upper-continuous | Principal `log`, cut $(-\infty, 0]` | Cut $(-\infty, 0]` |
| `sqrt(z)` | `z ^ (1/2 : ℂ)` | $\operatorname{Re}\sqrt{z} \ge 0$; $+i\sqrt{|x|}$ on $x < 0$ | Principal $\sqrt{z}$ | Principal under `domain: complex` |
| `z ^ (p/q)` | `Complex.cpow z (p/q)` | $\exp((p/q)\log z)$ | Principal in SymPy; Sage/Maxima default to real odd root unless `domain: complex` | Maxima `m1pbranch` / `domain: complex` |
| `asin(z)`, `acos(z)` | `Complex.arcsin`, `Complex.arccos` | Cuts $(-\infty, -1] \cup [1, \infty)$ | Principal DLMF cuts | Principal cuts |
| `atan(z)` | `Complex.arctan` | Cuts $-i[1,\infty) \cup i[1,\infty)$ | Principal cuts $\pm i[1,\infty)$ | Principal cuts |

### 3.2 Seven Oracle Failure Modes and Mitigations

1. **Mathlib junk values (`1/0 = 0`, `Real.log (-2) = Real.log 2`, `Real.sqrt (-1) = 0`, `Real.rpow (-8) (1/3)`):** Mitigated by interpreting all expressions in `ℂ` and requiring `DefinedAt ρ e_in ∧ DefinedAt ρ e_out` in every theorem statement.
2. **Real odd-root vs. principal complex power mismatch:** For $x = -8$, the real cube root is $-2$ while complex principal $(-8)^{1/3} = 1 + i\sqrt{3}$. Maxima (`domain: real`) and Giac (`complex_mode:=0`) intentionally use real odd roots on $\mathbb{R}$. Mitigation: audit complex fractional powers only under explicit complex mode (`domain: complex; declare(z, complex)` in Maxima; `complex_mode:=1` in Giac; complex symbols in SymPy/Sage), and require the CAS's *own* `subst(z = z0)` evaluator in the same session to disagree with its simplified expression.
3. **Branch-cut closure disputes ($\arg(-1) = +\pi$ vs. $-\pi$, and two-sided inverse-trig cuts):** DLMF §4.23 gives two-sided values on inverse-trigonometric cuts, and libraries differ on cut closure even when agreeing everywhere on the open cut complement: for example, at $z = -2i$, Mathlib's `Complex.arctan (-2*I)` gives $+\frac{\pi}{2} - \frac{i}{2}\ln 3$ whereas `Arb`/`SymPy` give $-\frac{\pi}{2} - \frac{i}{2}\ln 3$; at $z = 2$, `Arb` and `principalArcsin 2` give $\frac{\pi}{2} - i\ln(2+\sqrt{3})$ whereas `SymPy` gives $\frac{\pi}{2} + i\ln(2+\sqrt{3})$. Mitigation: require `OffBranchCut` (`RefutesRewriteOffCut` in `Expr.lean`) for cut-closure-independent findings, selecting Gaussian-rational witnesses $z_0 \in \mathbb{Q}(i) \setminus \mathbb{R}$ in the open analytic interior; when a defect lives specifically on a cut (e.g. $x = -2$ for `real=True`), verify against the target CAS's *own* ground point evaluation in the same session (`subst`/`evalf`) so only internal self-contradictions of that CAS's chosen closure are counted.
4. **Documented branch-ignoring or formal-contraction commands (`force=True`, `radcan`, `rootscontract`, `logcontract`, `lncollect`, `canonicalize_radical`, `powexpand`):** Excluded from the generator's soundness-audit action set. Only transformations whose specification claims value preservation under active assumptions (`simplify`, `powsimp`, `radsimp`, `trigsimp`, `refine`, `ratsimp`, `rectform`, `carg`, `normalize`, `complexElementary`, `trigsimplify`, `integrate`, `limit`, `solveset`, `ode2`/`desolve`, and eager constructor evaluation) are counted as soundness bugs.
5. **Removable algebraic singularities ($\frac{z^2-1}{z-1} \mapsto z+1$ at $z=1$):** Filtered out automatically because `DefinedAt ρ e_in` is false when the input denominator vanishes at $\rho$.
6. **Catastrophic cancellation / wide balls near cuts:** At 128-bit `acb` precision, expressions near a cancellation zero can produce overlapping balls (`false negative`, never a false positive). Escalating to 512-bit precision resolves near-cancellations while preserving soundness (`overlaps == False` is always a sound proof of inequality on `OffBranchCut` inputs).
7. **Isolated transcendental counterexamples:** Rational/Gaussian-rational sampling is refutation-complete for piecewise-continuous expressions whose error set has non-empty open interior in $\mathbb{R}^k$ or $\mathbb{C}^k$, because $\mathbb{Q}$ and $\mathbb{Q}(i)$ are dense. It misses bugs supported solely on measure-zero transcendental loci (e.g. $x = \pi$ only) unless symbolic probe points ($k\pi/m$, $e^k$) are added to the witness bank.
