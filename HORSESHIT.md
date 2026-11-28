# What Still Feels Like Horseshit (`HORSESHIT.md`)

An honest self-audit of what is solid in `casaudit` right now versus where the current pipeline still relies on manual glue, heuristic tolerances, or narrow problem framing. Naming a limitation does not excuse it; each item below names the concrete defect in our own tooling and what replaces it.

---

## 1. The Hand-Translation Seam Between CAS Output and Lean Theorem

**What happens today:** Every theorem in `lean/CasAudit/Findings/` (`F01`–`F23`) is genuinely checked by the Lean 4.35.0 kernel (`propext`, `Classical.choice`, `Quot.sound` only, enforced by `set_option leancert.trust "kernel"` and `lean/CasAudit/Audit.lean`), and `repros/verify_findings.py` re-executes the live CAS binaries against 256-bit `Arb` balls. **However, a human/model still wrote the Lean theorem statement from the CAS output.**

**Why that is horseshit:** If a translator mis-parenthesizes a CAS output or maps a CAS operator onto the wrong Mathlib constant, Lean proves a true mathematical theorem about an expression the CAS did not emit. In `compiler-audit`, the compiler binary itself ran on the input; in `spice-smt-bench` and `obend`'s `Obend.Judge.registry`, untrusted solver output is parsed mechanically by a total decoder.

**Fix:** Parse exact machine AST dumps (`SymPy` `srepr`, `Maxima` Lisp S-expressions, `FriCAS` `InputForm`, `Giac` prefix trees, `Sage` expression trees) directly into `CasExpr`, bind the SHA-256 digest of the raw CAS transcript + version string, and emit `RefutesRewriteOffCut` proofs automatically with zero hand-edited theorem statements.

---

## 2. Decimal-Tolerance Comparison on the CAS Side in `runners.py`

**What happens today:** In `src/casaudit/runners.py`, the input expression `e_in` gets a genuine 256-bit `flint.acb` enclosure `B_true`, **but the CAS output `e_out` does not.** Instead, `runners.py` asks the target CAS to float-evaluate `e_out` (`evalf(35)`, `bfloat`, `Complex(Float)`) and wraps the resulting decimal string in a heuristic radius `max(1e-10, |B_true| * 1e-25)` (`_decimal_pair_disjoint_from_acb`).

**Why that is horseshit:**
1. It trusts the **target CAS's own floating-point evaluator** on `e_out` (which can have bugs of its own—e.g., Giac 2.0.0's double-precision `acosh(-0.5)` negates the imaginary part relative to exact `acosh(-1/2)`!).
2. A heuristic decimal pad is not a certified ball: at huge magnitudes (`2^1000` at 35 decimal digits, absolute rounding ~`10^266`) a `1e-25` relative pad is sound, whereas near subtle cancellations a `1e-10` floor hides real `1e-12` discrepancies.

**Fix:** Once `e_out` is parsed back into `ir.Expr`, evaluate **both** `e_in` and `e_out` directly inside `flint.acb` (escalating precision 128 → 512 → 2048 bits when balls overlap) or FLINT 3's exact algebraic/transcendental field engine (`qqbar_t` / Calcium `ca_t`).

---

## 3. Unenforced Ground-Input Cross-Checks in `runners.py`

**What happens today:** `ORACLE.md` §3.2 states that on-cut findings are cross-checked against the target CAS's own ground point evaluation in the same session, yet `runners.py` computes `ground_vals` only for SymPy and Sage (without gating acceptance on it) and writes `"see repro"` for Maxima, Giac, and FriCAS.

**Why that is horseshit:** Prose in `ORACLE.md` got ahead of the batch runner. While every published finding `F01`–`F23` was verified individually in-session (and in `repros/verify_findings.py`), the batch discovery runner itself does not yet enforce the gate it advertises.

**Fix:** Compute `ground_in` in all five batch runners and enforce a strict two-tier acceptance contract:
- **Tier A (`OffBranchCut`):** `e_in` and `e_out` are both strictly `OffBranchCut` at $\rho$ in `Arb` (`RefutesRewriteOffCut`—cut-closure independent).
- **Tier B (On-cut internal contradiction):** `OffBranchCut` fails at $\rho$, so acceptance requires *both* `Arb` separation *and* internal disagreement between the CAS's own ground evaluation of `e_in(z0)` and `e_out(z0)` in the same session/mode.

---

## 4. Cut-Closure Traps (`RefutesRewrite` Without `OffBranchCut`)

**What happens today:** `lean/CasAudit/Expr.lean` defines both `RefutesRewriteOffCut` (requiring `OffBranchCut`) and `RefutesRewrite` (requiring only `DefinedAt`).

**Why `RefutesRewrite` alone is dangerous:** On the open cut complement (`OffBranchCut`), Mathlib, DLMF, `Arb`, SymPy, Sage, Maxima, FriCAS, and Giac agree on every elementary function. *On* two-sided inverse-trigonometric cuts, DLMF §4.23 gives two boundary values and systems legitimately choose different closures:
- At $z = -2i$, Mathlib's `Complex.arctan (-2*I)` evaluates to $+\frac{\pi}{2} - \frac{i}{2}\ln 3$, whereas `Arb` and `SymPy` evaluate `atan(-2j)` to $-\frac{\pi}{2} - \frac{i}{2}\ln 3$. Consequently, `RefutesRewrite` on `atan(z) + atan(-z) -> 0` at $z = -2i$ is **provable in Lean** even though `atan(z) + atan(-z) = 0` holds identically in SymPy/Arb!
- At $z = 2$, `principalArcsin 2` and `Arb` give $\frac{\pi}{2} - i\ln(2+\sqrt{3})$, whereas `SymPy` gives $\frac{\pi}{2} + i\ln(2+\sqrt{3})$.

**Fix:** Never accept an automated `RefutesRewrite` certificate on a cut unless accompanied by an explicit theorem proving that the target CAS's *own* evaluation or limit from the analytic interior contradicts the rewrite; default all automated Stage-2 emission to `RefutesRewriteOffCut` + planted negative ("#tooth") tests that verify `atan(z) + atan(-z) -> 0` cannot be falsely flagged.

---

## 5. FriCAS Type-Tower vs. Assumption-Table Mismatch

**What happens today:** `run_fricas_batch` places every expression into `Expression(Complex(Integer))` and drops `VarDecl` domain constraints (`real`, `positive`, `negative`), while skipping `arg`, `abs`, `conj`, `re`, and `im`.

**Why that is horseshit:** FriCAS is an Axiom-family typed computer algebra system—domain assumptions live in algebraic domain constructors (`RealClosure(Fraction(Integer))`, `AlgebraicNumber`), not mutable global `assume(x < 0)` tables. Running a `VarDom.NEGATIVE` query in unconstrained `Expression(Complex(Integer))` tests a broader claim than `Gamma` specifies.

**Fix:** Restrict FriCAS batch queries to `VarDom.COMPLEX` (for `Expression(Complex(Integer))`) or `RealClosure(Fraction(Integer))` (for real algebraic queries), never silently dropping assumptions.

---

## 6. Template Bank Pretending to Be a Fuzzer

**What happens today:** `src/casaudit/gen_branch_cuts.py` generates ~70–130 expressions from five hand-authored parametric schemas, evaluated on a fixed deterministic list of 6–11 witnesses per variable. Half of our deepest bugs (`F16`–`F23`: `defint.lisp` branch-cut jumps, `limits.py` `set_signs`, `solveset` `_invert_real`, Venselaar's Bernoulli ODE) were found by targeted source-code reading + cross-family adversarial probing, not by `gen_branch_cuts.py`.

**Why that is horseshit:** Hand-written templates only look where the author already suspected bugs, and a 6-point witness bank misses thin error regions (e.g., $\pi < x \ln 2 < 2\pi$ in `F15`, which needed $x = 6$ while the bank stopped at $4$).

**Fix:** Replace static templates with grammar/e-graph term synthesis (`egglog` / `Hypothesis` / `proptest`) + randomized logarithmic-scale rational/Gaussian-rational witness sampling + automatic AST shrinking.

---

## 7. Only the Easy Polarity So Far (Point Counterexamples vs. Universal Certificates)

**What happens today:** Disproving a universal claim $\forall z \in D,\; f(z) = g(z)$ needs only one witness $z_0 \in \mathbb{Q}(i)$ and ball arithmetic.

**What remains completely unbuilt (`START.md` Entries 40 & 39):**
- **Certified non-integrability (Entry 40):** Formalizing differential fields, Liouville's theorem on elementary antiderivatives, and Risch / Hermite–Rothstein–Trager non-integrability witnesses in Lean 4 so a CAS can prove *"no elementary antiderivative exists"* rather than returning an uncertified noun form.
- **Effective Baker bounds (Entry 39):** Chudnovsky (`arXiv:2611.30820v1`, 2026-11-23) formalized an *ineffective* linear-forms-in-rational-logarithms measure in Lean 4; effective Baker–Wüstholz / Matveev bounds + LLL height reduction for finite Diophantine sieves remain open.
