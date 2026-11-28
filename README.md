# casaudit

Wrong answers from computer algebra systems, each with a machine-checked Lean 4 proof that it is wrong.

The [`compiler-audit`](https://github.com/emberian/common-lisp-compiler-audit) method pointed at **SymPy**, **SageMath**, **FriCAS**, **Maxima**, **Giac**, and (with licences) **Mathematica** and **Maple**. Every finding pairs a reproducible CAS input/output transcript with a certified 256-bit complex ball enclosure (`FLINT`/`Arb`) and a kernel-checked Lean 4.35.0 + Mathlib + [`LeanCert`](https://github.com/leanprover-community/LeanCert) proof (`propext`, `Classical.choice`, `Quot.sound` only) that the output is false.

---

## Where things are

- **[`FINDINGS.md`](FINDINGS.md)**: **23 confirmed wrong answers (`F01`–`F23`)** across SymPy 1.14.0, SageMath 10.10, FriCAS 1.4.0, Maxima 5.50.0, and Giac 2.0.0 — spanning branch-cut simplifications, inverse-hyperbolic/trig sheet flips, one-sided limits at cuts, parametric definite integrals across branch cuts and interior poles, missing/parasitic roots in `solveset`/`solve`, and parasitic Bernoulli solutions in `ode2`/`desolve`/`dsolve`.
- **[`ORACLE.md`](ORACLE.md)**: Two-stage semantic refuter architecture (`Arb` complex ball filter + Mathlib/`LeanCert` kernel verifier), concrete data structures, measured costs, principal-branch alignment, and the seven oracle failure modes.
- **[`SOURCES.md`](SOURCES.md)**: Primary-source audit of every quoted post and outside claim in `sources/` (including what was read in full, Venselaar's retraction of the first sentence of MathOverflow `#16521` alongside confirmation of its `DSolve` IVP bug, and the exact mechanization frontier for Liouville/Risch and effective Baker bounds).
- **[`HORSESHIT.md`](HORSESHIT.md)**: Unsparing self-audit of what still relies on manual glue or heuristics in our own pipeline (hand-transcribed theorem statements, CAS-side decimal tolerances in `runners.py`, cut-closure traps, static generator schemas, and missing positive certificates) and what replaces each one.
- **[`lean/`](lean/)**: Lean 4.35.0 + Mathlib `v4.35.0` + `LeanCert` package:
  - [`lean/CasAudit/Expr.lean`](lean/CasAudit/Expr.lean) — domain-guarded `CasExpr` AST, `DefinedAt`, `OffBranchCut`, and `RefutesRewriteOffCut`.
  - [`lean/CasAudit/Findings/BranchCuts.lean`](lean/CasAudit/Findings/BranchCuts.lean) — kernel-checked refutations `F01`–`F15`.
  - [`lean/CasAudit/Findings/CalculusAndSolvers.lean`](lean/CasAudit/Findings/CalculusAndSolvers.lean) — kernel-checked refutations `F16`–`F23` (limits, Bochner interval integrals, solution sets, Venselaar's IVP).
  - [`lean/CasAudit/Audit.lean`](lean/CasAudit/Audit.lean) — AST-level `RefutesRewriteOffCut` certificates and compile-time `Lean.collectAxioms` gate enforcing foundational axioms only.
- **[`src/casaudit/`](src/casaudit/)**: Shared Python IR (`ir.py`), `flint.acb` ball evaluator (`oracle.py`), batched 5-CAS runners (`runners.py`), and branch-cut generator (`gen_branch_cuts.py`).
- **[`repros/verify_findings.py`](repros/verify_findings.py)**: Standalone reproducer executing `F01`–`F23` against live CAS binaries and 256-bit `Arb` enclosures.
- **[`START.md`](START.md)**, **[`TERMINAL.md`](TERMINAL.md)**, and **[`sources/`](sources/)**: Founding problem statement and raw research notes from [nextember](https://github.com/emberian/nextember).

---

## Directions from here

1. **Zero-hand-translation Stage-2 emission (`srepr` / S-expr → `CasExpr` → `cas_refute`):** Parse machine AST dumps from SymPy, Maxima, FriCAS, Giac, and Sage back into `CasExpr`, enclose *both* input and output in FLINT 3 (`acb_t` + exact algebraic/transcendental `qqbar_t` / Calcium `ca_t`), shrink witnesses automatically, and discharge `RefutesRewriteOffCut` via a typed `Qq` tactic in Lean—paired with planted true-identity tests so cut-closure or junk-value bugs in our own decoder are impossible.
2. **Soundness-guarded e-graph & grammar fuzzing:** Replace static expression schemas with `egglog` equality-saturation rule exploration and grammar-based mutation across parametric definite integrals, Laurent/Puiseux limits at cuts, and radical/transcendental equation solvers.
3. **Constructive verification of positive CAS outputs (antiderivatives & ODE flowpipes):** Check indefinite integrals by symbolic differentiation on open `OffBranchCut` components plus explicit jump accounting across branch cuts, and pair `dsolve`/`ode2` candidates against certified Picard–Lindelöf Taylor-model flowpipes.
4. **Certified non-integrability (`START.md` Entry 40):** Formalize differential fields, Liouville's structure theorem for elementary extensions, and Risch / Hermite–Rothstein–Trager obstruction certificates in Lean 4 + Mathlib so a system can prove *"no elementary antiderivative exists"* with a kernel-checkable witness.
5. **Effective Baker bounds & certified Diophantine sieves (`START.md` Entry 39):** Push beyond qualitative Gelfond–Schneider (`arXiv:2603.24823`) and ineffective rational-log measures (`arXiv:2611.30820`) to effective linear forms in logarithms + LLL bound reduction in Lean 4 for certified Thue and Mordell solvers.

---

## Sister repositories

`casaudit` sits alongside several sibling formal-assurance and capability-runtime projects (mapped across **[`whatember`](https://github.com/emberian/whatember)**):

- **[`common-lisp-compiler-audit`](https://github.com/emberian/common-lisp-compiler-audit)** (`compiler-audit`): The direct methodological ancestor—adversarial fuzzing and SMT IR equivalence across ACL2, SBCL, and Clozure CL (126 standalone bug classes, including 72 soundness/wrong-code bugs).
- **[`spice-smt-bench`](https://github.com/emberian/spice-smt-bench)**: Zero-dependency Rust (`spice2smt`) + Lean 4.35 (`Mathlib` + `LeanCert`) compiler verifying multi-PDK semiconductor SPICE/TCAD models via rational interval paving certificates.
- **[`obend`](https://github.com/emberian/obend)** & **[`obebuilder`](https://github.com/emberian/obebuilder)**: *Objective Bend*'s Lean 4.35 verification spine—including `Obend.Judge.registry` (total certificate decoders with planted bad-certificate `#upt_tooth` gates), certified `BuchbergerCompletion`, `SosLyapunov`, and `TaylorModel` Picard–Lindelöf ODE enclosures that turn external CASes into untrusted hint generators checked by a Lean kernel judge.
- **[`minidregg`](https://github.com/emberian/minidregg)** & **[`veri7vn`](https://github.com/emberian/veri7vn)**: Capability-admitted multi-agent world runtime and its specialist Oracle appliance (`oracle-host`), where unverified symbolic math backends require domain guards and constructive counterexample refusals before resident agents rely on their outputs.
- **[`dregg`](https://github.com/emberian/dregg)** (*breadstuffs*): Distributed object-capability operating system (`dregg-oracle` proves cryptographic *provenance* of external responses via MPC-TLS + CFG/DFA certificates; `casaudit` addresses the orthogonal axis of *mathematical truth* of symbolic responses).
