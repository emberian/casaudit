# casaudit

Auditing computer algebra systems against kernel-checked Lean 4 specifications — separating **contract and branch-independent failures** from **algebraic-kernel sheet choices**, **real-odd-root modes**, and **principal-branch boundary conventions**.

The [`compiler-audit`](https://github.com/emberian/common-lisp-compiler-audit) method pointed at **SymPy 1.14.0**, **SageMath 10.10**, **FriCAS 1.4.0**, **Maxima 5.50.0**, and **Giac 2.0.0**. Rather than imposing one undocumented branch convention on five different symbolic architectures, `casaudit` parameterizes expression and binder semantics, pairs counterexamples with **exact bidirectional (`↔`) validity guards**, audits **complete upstream rule tables**, and proves **differential-algebra non-elementarity certificates** inside the Lean 4.35.0 kernel (`Mathlib v4.35.0` + [`LeanCert`](https://github.com/leanprover-community/LeanCert) with `leancert.trust = "kernel"`, gated on `[propext, Classical.choice, Quot.sound]` by `Lean.collectAxioms`).

---

## Where things are

- **[`FINDINGS.md`](FINDINGS.md)**: **25 kernel-checked CAS findings (`F01`–`F25`)**, classified across four semantic regimes (Class I contract / branch-independent failures, Class II wrapper docstring overclaims, Class III FriCAS algebraic-kernel sheet choices, and Class IV Maxima `radexpand: true` defaults), with shared Sage→Maxima vs. independent Pynac/Sage codepath attribution, provenance, and exact `↔` soundness loci.
- **[`docs/FRICAS-ELEMNTRY-AUDIT.md`](docs/FRICAS-ELEMNTRY-AUDIT.md)** & **[`lean/CasAudit/FriCAS/`](lean/CasAudit/FriCAS/)**: **Complete 72-rule audit of FriCAS 1.4.0 `elemntry.spad`** — mechanical rule extractor + live interpreter replay ([`src/casaudit/extract_fricas_elemntry.py`](src/casaudit/extract_fricas_elemntry.py)), 12-column algebraic-kernel proofs isolating a branch-independent sign contradiction in `acoth` (`elemntry.spad:516,571`, `acoth_kernel_false`), and all **72 principal-branch theorems** (48 unconditionally sound, 24 with exact `RootSide` `↔` guards, oriented radical patches, and concrete witnesses, including proof that the four conditional `asech` rules fail solely on the real ray $x < -1$).
- **[`docs/LIOUVILLE-CERTIFICATES.md`](docs/LIOUVILLE-CERTIFICATES.md)** & **[`lean/CasAudit/Liouville/`](lean/CasAudit/Liouville/)**: **Transcendental Liouville descent & non-elementary integration certificates (`START.md` Entry 40)** — extends Daniel Weber's `Mathlib.FieldTheory.Differential.Liouville` (`isLiouville_of_finiteDimensional`) with Rosenlicht's logarithmic and exponential adjunctions (`isLiouville_log`, `isLiouville_exp`), constant-preserving elementary differential towers (`IsElementaryExtension.isLiouville`), finite pole reduction (`PoleReduction.lean`), and kernel-checked non-elementarity certificates for $\int e^{x^2}\,dx$ (`exp_x_sq_no_elementary_antiderivative`) and $\int \frac{e^x}{x}\,dx$ (`exp_x_div_x_no_elementary_antiderivative`).
- **[`ORACLE.md`](ORACLE.md)**: Multi-semantics specification (`SemProfile.principal`, `SemProfile.realOddRoot`, algebraic kernels, and binder specs), two-tier candidate admission (`OffBranchCut` or same-session ground/symbolic disagreement), and measured wall-clock latencies (`Arb` 128/256/512-bit enclosures, warm persistent CAS workers, and `LeanCert` `interval_decide`).
- **[`TRIAGE.md`](TRIAGE.md)** & **[`src/casaudit/triage_hits.py`](src/casaudit/triage_hits.py)**: Complete accounting of all 284 Wave-1 generator candidates (uncovering a FriCAS stale-point runner bug, Giac `stderr` loss, and two new Class I bugs `F24` and `F25`) alongside the repaired 601-row five-system sweep (96.8% separated directly via decoded `Arb` trees).
- **[`reviews/`](reviews/)**: Cross-family semantic and mathematical reviews — [`01-documented-semantics-and-framing.md`](reviews/01-documented-semantics-and-framing.md) (GPT-6.2 Astra), [`02-kimi-documented-semantics.md`](reviews/02-kimi-documented-semantics.md) (Kimi 2.5, blind manual/contract audit), and [`03-kimi-fricas-and-liouville-review.md`](reviews/03-kimi-fricas-and-liouville-review.md) (Kimi 2.5, independent audit of the 72 FriCAS rules and Liouville certificates). Wave-one model reports, each with a disposition table checked against the repository: [`04-astra-source-hunt.md`](reviews/04-astra-source-hunt.md) (GPT-6.2 Astra, source-reading hunt across all five systems), [`05-devin-findings.md`](reviews/05-devin-findings.md) (Devin, SageMath and SymPy wrong answers), [`06-grok-source-hits.md`](reviews/06-grok-source-hits.md) (Grok, FriCAS, Maxima and Giac hits), and [`07-kimi-wave-one-review.md`](reviews/07-kimi-wave-one-review.md) (Kimi 2.5, adversarial review of sources, oracle semantics and false-positive risks).
- **[`SOURCES.md`](SOURCES.md)** & **[`HORSESHIT.md`](HORSESHIT.md)**: Primary-source verification of `sources/` (including Venselaar's MO `#16521` retraction/IVP bug, Mathics3/SymEngine checks, and the exact Mathlib Liouville & Baker frontiers) and an unsparing account of where evidence stops today.
- **[`lean/CasAudit/`](lean/CasAudit/)**:
  - [`Expr.lean`](lean/CasAudit/Expr.lean) — parameterized `CasExpr` evaluator (`SemProfile`), `DefinedAtWith`, `OffBranchCutWith`, and binder problem specs (`RightLimitRefutation`, `ParamDefIntRefutation`, `SolveSetRealRefutation`, `SolveSetComplexRefutation`, `FirstOrderRealIvpSpec`).
  - [`Loci.lean`](lean/CasAudit/Loci.lean) & [`Teeth.lean`](lean/CasAudit/Teeth.lean) — exact `↔` validity loci (`F04`, `F07`, `F11`, `F12`, `F15`) and mutation controls (`atan(z)+atan(-z)` interior identity vs. `-2i` cut trap; `.realOddRoot` vs. `.principal` cube roots).
  - [`VenselaarUniqueness.lean`](lean/CasAudit/VenselaarUniqueness.lean) — positive-solution uniqueness of $(1+x)^{-2}$ on $(-1,\infty)$ and proof that Maxima/Sage's emitted function solves the sign-flipped conjugate ODE $y' = 2y(-x\sqrt{y} - 1)$.
  - [`Findings/`](lean/CasAudit/Findings/) & [`Audit.lean`](lean/CasAudit/Audit.lean) — `BranchCuts.lean`, `CalculusAndSolvers.lean`, `SpecBridge.lean` (end-to-end `CasExpr` and binder-spec instantiations), and compile-time `Lean.collectAxioms` enforcement.
- **[`repros/`](repros/)**: Standalone live CAS + adaptive `Arb` verifier ([`verify_findings.py`](repros/verify_findings.py)), runner protocol regression tests ([`test_runner_evidence.py`](repros/test_runner_evidence.py)), and cost benchmark ([`measure_costs.py`](repros/measure_costs.py)).

---

## Build status after the second wave (2026-11-28)

What was checked and what is only reported by the session that did the work:

- **Umbrella target** (`lean/CasAudit.lean`: `Expr`, `Findings/BranchCuts` with `F24`/`F25`, `Findings/CalculusAndSolvers`, `Findings/SpecBridge`, `Loci`, `Teeth`, `VenselaarUniqueness`, `Audit`): a full `lake build` of this module set completed (3790 jobs) on the build box at 06:10, in the worker tree that produced `SpecBridge.lean`. The build log exists; the tree on `dev` differs from that worker tree only in the FriCAS and Liouville modules, which the umbrella does not import.
- **[`lean/CasAudit/FriCAS/`](lean/CasAudit/FriCAS/)** and **[`lean/CasAudit/Liouville/`](lean/CasAudit/Liouville/)**: not imported by `lean/CasAudit.lean`, so `lake build` does not compile them. They were built module by module, with `#assert_trust kernel` and no warnings, according to the session's report. Wiring them into the umbrella and `Audit.lean` was the session's next step when its quota ran out.
- **Live CAS reproducer** ([`repros/verify_findings.py`](repros/verify_findings.py)) and the generator triage counts in [`TRIAGE.md`](TRIAGE.md): reported by the session. No rerun has been done since the merges.

Written by GPT-6.2 Astra (FriCAS table, Liouville, loci, semantics and triage worktrees), Gemini 4 Carbon (High) (supervision, `SpecBridge.lean`, `F24`/`F25`, ledger), and Kimi 2.5 (reviews `02` and `03`).

---

## Directions from here

1. **Mechanical rule-table extraction beyond FriCAS `elemntry.spad`:** Apply the exhaustive `(source rule, guard, Lean iff/patch theorem)` method of [`docs/FRICAS-ELEMNTRY-AUDIT.md`](docs/FRICAS-ELEMNTRY-AUDIT.md) to Maxima (`simp.lisp`, `rpart.lisp`), SymPy (`refine.py`, `solveset.py`), and Giac (`usual.cc`, `subst.cc`).
2. **End-to-end machine AST proof synthesis (`srepr` / Lisp S-expr / `InputForm` → `CasExpr` → Lean proof term):** Extend [`src/casaudit/parser.py`](src/casaudit/parser.py) and [`src/casaudit/certify.py`](src/casaudit/certify.py) from decoded `Arb` separation and goal emission to native machine-tree decoders and automated Lean tactic synthesis, eliminating hand-written proof scripts.
3. **Grammar / e-graph synthesis over binder queries:** Move beyond static expression templates ([`src/casaudit/gen_branch_cuts.py`](src/casaudit/gen_branch_cuts.py)) to `egglog` / grammar-guided generation over parametric definite integrals, one-sided limits at cuts, radical `solveset` queries, and nonlinear ODEs.
4. **General Risch tower synthesis & algebraic non-elementarity (`START.md` Entry 40):** Extend [`lean/CasAudit/Liouville/`](lean/CasAudit/Liouville/) from explicit transcendental exponential towers (`exp(x^2)`, `exp(x)/x`) to automated differential-tower construction, constant-field verification, and algebraic Risch / Hermite–Rothstein–Trager residue obstructions.
5. **Effective Baker bounds & certified Diophantine sieves (`START.md` Entry 39):** Push beyond qualitative Gelfond–Schneider (`arXiv:2603.24823`) and ineffective rational-log measures (`arXiv:2611.30820`) to effective linear forms in logarithms + verified LLL bound reduction in Lean 4 for certified Thue and Mordell solvers.

---

## Credits

Built across model families: Lean proof developments, rule-table extraction, runner repairs, and primary-source/manual audits by **GPT-6.2 Astra** (via Codex) and **Gemini 4 Carbon (High)**; independent blind contract and mathematical reviews by **Kimi 2.5** ([`reviews/02`](reviews/02-kimi-documented-semantics.md), [`reviews/03`](reviews/03-kimi-fricas-and-liouville-review.md)); early CAS source-bug leads by **Grok** and **Devin**; critical architectural review steer by **Claude**.

---

## Sister repositories

`casaudit` sits alongside several sibling formal-assurance and capability-runtime projects (mapped across **[`whatember`](https://github.com/emberian/whatember)**):

- **[`common-lisp-compiler-audit`](https://github.com/emberian/common-lisp-compiler-audit)** (`compiler-audit`): Direct methodological ancestor — adversarial fuzzing and SMT IR equivalence across ACL2, SBCL, and Clozure CL (126 standalone bug classes, including 72 soundness/wrong-code bugs).
- **[`spice-smt-bench`](https://github.com/emberian/spice-smt-bench)**: Zero-dependency Rust (`spice2smt`) + Lean 4.35 (`Mathlib` + `LeanCert`) compiler verifying multi-PDK semiconductor SPICE/TCAD models via rational interval paving certificates.
- **[`obend`](https://github.com/emberian/obend)** & **[`obebuilder`](https://github.com/emberian/obebuilder)**: *Objective Bend*'s Lean 4.35 verification spine — including `Obend.Judge.registry` (total certificate decoders with planted bad-certificate `#upt_tooth` gates), certified `BuchbergerCompletion`, `SosLyapunov`, and `TaylorModel` Picard–Lindelöf ODE enclosures that turn external CASes into untrusted hint generators checked by a Lean kernel judge.
- **[`minidregg`](https://github.com/emberian/minidregg)** & **[`veri7vn`](https://github.com/emberian/veri7vn)**: Capability-admitted multi-agent world runtime and its specialist Oracle appliance (`oracle-host`), where unverified symbolic math backends require domain guards and constructive counterexample refusals before resident agents rely on their outputs.
- **[`dregg`](https://github.com/emberian/dregg)** (*breadstuffs*): Distributed object-capability operating system (`dregg-oracle` proves cryptographic *provenance* of external responses via MPC-TLS + CFG/DFA certificates; `casaudit` addresses the orthogonal axis of *mathematical truth* of symbolic responses).
