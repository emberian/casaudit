# casaudit

Auditing computer algebra systems against kernel-checked Lean 4 statements: **SymPy 1.14.0**, **SageMath 10.10**, **FriCAS 1.4.0**, **Maxima 5.50.0** and **Giac 2.0.0**.

Three kinds of result, each with a proof the Lean kernel checks (Lean 4.35.0, Mathlib v4.35.0, [`LeanCert`](https://github.com/alerad/leancert) in kernel-trust mode; axioms limited to `propext`, `Classical.choice`, `Quot.sound` by a build-time gate):

1. **Wrong answers, sorted by whose contract they break.** 28 findings, each with a live reproduction, a classification by the system's own documentation, and where proved the exact region on which the system's rewrite is right.
2. **Whole rule tables.** Every inverse-composition rule in FriCAS's `elemntry.spad` (72) and 85 rows from three regions of Maxima's simplifier, each rule proved sound or given its exact validity condition and a counterexample.
3. **Certified integration verdicts.** A procedure that decides, for integrands `∑ⱼ aⱼ(x)·exp(j·g(x))`, whether an elementary antiderivative exists, and emits a Lean certificate either way; run on 120 integrands against four systems.

What these statements do not establish is in [`HORSESHIT.md`](HORSESHIT.md); what is still open is in [`OPEN.md`](OPEN.md).

---

## Where things are

- **[`FINDINGS.md`](FINDINGS.md)**: the ledger `F01`–`F28`. Four classes: I, the system contradicts its own documentation or its own ground evaluation; II, a wrapper's docstring promises more than the routine it calls; III, FriCAS picks a consistent non-principal root of an algebraic kernel; IV, a documented Maxima default (`radexpand:true`). Sage findings that are Maxima's code path are marked as such. Two further Maxima rules from the rule table are listed unnumbered.
- **[`docs/FRICAS-ELEMNTRY-AUDIT.md`](docs/FRICAS-ELEMNTRY-AUDIT.md)**, [`lean/CasAudit/FriCAS/`](lean/CasAudit/FriCAS/): all 72 rules `outer(inverse(y)) → rhs`. Under principal branches 48 hold everywhere and 24 hold exactly on a stated half-plane condition, with the corrected right side proved. Read algebraically with one shared square root, eleven of the twelve columns are consistent and the `acoth` column is not: `cosh/sinh` gives `−y` where the `coth` entry is `y`, for either choice of the root (`acoth_kernel_false`; live: `cosh(acoth(z))/sinh(acoth(z))` returns `-z`). An independent numerical evaluation of all 72 rules fails on the same 24 lines ([`repros/check_fricas_72.py`](repros/check_fricas_72.py)).
- **[`docs/MAXIMA-RULE-AUDIT.md`](docs/MAXIMA-RULE-AUDIT.md)**, [`lean/CasAudit/Maxima/`](lean/CasAudit/Maxima/): the log simplifier (17 of 17 clauses), four blocks of the power simplifier, and `carg`/`cabs`/`absarg` (32 of 32), each rule judged under principal-branch, documented and real-variable readings. The table states which clauses it omits.
- **[`docs/RISCH-EXP.md`](docs/RISCH-EXP.md)**, [`lean/CasAudit/Liouville/`](lean/CasAudit/Liouville/): Liouville's theorem for towers of logarithms, exponentials and algebraic steps with no new constants, built on Mathlib's algebraic step; the criterion for Laurent polynomials in an exponential (`no_elementary_of_laurent_sum`, `laurent_sum_antiderivative`); three checkable certificates for the Risch equation `y′ + S y = A/D` over `k(x)`; the decision procedure [`src/casaudit/risch_exp.py`](src/casaudit/risch_exp.py); 120 generated theorems in [`Generated/`](lean/CasAudit/Liouville/Generated/); the residue condition at a simple pole and `x/(exp x − 1)` ([`Residue.lean`](lean/CasAudit/Liouville/Residue.lean)). Earlier single certificates for `exp(x²)` and `exp(x)/x` are in [`docs/LIOUVILLE-CERTIFICATES.md`](docs/LIOUVILLE-CERTIFICATES.md).
- **[`ORACLE.md`](ORACLE.md)**, **[`TRIAGE.md`](TRIAGE.md)**: the expression semantics (principal, real odd root, algebraic kernel), candidate admission, and the accounting of generator candidates. The files behind the counts are in [`repros/output/`](repros/output/): 284 wave-one candidates, the 601-row repaired sweep, and the timing files.
- **[`reviews/`](reviews/)**: Cross-family semantic and mathematical reviews — [`01-documented-semantics-and-framing.md`](reviews/01-documented-semantics-and-framing.md) (GPT-6.2 Astra), [`02-kimi-documented-semantics.md`](reviews/02-kimi-documented-semantics.md) (Kimi 2.5, blind manual/contract audit), and [`03-kimi-fricas-and-liouville-review.md`](reviews/03-kimi-fricas-and-liouville-review.md) (Kimi 2.5, independent audit of the 72 FriCAS rules and Liouville certificates). Wave-one model reports, each with a disposition table checked against the repository: [`04-astra-source-hunt.md`](reviews/04-astra-source-hunt.md) (GPT-6.2 Astra, source-reading hunt across all five systems), [`05-devin-findings.md`](reviews/05-devin-findings.md) (Devin, SageMath and SymPy wrong answers), [`06-grok-source-hits.md`](reviews/06-grok-source-hits.md) (Grok, FriCAS, Maxima and Giac hits), and [`07-kimi-wave-one-review.md`](reviews/07-kimi-wave-one-review.md) (Kimi 2.5, adversarial review of sources, oracle semantics and false-positive risks).
- **[`lean/CasAudit/`](lean/CasAudit/)**: [`Expr.lean`](lean/CasAudit/Expr.lean) (expression and binder semantics), [`Findings/`](lean/CasAudit/Findings/), [`Loci.lean`](lean/CasAudit/Loci.lean) and [`Teeth.lean`](lean/CasAudit/Teeth.lean) (exact validity regions and mutation controls), [`VenselaarUniqueness.lean`](lean/CasAudit/VenselaarUniqueness.lean), [`Audit.lean`](lean/CasAudit/Audit.lean) (the axiom gate: every theorem in every module above, a theorem for each of `F01`–`F28`, exactly 120 generated certificates).
- **[`repros/`](repros/)**: [`verify_findings.py`](repros/verify_findings.py) (live systems plus Arb enclosures), [`risch_family.py`](repros/risch_family.py) (the integration family and the four-system comparison), [`test_risch_exp.py`](repros/test_risch_exp.py) and [`test_runner_evidence.py`](repros/test_runner_evidence.py) (controls), [`transcripts/`](repros/transcripts/), [`output/`](repros/output/) (saved runs).

---

## What has been run (2026-11-28)

- `lake build` of the default target, which imports every module under `lean/CasAudit/`: 3826 jobs, no warnings. Log: [`repros/output/lake-build-umbrella.txt`](repros/output/lake-build-umbrella.txt). Lean 4.35.0; not yet moved to 4.36.
- `repros/verify_findings.py --require-all` on the five systems: 36 of 36 checks pass. Output: [`repros/output/verify_findings.txt`](repros/output/verify_findings.txt).
- `repros/risch_family.py`: 120 integrands, 50 certified elementary and 70 certified not; the four-system comparison is [`repros/output/risch_family.json`](repros/output/risch_family.json), summarised in [`docs/RISCH-EXP.md`](docs/RISCH-EXP.md). No system gave an elementary form for a certified non-elementary integrand; Maxima left an integral on three that have an elementary primitive.
- The Maxima extractor's 145 live replays and the FriCAS extractor's 144 were run by the sessions that wrote them; the FriCAS one was rerun here.

Not run here: `repros/test_runner_evidence.py` and `repros/measure_costs.py` since the second wave.

---

## Credits

Lean developments, rule extraction, runners and source audits by **GPT-6.2 Astra** (via Codex) and **Gemini 4 Carbon (High)** in the first two waves; blind reviews by **Kimi 2.5** ([`reviews/02`](reviews/02-kimi-documented-semantics.md), [`03`](reviews/03-kimi-fricas-and-liouville-review.md), [`07`](reviews/07-kimi-wave-one-review.md)); source leads by **Grok** and **Devin** ([`reviews/05`](reviews/05-devin-findings.md), [`06`](reviews/06-grok-source-hits.md)). Third wave (umbrella build, the integration procedure and its Lean theory, the Maxima table, `F26`–`F28`) by **Claude Fable 5.2**.

---

## Sister repositories

`casaudit` sits alongside several sibling formal-assurance and capability-runtime projects (mapped across **[`whatember`](https://github.com/emberian/whatember)**):

- **[`common-lisp-compiler-audit`](https://github.com/emberian/common-lisp-compiler-audit)** (`compiler-audit`): Direct methodological ancestor — adversarial fuzzing and SMT IR equivalence across ACL2, SBCL, and Clozure CL (126 standalone bug classes, including 72 soundness/wrong-code bugs).
- **[`spice-smt-bench`](https://github.com/emberian/spice-smt-bench)**: Zero-dependency Rust (`spice2smt`) + Lean 4.35 (`Mathlib` + `LeanCert`) compiler verifying multi-PDK semiconductor SPICE/TCAD models via rational interval paving certificates.
- **[`obend`](https://github.com/emberian/obend)** & **[`obebuilder`](https://github.com/emberian/obebuilder)**: *Objective Bend*'s Lean 4.35 verification spine — including `Obend.Judge.registry` (total certificate decoders with planted bad-certificate `#upt_tooth` gates), certified `BuchbergerCompletion`, `SosLyapunov`, and `TaylorModel` Picard–Lindelöf ODE enclosures that turn external CASes into untrusted hint generators checked by a Lean kernel judge.
- **[`minidregg`](https://github.com/emberian/minidregg)** & **[`veri7vn`](https://github.com/emberian/veri7vn)**: Capability-admitted multi-agent world runtime and its specialist Oracle appliance (`oracle-host`), where unverified symbolic math backends require domain guards and constructive counterexample refusals before resident agents rely on their outputs.
- **[`dregg`](https://github.com/emberian/dregg)** (*breadstuffs*): Distributed object-capability operating system (`dregg-oracle` proves cryptographic *provenance* of external responses via MPC-TLS + CFG/DFA certificates; `casaudit` addresses the orthogonal axis of *mathematical truth* of symbolic responses).
