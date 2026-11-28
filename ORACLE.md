# Which semantics does a CAS result preserve?

Carette observed that a CAS manipulates expression forms, while an analyst usually asks whether two functions agree. For example, a root of the polynomial W² − (1−z)² can be z−1. At z=0 that choice gives −1, although the principal square root of (1−z)² is +1. Both observations are correct. A counterexample to a CAS command needs the command, its options and assumptions, the observed output, and a mathematical interpretation justified for that command. [Carette’s discussion](https://mathoverflow.net/a/15555) · [Command contracts F01–F23](reviews/01-documented-semantics-and-framing.md)

## 1. Mathematical objects and executable checks

| Interpretation or query | What the implementation checks |
|---|---|
| Principal elementary expressions | Lean’s `CasExpr.evalWith .principal` evaluates scalar syntax in ℂ. `DefinedAtWith` guards against poles and undefined operations. `OffBranchCutWith` also restricts relevant arguments to the open cut complement. `RefutesRewriteOffCut` quantifies a single admissible environment and checks both trees there. The Python evaluator uses principal Arb functions. |
| Real odd roots | `SemProfile.realOddRoot` changes rational powers on real bases with odd denominator, recursively through the tree. An explicit `realNthRoot` has its own positive-degree, reality and parity conditions. These Lean operations distinguish two statements that print almost identically. The Python discovery oracle evaluates the principal fragment. |
| FriCAS algebraic kernels | In each inverse-function column, all six entries must share one root and satisfy the conic, quotient, reciprocal and inverse identities wherever the denominators are nonzero. In the `acoth` column the printed cosh/sinh ratio is −z and the direct coth entry is z. In characteristic zero at regular nonzero z, neither sign of the shared radical can fix that contradiction. |
| Calculus and solvers | `RightLimitRefutation` binds the approaching variable and specifies its filter. `ParamDefIntRefutation` separates the bound variable from the parameter and tests integrability and value. The real and complex `SolveSet…Refutation` structures compare the defined zero set with the proposed set. `FirstOrderRealIvpSpec.Solves` asks for the initial value and derivative equation throughout a specified set. These are Lean problem specifications. The branch-cut generator emits scalar expressions. |

The Python IR uses named variables and the Lean IR uses indices. A decoded tree can be rendered as Lean syntax. The separate conjecture emitter can produce a proposition, while an accepted mathematical proof still needs a proof term and a justified translation of the query. The handwritten certificates in `Audit.lean` include three concrete off-cut AST refutations, F06, F07 and F11. [Expression and problem definitions](lean/CasAudit/Expr.lean) · [CAS decoder](src/casaudit/parser.py) · [Conjecture emitter](src/casaudit/certify.py) · [Audit](lean/CasAudit/Audit.lean)

### 1.1 How a discovery row is admitted

1. The runner renders the original input under the case’s declarations and computes its defined, finite Arb value at candidate rational or Gaussian-rational points. In the same native session it evaluates the input **with concrete arguments from the start** and separately evaluates the symbolic operation’s output at the point. Substituting into an already simplified input would erase precisely the eager-constructor bugs this comparison can detect.
2. For recognized output syntax, `parse_elementary` and `sympy_to_ir` decode the printed expression. `eval_disjoint_acb` evaluates both trees from the exact coordinates at 128, 256 and 512 bits as needed. It accepts finite, defined, disjoint enclosures. An overlap or unresolved guard produces no such witness. A native decimal cannot override agreement of the decoded trees. JSON records `comparison="parsed-arb"` and the precision of separation.
3. If **both trees** are off their cuts, separation supplies a principal-interior candidate. Otherwise the runner also requires the native input and post-rewrite numeric outputs to disagree beyond a noise allowance. An unsupported output head gets `comparison="native-decimal"` only if its numeric value separates from the input Arb ball **and** from the same-session direct input. Its output cut status is unknown and its precision field is null. These decimal comparisons are heuristic. Each native complex value is padded in each component by 10⁻¹⁰ times the larger of 1 and its magnitude. Small discrepancies can be lost.
4. Each system returns the first accepted witness per case and operation. The output is a *candidate*. The gate authenticates neither a printer’s complete semantics nor a claim of value preservation under the command’s contract. FriCAS formal normalization and Maxima radical expansion are important examples. [Batch runners](src/casaudit/runners.py) · [Ball evaluator](src/casaudit/oracle.py) · [Archive and repaired-run counts](TRIAGE.md)

SymPy and Sage construct direct ground inputs in the worker namespace. Maxima and Giac receive expressions specialized before native parsing. Giac returns tagged result vectors on stdout. FriCAS accepts only complex-variable cases supported by its emitter. A typed ground function operates on `Complex(Float)` arguments. The symbolic route substitutes exact points in `Expression(Complex(Integer))` and uses `complexNumeric`. A row-printing function requires both numeric arguments to evaluate in the current call. A failed conversion cannot reuse another point’s value.

### 1.2 From witnesses to theorems

A separated ball can settle an elementary inequality under the decoded interpretation. Limits need a filter argument, definite integrals need domain and convergence arguments, and a missing solver root needs set reasoning. The published reproducer uses parsed elementary inequalities where applicable, together with problem-specific checks such as direct substitution and an IVP residual. The Lean proofs are separate artifacts. LeanCert’s kernel trust setting governs `interval_decide`. The audit allows only `propext`, `Classical.choice` and `Quot.sound` in its enumerated modules and named AST certificates. The FriCAS and Liouville modules have their own named trust assertions. [Live reproducer](repros/verify_findings.py) · [Findings proofs](lean/CasAudit/Findings/CalculusAndSolvers.lean) · [Trust checks](lean/CasAudit/Audit.lean)

Some answers are exact validity regions. For nonzero z, log(z²)=2 log(z) exactly when −π/2 < arg(z) ≤ π/2. For nonzero z,w, the unwrapped sum gives arg(zw) exactly when −π < arg(z)+arg(w) ≤ π. The asymmetric endpoints matter. The FriCAS principal-function modules similarly give corrected coordinates and, for all 24 conditional rows (`28` under DLMF `acot`), iff criteria for the source formula alongside unconditional proofs for the remaining 48 rows. For example, the acosh product √(z+1)√(z−1) agrees with √(z²−1) exactly when the product is on the principal square-root side, while the four conditional `asech` rows hold on every nonreal input and fail solely on the real ray y < −1. Principal row proofs across all 72 rules and algebraic checks of all twelve columns answer complementary semantic questions. [Exact loci](lean/CasAudit/Loci.lean) · [Trig](lean/CasAudit/FriCAS/ElemntryTrig.lean) · [Hyperbolic](lean/CasAudit/FriCAS/ElemntryHyp.lean) · [Column identities](lean/CasAudit/FriCAS/ElemntryKernel.lean) · [72-rule audit](docs/FRICAS-ELEMNTRY-AUDIT.md)

## 2. Measured wall-clock costs

The following Pass-1 measurements used CPython 3.12.16, python-flint 0.9.0 with FLINT 3.6.0, and Lean 4.35.0 with pinned warm dependencies on a shared AMD Ryzen AI 9 HX PRO 370, under a 12 GiB memory limit. Each median and nearest-rank p95 uses 20 timed samples after one warmup. Throughput divides total operations by total elapsed time. The historical discovery-run timings in the review predate the runner repairs. [Benchmark and reproduction options](repros/measure_costs.py) · [Original measurement record](reviews/01-documented-semantics-and-framing.md#wall-clock-costs)

| Arb evaluation at z = −2+i | Median ms | p95 ms | Operations/s |
|---|---:|---:|---:|
| 128-bit point | 0.037074 | 0.068477 | 27714.586356 |
| 128-bit pair | 0.117687 | 0.654058 | 4523.812304 |
| 256-bit point | 0.157869 | 0.468258 | 5406.958742 |
| 256-bit pair | 0.340595 | 0.523973 | 2901.097229 |
| 512-bit point | 0.190539 | 0.539808 | 4754.053093 |
| 512-bit pair | 0.175304 | 0.690909 | 3810.690958 |

Each sample averages 128 evaluations at z=−2+i. A point evaluates log(z²) with its guards. A pair also evaluates 2 log(z) and tests disjointness. Shared-machine scheduling varied across blocks.

| Warm batch of 16 exact simplifications, with substitution and checked replies | Median ms/expression | p95 ms/expression | Expressions/s |
|---|---:|---:|---:|
| SymPy | 4.978751 | 11.249949 | 164.191379 |
| SageMath | 1.002070 | 3.430315 | 687.057602 |
| Maxima | 0.374003 | 0.769788 | 1960.201682 |
| Giac | 2.890303 | 4.506733 | 351.168639 |
| FriCAS | 1.121297 | 2.716093 | 737.613483 |

Each worker stays alive. For 16 different positive integers k per batch, it simplifies (x²−k²)/(x−k), substitutes x=0 and must return k for every reply. Times include transport and parsing. Discovery uses a different workload.

| Warm Lean check | Median ms | p95 ms | Checks/s |
|---|---:|---:|---:|
| Whole `lake env lean` process, one file with three declarations | 19940.834668 | 44777.922053 | 0.040577 |
| Real polynomial identity, `ring` | 201.964289 | 1111.542937 | 3.197633 |
| 0 < sin(1), `interval_decide` | 735.865640 | 3035.656531 | 0.854891 |
| 693/1000 < log(2), `interval_decide` | 1820.417682 | 3592.437344 | 0.485533 |

The file uses sequential elaboration, kernel trust and a trust assertion per declaration. The internal timestamps include elaboration, tactic execution and checking. The external timer also includes Lake, startup and imports. The median for 693/1000 < log(2) was 1,820 ms and its p95 was 3,592 ms. These runs do not establish an import-only latency, RAM bound or scaling law.

## 3. Boundary conventions and scope

- **Power convention.** At −8, ordinary rational exponentiation in Sage SR and Giac (both complex modes tested) gives 1+i√3 for the cube root. Sage’s `real_nth_root`, Giac’s `surd`, and Maxima’s real-domain odd-root convention select −2. Maxima’s `domain`, `radexpand` and `m1pbranch` govern specific simplifications. They are insufficient as a universal semantic profile for the whole system.
- **Cut closure.** At 2, both `sympy.asin(2).evalf()` and `flint.acb(2).asin()` give π/2 − i log(2+√3). At −2i the real part of Mathlib’s arctangent is +π/2 while Arb and SymPy give −π/2. Lean proves that its arctangent oddness sum is π at this cut point and zero throughout the guarded interior. The native input/output gate prevents agreement inside a target from being reported as an on-cut rewrite discrepancy. [Mutation controls](lean/CasAudit/Teeth.lean) · [Ground evaluations](reviews/01-documented-semantics-and-framing.md)
- **Sampling.** The fixed witness bank can miss a small open set or an exceptional parameter. Density of the rationals makes a mathematical existence statement and gives no completeness guarantee for six probes. A candidate can also reflect a documented kernel choice away from every cut. Establishing the command’s contract and a consistent interpretation remains part of triage. [Generator](src/casaudit/gen_branch_cuts.py) · [Remaining limitations](HORSESHIT.md)
