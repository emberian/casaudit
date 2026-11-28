# Primary-Source Audit of `sources/04-claude-sf-and-untouched.md`

Checked on 2026-11-27 per `README.md` ("Every outside fact in `sources/` is unchecked until a file here says who checked it and against what") and `TERMINAL.md` ("Say what you checked and what you could not").

## Primary texts read in full

1. **MathOverflow Question 11517** (*Computer algebra errors*, Kevin O'Bryant, 2010-01-12), **Answer 15555** (Jacques Carette, 2010-02-17), **Answer 16521** (Jan Jitse Venselaar, 2010-02-26), and all comments on Q11517, A15555, and A16521 through 2023-10-31 (retrieved via Stack Exchange API `2.3`, `site=mathoverflow`).
2. **MathOverflow Question 374089** (*Does there exist a complete implementation of the Risch algorithm?*, Timothy Chow, 2020-10-15), **Answer 374099** (Sam Blake, 2020-10-15), and all comments on Q374089 and A374099 (retrieved via Stack Exchange API `2.3`, `site=mathoverflow`).
3. **MathOverflow Question 112097** (*Important open problems that have already been reduced to a finite but infeasible amount of computation*, David Feldman, 2012-11-11), **Answer 112123** (Gerry Myerson, 2012-11-11), and comments (retrieved via Stack Exchange API `2.3`, `site=mathoverflow`).
4. **FriCAS `RischImplementationStatus` documentation** (`https://wiki.fricas.org/RischImplementationStatus`, revision of 2022-06-28, read in full).
5. **S. A. Abramov**, *In Memory of Manuel Bronstein*, *Programming and Computer Software* 32(1):56–58, 2006, DOI `10.1134/S0361768806010063` (received 2005-09-09; full 3-page PDF/text read in full).
6. **Anne Baanen, Alex J. Best, Nirvana Coppola, and Sander R. Dahmen**, *Formalized Class Group Computations and Integral Points on Mordell Elliptic Curves*, CPP 2023, DOI `10.1145/3573105.3575682`, `arXiv:2209.15492v2` (2022-12-23; full 16-page PDF/text read in full).
7. **Michail Karatarakis and Freek Wiedijk**, *A formalization of the Gelfond-Schneider theorem*, `arXiv:2603.24823v1` (2026-03-25; full 16-page PDF/text read in full).
8. **Gregory V. Chudnovsky**, *Linear forms in logarithms of rational numbers: an ineffective measure with the best possible exponent*, `arXiv:2611.30820v1` (2026-11-23; full 28-page PDF/text read in full).

---

## Claim-by-claim findings

### Entry 41 — Auditing the computer algebra systems

- **Quote `mathoverflow.net/questions/11517#answer-16521` (2010-02-26):**
  - *Status:* **Quote verified verbatim** (original markup: `A quite serious error in Mathematica 7  in my opinion is that it thinks $ \sqrt{x^2} =x$, not $|x|$`), **but the mathematical and software claim inside that first sentence is doubly inaccurate**, whereas the underlying `DSolve` example in the rest of A16521 is a genuine wrong-solution bug.
  - *Details from the full post and comments:*
    1. Over $\mathbb{C}$ (Mathematica's default domain for unconstrained symbols), $\sqrt{x^2} = |x|$ is **false**: at $x = i$, principal $\sqrt{i^2} = \sqrt{-1} = i \neq 1 = |i|$ (pointed out by Gerald Edgar, 2022-11-05; Venselaar replied on 2022-11-06: *"I agree (I probably shouldn't have phrased the first line the way I did)"*).
    2. Top-level Mathematica 7 does **not** simplify `Sqrt[z^2]` to `z`: `Simplify[Sqrt[z^2]]` remains `Sqrt[z^2]` and `Simplify[Sqrt[z^2], Element[z, Reals]]` returns `Abs[z]` (Julián Aguirre, 2010-02-27).
    3. Venselaar's actual reproducer in A16521 is
       `FullSimplify[DSolve[{y'[x] == 2 y[x] (x Sqrt[y[x]] - 1), y[0] == 1}, y[x], x]]`,
       for which Mathematica 7 (and Mathematica 12, per Max Horn 2020-03-21) returns two functions:
       $$y_1(x) = \frac{1}{(1 - 2e^x + x)^2}, \qquad y_2(x) = \frac{1}{(1 + x)^2}.$$
       For $x$ near $0$, $u(x) = 1 - 2e^x + x$ satisfies $u(0) = -1 < 0$, so principal $\sqrt{y_1(x)} = 1/|u(x)| = -1/u(x)$. Substituting into the ODE gives
       $$y_1'(x) - 2 y_1(x)\bigl(x\sqrt{y_1(x)} - 1\bigr) = \frac{4x}{(1 - 2e^x + x)^3} \neq 0 \quad (x \neq 0 \text{ near } 0),$$
       whereas $y_2(x) = (1+x)^{-2}$ is the unique local solution on $(-1, \infty)$ by Picard–Lindelöf. Thus $y_1$ is a parasitic branch introduced by unguarded radical inversion inside `DSolve`.
  - *What could not be checked directly (and open-reimplementation checks run on 2026-11-28):* Proprietary Mathematica 7 / 12+ / 14 itself was not executed here: while Wolfram Engine offers a free non-production developer distribution, `wolframscript -activate` requires interactive personal Wolfram ID credentials that cannot be completed headlessly without an account login. In a clean Python 3.12 environment with **Mathics3 10.0.1** and **SymEngine 0.15.0** ([`reviews/01-documented-semantics-and-framing.md`](reviews/01-documented-semantics-and-framing.md)), Mathics3 left both `Sqrt[z^2]` and `Simplify[Sqrt[z^2], Element[z, Reals]]` unevaluated, rejected the list-form IVP `DSolve[{y'[x] == ..., y[0] == 1}, y[x], x]` with `DSolve::symsys`, and without the IC returned SymPy's squared one-constant family; SymEngine kept `sqrt(x**2)` symbolic (`2` at `x = -2`) and exposes no `dsolve`. Neither open engine identifies current proprietary Wolfram Engine behavior. The differential equation failure of $y_1$, the uniqueness of $y_2(x) = (1+x)^{-2}$ on $(-1, \infty)$, and the identity showing $y_1$ solves the sign-flipped conjugate ODE $y' = 2y(-x\sqrt{y} - 1)$ are proved in [`lean/CasAudit/Findings/CalculusAndSolvers.lean`](lean/CasAudit/Findings/CalculusAndSolvers.lean) and [`lean/CasAudit/VenselaarUniqueness.lean`](lean/CasAudit/VenselaarUniqueness.lean).

- **Quote `mathoverflow.net/questions/11517#answer-15555` (2010-02-17, Jacques Carette):**
  - *Status:* **Verified verbatim.** Carette also diagnoses the root semantic issue in the same post: *"CASes work more or less in an intensional logic, while most of analysis is stated in a purely extensional fashion. There is no well-defined 'denotational semantics' for expressions-as-functions, which strongly contributes to the deeper bugs in CASes."*

---

### Entry 40 — A complete Risch algorithm

- **Quote `mathoverflow.net/questions/374089#answer-374099` (2020-10-15, Sam Blake):**
  - *Status:* **Verified verbatim.** Blake exhibits explicit mixed algebraic-transcendental integrands on which FriCAS raises `integrate: implementation incomplete (has polynomial part)` and AXIOM raises `integrate: implementation incomplete (constant residues)`, and purely algebraic integrands where AXIOM/FriCAS raise `integrate: implementation incomplete (residue poly has multiple non-linear factors)`.

- **Quote `sci.math.symbolic::c04gtn$2no$1@panorama.wcss.wroc.pl` (2004-02-08):**
  - *Status:* **Could not independently re-fetch raw NNTP article; domain and technical content corroborated.** Public Usenet Message-ID lookup (`howardknight.net` is defunct; Google Groups disabled legacy Usenet retrieval) and indexed web archives did not return the raw 2004 NNTP body. The Message-ID host `panorama.wcss.wroc.pl` belongs to the Wrocław Centre for Networking and Supercomputing (WCSS), matching FriCAS maintainer Waldek Hebisch's affiliation, and the FriCAS `RischImplementationStatus` page documents the exact algebraic-case limitations in detail.

- **Outside fact: *"Bronstein died in 2005 with the algebraic-case volume unwritten."***
  - *Status:* **Confirmed** against Abramov (2006, pp. 56, 58) and Springer metadata (`10.1007/b138171`). Manuel Bronstein (born 1963-08-28) died of a heart attack on **2005-06-06** in Montpellier at age 41. *Symbolic Integration I: Transcendental Functions* appeared in two editions (1997; 2nd ed. published 2004-09-30, © 2005); the planned second volume on algebraic functions remained unfinished.

- **Outside fact (`START.md` & Entry 40): *"no system can say 'no elementary antiderivative' with a certificate" / "the second kind of answer, which no system on earth can currently give with a certificate".***
  - *Status:* **No formal certificate system found in dated searches (as of 2026-11-27); important distinction against uncertified CAS claims and verified definite integration.**
    1. **Classical decision procedure vs. uncertified CAS claims:** Robert H. Risch (*The Problem of Integration in Finite Terms*, *Trans. Amer. Math. Soc.* 139:167–189, 1969, DOI `10.1090/S0002-9947-1969-0237477-8`) gave the decision procedure for purely transcendental elementary functions. As Manuel Bronstein noted on `sci.math.symbolic` (2003-09-05, quoted in Q374089) and as FriCAS's `RischImplementationStatus` documents, Axiom and FriCAS distinguish unimplemented branches (signaling an error) from claimed non-elementarity (returning the integral unevaluated), modulo Schanuel's conjecture for constant bases; SymPy 1.14's `sympy.integrals.risch.risch_integrate` similarly returns `NonElementaryIntegral` on the purely transcendental fragment. However, neither emits an independently checkable proof object — and in the comments on A374099 (2020-10-16), Sam Blake and Martin Rubey documented an algebraic integral that Maple and Axiom integrated in elementary terms while FriCAS 1.3.6 returned unevaluated (falsely claiming non-elementarity prior to a subsequent fix).
    2. **Exact Mathlib4 (`v4.35.0`) and proof-assistant frontier:** Mathlib `v4.35.0` **already formalizes the algebraic-extension half of differential-algebra Liouville's theorem** in `Mathlib/FieldTheory/Differential/Basic.lean` and `Mathlib/FieldTheory/Differential/Liouville.lean` (Daniel Weber, 2024, following Maxwell Rosenlicht, *Integration in finite terms*, *Amer. Math. Monthly* 79(9):963–972, 1972): it defines `Differential.logDeriv`, `Differential.ContainConstants`, the `IsLiouville F K` typeclass, transitivity `IsLiouville.trans`, and `isLiouville_of_finiteDimensional` (every finite-dimensional characteristic-zero differential extension is Liouville). What remained unformalized in Mathlib `v4.35.0` — and was also not found in dated searches of the Isabelle Archive of Formal Proofs, Rocq/Coq libraries, HOL Light, ACL2, or Mizar as of 2026-11-27 — were **Rosenlicht's transcendental logarithmic and exponential adjunction steps** (`t' = b'/b` and `t'/t = a'`), the resulting `IsLiouville` theorem for full elementary towers, and concrete Risch differential-equation impossibility certificates. Building directly on `Mathlib.FieldTheory.Differential.Liouville`, this repository now formalizes those transcendental steps, constant-preserving elementary differential towers, local-ring pole reduction, and kernel-checked non-elementarity certificates for $\int e^{x^2}\,dx$ and $\int \frac{e^x}{x}\,dx$ over every characteristic-zero constant field ([`lean/CasAudit/Liouville/Certificates.lean`](lean/CasAudit/Liouville/Certificates.lean), [`docs/LIOUVILLE-CERTIFICATES.md`](docs/LIOUVILLE-CERTIFICATES.md)). (Nearby work such as R. Xu, L. Li, and B. Zhan, *Verified Interactive Computation of Definite Integrals*, CADE-28, 2021, verifies *positive* integration steps in HolPy rather than non-integrability certificates.) Because search indexes and private repositories are incomplete, absence outside Mathlib records the dated corpus checked rather than a universal nonexistence proof, and automated synthesis of arbitrary elementary-tower obstructions remains open.

---

### Entry 39 — Baker's finite searches

- **Quote `mathoverflow.net/questions/112097#answer-112123` (2012-11-11, Gerry Myerson):**
  - *Status:* **Verified verbatim** (comprising the entirety of Myerson's two-sentence answer).

- **Outside fact: Mechanization status of Baker's linear forms in logarithms and Baker–LLL–sieve Diophantine pipelines.**
  - *Status:* **Confirmed unbuilt for effective Baker bounds as of 2026-11-27, with three nearby formalizations delineating the exact frontier:**
    1. **Baanen, Best, Coppola, and Dahmen (CPP 2023, `arXiv:2209.15492v2`):** Formalized integer points on Mordell curves $y^2 = x^3 + d$ for $d \in \{-1, -2, -5, -6, -13\}$ in Lean 3 using quadratic class-group descent ($3 \nmid h(\mathbb{Q}(\sqrt{d}))$), explicitly noting (Section 5, p. 9) that formalizing Baker's or Stark's effective height bounds required substantial unformalized prerequisites.
    2. **Karatarakis and Wiedijk (`arXiv:2603.24823v1`, 2026-03-25):** Formalized the qualitative Gelfond–Schneider theorem in Lean 4, noting (Section 5, p. 14) that Baker's theorem on linear forms in logarithms remains the unformalized generalization.
    3. **Chudnovsky (`arXiv:2611.30820v1`, 2026-11-23):** Formalized in Lean 4.34.1 + Mathlib the optimal-exponent measure $|h_0 + h_1 \log a_1 + \dots + h_n \log a_n| \ge C H^{-n-\varepsilon}$ for positive rationals $a_i$ without power relations, but the constant $C > 0$ is **explicitly ineffective** (Section 1.1 & Section 9.3) and therefore does not yield finite search bounds for Diophantine equations.
