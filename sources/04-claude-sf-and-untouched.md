# From `04-claude-sf-and-untouched`

Collected 2026-11-27. See the note in README.md on what is reliable here.

### 41. Auditing the computer algebra systems
- **Source.** mathoverflow.net/questions/11517#answer-16521 (2010-02-26): "A quite serious error in Mathematica 7 in my opinion is that it thinks √(x²) = x, not |x|". #answer-15555: "Because the most popular systems are all commercial, they tend to guard their bug database rather closely".
- **Why not then.** No oracle to test against.
- **What changed.** Mathlib is an oracle for a growing fragment, and this person has already run this play on ACL2, SBCL and CCL.
- **The crack.** Differential testing of Mathematica, Maple, Sage, FriCAS and SymPy against each other and against kernel-checked identities, with generators aimed at branch cuts, assumptions and special-function corner cases. The check: each finding is a pair of an input and a Lean proof that the output is false.
- **Opens.** A public soundness ledger for the tools every physicist trusts.

---

### 40. A complete Risch algorithm
- **Source.** mathoverflow.net/questions/374089#answer-374099 (2020-10-15): "No computer algebra system implements a complete decision process for the integration of mixed transcendental and algebraic functions." `sci.math.symbolic::c04gtn$2no$1@panorama.wcss.wroc.pl` (2004-02-08): "even today algebraic part of original Risch algorithm is way beyond capacity of our computers. Bronstein version need less resources, but still quite a lot."
- **Why not then.** Bronstein died in 2005 with the algebraic-case volume unwritten. The implementation is a career.
- **The crack.** The full decision procedure, in Lean, returning either an antiderivative with a proof or a proof that no elementary one exists. The check: the second kind of answer, which no system on earth can currently give with a certificate.
- **Opens.** Symbolic computation where "no" is a theorem; the kernel of a computer algebra system that cannot lie (see 41).

---

### 39. Baker's finite searches
- **Source.** mathoverflow.net/questions/112097#answer-112123 (2012-11-11): "Baker's work on linear forms in logarithms reduced great big families of diophantine equations to finite searches. In many cases, sharpening of Baker's results plus large amounts of cleverness have brought the computations into the feasible range, but many other cases are still infeasible."
- **Why not then.** Each equation is a paper: derive the bound, reduce it by LLL, sieve the rest.
- **The crack.** Mechanise the whole pipeline once, with the bound derivation in Lean and the reduction and sieve producing checkable certificates, and then run it across the families (Thue, Thue–Mahler, S-unit, elliptic integral points) by the thousand. The check: each solved equation is a theorem with no trusted computation outside the kernel.
- **Opens.** A database of completely solved Diophantine equations the size of the LMFDB.
