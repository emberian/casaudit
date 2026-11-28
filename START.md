# Start

## The first hard problem

The oracle. For compilers it was a second implementation; here it is Mathlib plus certified real arithmetic (LeanCert, Arb). Write the first generator for one family (simplification under branch cuts) and get the first ten confirmed wrong answers from the free systems.

## Starting notes

The `compiler-audit` method pointed at Mathematica, Maple, Sage, FriCAS and SymPy: every finding is an input
and a proof that the output is false.

**From the catalogues:** `crawl/04` finds 41 (the audit), 40 (a complete Risch algorithm), and 39 (Baker's finite searches).
Entry 40 now has a [certified decision procedure for one class of integrands](docs/RISCH-EXP.md) (sums of rational multiples of `exp(j·g(x))`); the rest of Risch's algorithm is [open](OPEN.md).

**On this machine:** `~/dev/compiler-audit` (method, `STRATEGY.md`, `LEDGER.md`, 119 reproducer directories,
`drive-fuzz.sh`, `audit_patterns.py`); `~/dev/spice-smt-bench` (Mathlib plus LeanCert for certified real
inequalities).

**First hard problem:** the oracle. For compilers it was a second implementation and a reference semantics.
Here it is a kernel-checked identity, so the generators have to aim where Mathlib can decide: branch cuts,
assumptions on symbols, simplification of radicals and logs, special-function identities at boundaries,
definite integrals with parameters.

**Access:** SymPy, Sage and FriCAS are free; Mathematica and Maple need licences.
