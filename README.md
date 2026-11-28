# casaudit

Wrong answers from computer algebra systems, each with a machine-checked proof that it is wrong.

The compiler-audit method pointed at SymPy, Sage, FriCAS, Maxima, and (with licences) Mathematica and Maple. A finding is an input, the system's output, and a Lean proof that the output is false. Aim where a kernel can decide: branch cuts, assumptions on symbols, radicals and logarithms, special functions at boundaries, improper and parametric integrals.

## Where things are

- `START.md`: the first hard problem and what to read first.
- `sources/`: the finds this came from, as collected on 2026-11-27 in [nextember](https://github.com/emberian/nextember). Quoted posts are primary; the commentary around them is not.
- `TERMINAL.md`: how to start a working session here.

Nothing here has been built yet. Every outside fact in `sources/` is unchecked until a file here says who checked it and against what.
