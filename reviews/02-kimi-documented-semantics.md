# Blind cross-family semantics review: F01–F23

## Scope and method

I read `FINDINGS.md`, `ORACLE.md`, `SOURCES.md`, and `lean/CasAudit/Expr.lean` in full, then read the two finding modules and `Audit.lean` to determine what is actually proved. I did not treat the claimed principal-branch oracle as proof that a CAS violated its own semantics.

I used the following primary materials:

- **SymPy 1.14.0**, tag `sympy-1.14.0` (commit `16fa855354eb7bcabd3fe10993841e03b1382692`): [`radsimp.py`](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/simplify/radsimp.py), [`powsimp.py`](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/simplify/powsimp.py), [`refine.py`](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/assumptions/refine.py), [`limits.py`](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/series/limits.py), [`expr.py`](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/core/expr.py), [`solveset.py`](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/solvers/solveset.py), [`single.py`](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/solvers/ode/single.py), and [`miscellaneous.py`](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/functions/elementary/miscellaneous.py).
- **Maxima 5.50.0**, the [official release source archive](https://sourceforge.net/projects/maxima/files/Maxima-source/5.50.0-source/maxima-5.50.0.tar.gz/download), including `doc/info/*.texi` and `src/{simp,rpart,defint,solve}.lisp` and `share/diffequations/ode2.mac`. The online [elementary-function](https://maxima.sourceforge.io/docs/manual/Elementary-Functions.html), [simplification](https://maxima.sourceforge.io/docs/manual/Simplification.html), and [integration](https://maxima.sourceforge.io/docs/manual/Integration.html) manuals were used as cross-checks, but line numbers below refer to the 5.50.0 archive itself.
- **FriCAS 1.4.0**, tag `1.4.0`: [`elemntry.spad`](https://github.com/fricas/fricas/blob/1.4.0/src/algebra/elemntry.spad), [`efstruc.spad`](https://github.com/fricas/fricas/blob/1.4.0/src/algebra/efstruc.spad), [`expr.spad`](https://github.com/fricas/fricas/blob/1.4.0/src/algebra/expr.spad), [`fspace.spad`](https://github.com/fricas/fricas/blob/1.4.0/src/algebra/fspace.spad), and [`algfunc.spad`](https://github.com/fricas/fricas/blob/1.4.0/src/algebra/algfunc.spad), plus the upstream [kernel-normalization example](https://wiki.fricas.org/ElementaryFunctionStructurePackageExample).
- **SageMath 10.10**, tag `10.10`: [`other.py`](https://github.com/sagemath/sage/blob/10.10/src/sage/functions/other.py), [`expression.pyx`](https://github.com/sagemath/sage/blob/10.10/src/sage/symbolic/expression.pyx), [`desolvers.py`](https://github.com/sagemath/sage/blob/10.10/src/sage/calculus/desolvers.py), and its [`package-version.txt`](https://github.com/sagemath/sage/blob/10.10/build/pkgs/maxima/package-version.txt), which specifies **Maxima 5.49.0**, not 5.50.0.
- **Giac 2.0.0**, the [official source archive](https://www-fourier.univ-grenoble-alpes.fr/~parisse/giac/giac-2.0.0.tar.gz), including `src/{usual,subst}.cc` and `doc/en/cascmd_en.tex`, and the online [Xcas command manual](https://www-fourier.univ-grenoble-alpes.fr/~parisse/giac/doc/en/cascmd_en/cascmd_en.html).

No CAS executable was installed on `PATH`. A direct run of the exact SymPy source also stopped at its missing external `mpmath` dependency, so I did not present that attempt as a successful reproduction. The conclusions below are independent mathematical checks against the cited manuals and source, not claims of a fresh all-system execution. I did not run the Lean build because the review was required to leave the repository untouched.

### Classification convention

Labels are assigned **per system**, not forced into one label per combined row.

- **A:** violates the command's own documented result or is inconsistent even internally.
- **B:** differs from principal-branch analysis on an open cut-free region, but is a coherent algebraic-kernel/multi-branch interpretation.
- **C:** the pointwise identity is valid off the cut and fails only on the branch cut under the stated domain. I do **not** use C merely because a bug involves a cut: F16 is wrong at every point of an open one-sided interval, and F17/F18 concern entire integrals, not just a value at a cut point.
- **D:** conforms to an explicitly documented formal, forced, or non-principal transformation. D does not assert principal-value preservation. If documentation also overclaims equivalence, that is noted separately as a documentation defect.

The main conclusions are:

- **D:** F01 (SymPy), F04 (Maxima only), F05 (Sage).
- **B:** F06, F07 (FriCAS only), F09, F10.
- **C:** F02, F04 (Sage only), F12 (both systems); Giac F07 also falls here **as actually scripted**, because its complex-variable declaration is missing.
- **A:** F03, F07 (Giac only when a complex variable is properly declared), F08, F11, F13–F23, except for the separately classified systems above.
- F08 is not rescued by FriCAS's kernel semantics: its sign is inconsistent with the `cosh` and `tanh` rules in the same source.
- Only F06, F07, and F11 have direct `CasExpr` certificates. The 23 published `fNN_*` theorems are otherwise raw Mathlib translations, and even those three findings have separate, unlinked raw-theorem and AST-theorem versions.

## Entry-by-entry review

### F01 — SymPy `radsimp`: **D**

`radsimp` defaults to `symbolic=True` ([source, lines 766–780](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/simplify/radsimp.py#L766-L780)) and passes that value as `force=symbolic` to `powdenest` ([lines 985–990](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/simplify/radsimp.py#L985-L990)). `powdenest` documents that force treats symbols not explicitly negative as positive ([lines 497–525](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/simplify/powsimp.py#L497-L525)). The `radsimp` documentation also explicitly warns that results with symbols are not valid for all substitutions ([lines 773–780 and 827–839](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/simplify/radsimp.py#L773-L839)).

Thus the negative value at `x=-2` refutes principal-value preservation, but not the documented forced denesting operation. The statement in `FINDINGS.md` that no `force=True` was used is only true at the outer call syntax: the default `radsimp` path enables force internally. `symbolic=False` disables the symbolic-denominator route.

### F02 — SymPy `refine`: **C**

`refine` says its result is valid under the supplied assumptions ([lines 11–21](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/assumptions/refine.py#L11-L21)). The nested-power rule returns `abs(base.base)**(base.exp*expr.exp)` merely when the base is real and the outer exponent is rational ([lines 143–151](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/assumptions/refine.py#L143-L151)).

For real `z>=0`, the result agrees with principal `sqrt(z^3)`. For `z<0`, `z^3` is on the negative-real square-root cut and the result is wrong (`sqrt(-1)=i`, not 1). This is therefore a cut-only counterexample, albeit a genuine violation of `refine`'s value claim on that cut, not an off-cut error.

### F03 — Sage `real_nth_root` and complex power: **A**

The function explicitly assumes a real base and positive integer root order ([`other.py`, lines 790–805](https://github.com/sagemath/sage/blob/10.10/src/sage/functions/other.py#L790-L805)). Its `_power_` hook unconditionally returns `self(base**power_param, exp)` ([lines 924–932](https://github.com/sagemath/sage/blob/10.10/src/sage/functions/other.py#L924-L932)), with no restriction to real exponents.

For real `x`, the original base `exp(x)` is positive, so complex exponentiation has the unambiguous value `exp(2*pi*i*x/3)`. Moving the complex exponent inside `real_nth_root` changes the phase selection and at `x=1` produces the real cube root of `exp(2*pi*i)=1`, namely 1, instead of `exp(2*pi*i/3)`. This fails away from any input branch cut and contradicts the function's real-base contract; it is not a valid alternate real-root interpretation.

### F04 — Sage/Pynac: **C**; Maxima: **D**

**Sage/Pynac:** the identity `sqrt(1/x)=1/sqrt(x)` holds for positive `x` and off the negative-real cut, but at negative real `x` the two sides differ by `2i`. The counterexample is cut-only. Pynac's eager `SR` path is independent of Maxima's `radexpand` setting.

**Maxima:** `radexpand` defaults to true, as does `domain:real`; `globals.lisp:1232,1248–1254`. In `simp.lisp:2362–2368`, the `(1/z)^a -> 1/z^a` rule is gated on `$radexpand` with `$domain=real` (among other alternatives), and the source itself comments that the rule is generally wrong. With `radexpand:false` and no `ratsimpexpons`, that route is disabled. The `radexpand` manual describes the option's radical-simplification role and says false inhibits it (`Simplification.texi:1521–1545`). This is D under the requested formal-expansion classification, not an off-cut principal-branch counterexample. The Sage and Maxima paths are not duplicates.

### F05 — Sage `simplify_real`: **D**, with an equivalence-wording caveat

`FINDINGS.md` identifies the wrong implementation path. `simplify_real` documents both `sqrt(x^2)->abs(x)` and contraction of logarithms ([`expression.pyx`, lines 10804–10817](https://github.com/sagemath/sage/blob/10.10/src/sage/symbolic/expression.pyx#L10804-L10817)), sets Maxima's domain to real, and calls `self.simplify_log()` ([lines 10881–10899](https://github.com/sagemath/sage/blob/10.10/src/sage/symbolic/expression.pyx#L10881-L10899)). `simplify_log` explicitly documents contraction and says it uses **Maxima `logcontract()`**, not `radcan` ([lines 11384–11430](https://github.com/sagemath/sage/blob/10.10/src/sage/symbolic/expression.pyx#L11384-L11430)); the implementation calls `.logcontract()` at line 11541. It temporarily sets `logexpand:false` during that operation ([lines 11527–11544](https://github.com/sagemath/sage/blob/10.10/src/sage/symbolic/expression.pyx#L11527-L11544)), so the default `logexpand:true` is not the cause.

The output conforms to the explicitly requested formal contraction. However, `simplify_real` also says “equivalent ... under ... real” and `simplify_log` calls itself safe whenever variables are real. Those broader claims are false for principal logarithms of negative reals. That is a documentation/specification overclaim, not a failure to perform the documented contraction. It also means the project's exclusion of direct `logcontract` does not exclude this wrapper.

### F06 — FriCAS radical normalization: **B**

`normalize` is specified in terms of minimizing algebraically independent kernels, not preserving a principal complex root ([`efstruc.spad`, lines 112–125](https://github.com/fricas/fricas/blob/1.4.0/src/algebra/efstruc.spad#L112-L125)). FriCAS represents expressions as rational functions of kernels and applies algebraic defining relations; an `nthRoot` kernel has defining polynomial `Y^n-x` ([`algfunc.spad`](https://github.com/fricas/fricas/blob/1.4.0/src/algebra/algfunc.spad)). This is formal differential-algebra behavior, not principal-function evaluation.

Selecting `sqrt((1-z)^2)=z-1` chooses one algebraic root and gives `-1`; the other gives `+1`. The result at `z=0` is incompatible with principal square root but coherent in the algebraic-kernel semantics documented by FriCAS.

### F07 — FriCAS: **B**; Giac: **C as scripted, A with a complex declaration**

**FriCAS:** `log(z^2)=2log(z)` is a formal logarithmic-kernel relation used during structure normalization. It is not a principal-complex-function identity, and the off-cut mismatch is exactly the difference between formal differential algebra and a selected analytic branch. B for FriCAS only.

**Giac:** there are two issues to separate. Mathematically, Giac's numeric logarithm uses `std::log` or `ln(abs(e))+i*arg(e)` (`usual.cc:424–438`), and `complex_mode` enables complex arithmetic; it is not a multi-branch-kernel mode. With `z` explicitly complex, the `-2+i` off-cut counterexample is an A violation, not B.

But the shipped reproducer executes only `complex_mode:=1` before F07 and delays `assume(z,complex)` until F14 (`repros/verify_findings.py:205–215`). Giac's manual says new variables are real by default and makes `complex_variables` a **separate** setting from `complex_mode` (`cascmd_en.tex:1381–1430 and 1432–1457`). Thus `-2+i` is not admissible in the actual F07 script. With the settings as written, only a negative real witness is available, making the finding C. To claim the off-cut A bug, the script must first execute `assume(z,complex)` or enable complex variables. The Lean theorem checks the latter mathematical situation, not the script's assumption context.

### F08 — FriCAS `sinh(acoth(z))`: **A**

`elemntry.spad` returns:

- `sinh(acoth(y)) = -1/sqrt(y^2-1)` (`isinh`);
- `cosh(acoth(y)) = y/sqrt(y^2-1)` (`icosh`);
- `tanh(acoth(y)) = 1/y` (`itanh`).

See the adjacent rules in [`elemntry.spad`](https://github.com/fricas/fricas/blob/1.4.0/src/algebra/elemntry.spad). The last two imply `tanh(acoth(y))*cosh(acoth(y)) = +1/sqrt(y^2-1)`, contradicting the first. Since `sinh=tanh*cosh` holds for the same argument on any single analytic or algebraic branch, this is internally inconsistent, not a permissible sheet choice. The positive real witness `z=2` is also outside the inverse-hyperbolic branch cuts. A, even without imposing principal semantics.

### F09 — FriCAS `sin(asec(z))`: **B**

The same file gives `cos(asec(y))=1/y`, `sin(asec(y))=sqrt(y^2-1)/y`, and `tan(asec(y))=sqrt(y^2-1)`. These are algebraically consistent: `sin^2+cos^2=1` and `tan=sin/cos`. For `z=-2`, principal real `asec(z)=acos(-1/2)` gives positive sine and exposes the sign mismatch, but the output is a coherent choice of the other square-root sheet. No principal-function preservation is specified by the algebraic kernel. B, not an internal contradiction like F08.

### F10 — FriCAS `sinh(acosh(z))`: **B**

`sinh(acosh(y))=sqrt(y^2-1)` satisfies `cosh(acosh(y))^2-sinh(acosh(y))^2=1`, and the source also uses the compatible derivative `D acosh(y)=1/sqrt(y^2-1)`. Principal `acosh` instead uses `sqrt(z-1)*sqrt(z+1)`, whose product is not globally identical to principal `sqrt(z^2-1)`. The output therefore chooses the other sheet on an open region but is coherent algebraically. B.

### F11 — Maxima and Sage argument expansion: **A**, one underlying code path

Maxima's manual defines `carg(z)` in `(-pi,pi]` (`MathFunctions.texi:803–809`). Its simplifier computes arguments through `absarg` (`rpart.lisp:121–141`), and additive expansion can produce a sum outside that interval. At `z=w=-2+i`, all arguments are off the cut, while `2 carg(z)` exceeds `pi`. No `m1pbranch` setting makes that a principal argument; `m1pbranch` concerns powers of literal `-1`, not `carg` additivity.

Sage's `simplify_full` calls `simplify_rectform` ([`expression.pyx`, lines 10568–10652](https://github.com/sagemath/sage/blob/10.10/src/sage/symbolic/expression.pyx#L10568-L10652)), which calls `rectform()` ([lines 10730–10797](https://github.com/sagemath/sage/blob/10.10/src/sage/symbolic/expression.pyx#L10730-L10797)). This is a Maxima delegation path, not an independent Pynac defect. The two systems count as one underlying implementation path (with Sage using its bundled Maxima version).

### F12 — Maxima and Giac reciprocal logarithm: **C**

The reciprocal identity holds off the negative-real cut. On that cut, principal arguments of `x` and `1/x` are both `pi`, so `log(1/x)+log(x)=2*pi*i`, not 0. This is C, not an off-cut A.

The Maxima option check is important. `logexpand:true` would enable the first `log(x^a)->a log(x)` branch in `simp.lisp:1202–1208`, but the immediately following branch at `simp.lisp:1209–1215` simplifies `log(z^(1/n))` for integer `n` and includes `n=-1`. It has **no `logexpand` guard**. Hence `logexpand:false` does not remove the reciprocal simplification. The manual's broad statement that false turns all such simplifications off (`MathFunctions.texi:2105–2114`) is stronger than the implementation. In any event, this is not D: the cut failure survives the option change.

Giac independently applies `ln(inv(x))=-ln(x)` at `usual.cc:472–474`, also a cut-only failure. The two implementations are not duplicates.

### F13 — Giac `trigsimplify`: **A**

`tcollect` computes `sqrt(coscoeff^2+sincoeff^2)` and an amplitude phase (`subst.cc:2961–3004`) without restricting coefficients to real values. For coefficients `2` and `i`, it obtains `sqrt(3)` and phase zero, producing `sqrt(3)*cos(x)`. At `x=0`, the input is 2, not `sqrt(3)`. This is a direct algebraic error with no branch-cut or multi-branch defense.

### F14 — Giac complex half-angle square root: **A**

`usual.cc:1367–1375` rewrites `sqrt(a+b*cos(z))` with `abs(cos(z/2))` when `a=b`, without checking that `z` is real. Absolute value is real, whereas `1+cos(1+i)` is non-real off the square-root cut. Squaring both sides immediately exposes the inconsistency. `complex_mode` and the explicit complex variable declaration do not select a real-modulus semantics, so A.

### F15 — Giac logarithm of a positive-base imaginary power: **A**

`usual.cc:485–490` applies `ln(a^b)=b ln(a)` whenever the base is positive. Positivity alone does not ensure that the imaginary part of `b ln(a)` lies in the principal range. At real `x=6`, the proposed imaginary part `6 log(2)>pi`, while principal logarithm has imaginary part in `(-pi,pi]`. The true value differs by `2*pi*i`. This fails on an open interval of real `x`, not just at a cut.

### F16 — SymPy one-sided limit: **A**

For every real `x>0`, `-1-i*x` lies in the open lower half-plane and `arg(-1-i*x)=-pi+atan(x)`, so the expression is identically `-pi`. The right limit is therefore `-pi`, not `+pi`.

`set_signs` uses only the sign of the limiting argument and replaces a negative-limit `arg` with `S.Pi` ([`limits.py`, lines 268–292](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/series/limits.py#L268-L292)), discarding the side from which the cut is approached. This is not C: every point in the open approach interval is off the cut and already has the wrong proposed limit.

### F17 — Maxima `defint` across a logarithm cut: **A**

`defint` is documented as computing a definite integral (`Integration.texi:278–289`), and `intanalysis` defaults to true for locating poles (`Integration.texi:389–395`). The discontinuity walker checks `log` only for a zero argument (`defint.lisp:983–1007`), not for passage through the negative-real cut. Endpoint substitution then uses one unsplit antiderivative (`defint.lisp:960–981`).

For `a=1`, the integrand has nonnegative real part throughout the path because `|-1+i*x|>=1`, but the returned real part is negative. This is an incorrect definite integral for every positive parameter in the stated family, not a pointwise C issue and not a formal expansion option.

### F18 — SymPy `integrate` across a square-root cut: **A**

`Expr._eval_interval` computes endpoint differences and adjusts for denominator and logarithm singularities ([`expr.py`, lines 991–1017](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/core/expr.py#L991-L1017)). It has no corresponding check for the discontinuity of a fractional power on its cut. At `a=1`, principal square root has nonnegative real part, so the integral's real part cannot be negative, yet the returned formula is negative. This is a definite-integration defect, not merely disagreement at the cut point.

### F19 — SymPy and Maxima logarithmic equation: **A**

Principal `log` has imaginary part in `(-pi,pi]`, so `log(z)=2*pi*i` has no solution. Returning `z=1` fails each system's own ground evaluation.

SymPy `_invert_complex` applies a generic inverse at [`solveset.py`, lines 550–557](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/solvers/solveset.py#L550-L557), while `solveset` claims completeness ([lines 2337–2359](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/solvers/solveset.py#L2337-L2359)). Maxima has a separate `%log` case that simply exponentiates (`solve.lisp:857–859`) and lacks the range check applied in its generic inverse path. These are independent defects, not a shared code path and not alternate logarithm branches.

### F20 — SymPy real-domain cube-root equation: **A**

SymPy explicitly documents that ordinary `root`/fractional power chooses the principal complex root for negative inputs, while `real_root` is the operation that returns the real root ([`miscellaneous.py`, lines 263–280 and 312–348](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/functions/elementary/miscellaneous.py#L263-L348)). `_invert_real` nevertheless uses `real_root` for odd denominators ([`solveset.py`, lines 284–291](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/solvers/solveset.py#L284-L291)).

The returned `-8` would be valid only if the input had been `real_root(x,3)`. It is not a solution of the actual expression, whose own value at `-8` is `3+i*sqrt(3)`. B is therefore inapplicable to SymPy's documented input semantics.

### F21 — SymPy missing real solution: **A**

At real `x=1`, `sqrt(3+4i)=2+i` on the principal branch and strictly off its cut, so the true solution set includes both 1 and 2. The even-root inversion intersects the target with `[0,infinity)` ([`solveset.py`, lines 266–281](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/solvers/solveset.py#L266-L281)), inappropriate for a complex-valued square-root target. Dropping 1 contradicts `solveset`'s completeness claim and is not a multi-branch interpretation.

### F22 — Venselaar IVP: **A**; Maxima/Sage share one path, SymPy is separate

For `y'=2y(x sqrt(y)-1), y(0)=1`, real positive square root is fixed continuously near the initial point. The candidate `(x+1-2e^x)^(-2)` satisfies the initial value but has nonzero residual for every `x!=0` in its domain, while `(1+x)^(-2)` is the local solution. Selecting the other square-root branch does not make the candidate valid, because `sqrt(y(0))=+1` and continuity rule it out near zero.

Maxima's Bernoulli formula is in `ode2.mac:140–150`, and `ic1` substitutes the solved constant without checking the radical branch (`ode2.mac:336–339`). Sage `desolve` directly constructs Maxima `ode2` and `ic1` calls ([`desolvers.py`, lines 570–613](https://github.com/sagemath/sage/blob/10.10/src/sage/calculus/desolvers.py#L570-L613)); this is the same path, not another independent solver. Sage 10.10's package metadata pins Maxima **5.49.0**, so it should not be described as exercising Maxima 5.50.0 itself.

SymPy's Bernoulli implementation is separate ([`single.py`, lines 732–836](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/solvers/ode/single.py#L732-L836)). Thus F22 contains two independent implementations, not three.

### F23 — SymPy parametric interior pole: **A**

At `a=1`, `1/(x-a)^2` has a second-order pole inside `[0,2]`; the improper integral diverges to `+infinity` (and has no finite Cauchy principal value). The generic antiderivative-difference formula evaluates to `-2`. Returning it without excluding `a in (0,2)` or returning conditions is incompatible with the meaning of a definite integral. The symbolic parameter does not make the invalid specialization sound.

## Duplicate and independent paths

- **F11:** Sage delegates through rectangular-form simplification to Maxima. Count one Maxima-family path, not independent Pynac and Maxima discoveries.
- **F22:** Sage `desolve` directly calls Maxima `ode2`/`ic1`; SymPy has its own Bernoulli solver. Count two independent paths.
- **F04:** Pynac's eager simplification and Maxima's `radexpand` path are distinct.
- **F05:** Sage does call Maxima `logcontract`, but no separate F05 Maxima entry duplicates it. F12 is a different reciprocal-power rule, not the same `logcontract` path.
- **F07, F12, F19:** the paired systems have independent implementations. The shared Lean theorem for two systems proves only their common mathematical mismatch; it does not establish a shared root cause.
- Sage's Pynac-based F03 and F04 behavior must not be conflated with its Maxima-backed F05, F11, and F22 behavior.

Consequently, “23 findings” is not “23 independent upstream bugs,” and one shared Lean theorem per row is not evidence about the number of faulty code paths.

## What `CasExpr` and the Lean audit actually verify

`Expr.lean` defines a principal-complex `CasExpr.eval`, variable domains, `DefinedAt`, `OffBranchCut`, and the two refutation predicates (`lean/CasAudit/Expr.lean:42–76,98–192`). The grammar contains no integral, limit, derivative, equation solver, ODE, `asec`, or `acoth` node. It therefore cannot directly represent most of F16–F23 and cannot represent F08/F09 in their published form.

`Audit.lean` contains exactly three AST certificates:

1. `ast_f06_refutes_offcut` (`lean/CasAudit/Audit.lean:20–38`);
2. `ast_f07_refutes_offcut` (`:40–77`);
3. `ast_f11_refutes_offcut` (`:79–111`).

The published 23 theorems in `Findings/BranchCuts.lean` and `Findings/CalculusAndSolvers.lean` are otherwise separately hand-written raw Mathlib statements. For example, F01 uses `Real.rpow`, F03 directly writes complex powers, F08/F09 use real hyperbolic/trigonometric functions, F16 uses `Filter.Tendsto`, F17/F18 use interval integrals, and F22 defines `venselaarTrue` and `venselaarCas` directly. These are not generated from, or proved equivalent to, `CasExpr.eval`.

Even for F06, F07, and F11, the named `f06_*`, `f07_*`, and `f11_*` theorems in `Findings/BranchCuts.lean` are raw restatements parallel to the AST certificates; the AST theorems are not used to prove the named findings. There is no theorem establishing that the raw translations and AST meanings coincide.

The final `run_cmd` check (`lean/CasAudit/Audit.lean:113–137`) does something narrower than the documentation implies:

- it scans only the two `CasAudit.Findings` modules for declarations whose names start with `f`;
- it requires exactly 23 theorems;
- it checks their axiom dependencies against `propext`, `Classical.choice`, and `Quot.sound`.

That is a useful kernel-trust check for the 23 hand-authored mathematical statements. It does **not** verify that all 23 use `CasExpr`, that their translations faithfully capture the CAS commands or active options, that the claimed upstream source lines produced the outputs, or that the AST certificates and named findings are linked. The three AST certificates themselves are not counted by that 23-theorem scan.

The defensible summary is therefore: **23 raw Mathlib refutation statements with an axiom audit, plus three direct `CasExpr` off-cut certificates—not 23 end-to-end `CasExpr` verifications.** This distinction is especially important for the D/B classifications above and for the Giac F07 assumption mismatch: a true principal-branch refutation alone cannot establish a violation of a target system's documented command semantics.
