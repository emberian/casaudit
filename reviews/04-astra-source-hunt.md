# CAS soundness findings on the build box

> **Author:** GPT-6.2 Astra. **Date:** 2026-11-27/28, wave one.
>
> **Asked:** to read the installed source of SymPy 1.14.0, SageMath 10.10, Maxima 5.50.0, FriCAS 1.4.0 and Giac 2.0.0 and find 15 or more distinct root-cause wrong answers, without documented branch-ignoring commands (SymPy `force=True`, Maxima `radcan`, Sage `canonicalize_radical`/`simplify_radical`, Giac `powexpand`), first in simplification and eager evaluation under branch cuts and assumptions, then in definite integrals, one-sided limits and `solve`/`dsolve` (including Venselaar's IVP). Each finding was to carry a standalone reproducer with stdout, a rational or Gaussian-rational witness, a 256-bit `flint.acb` enclosure, the offending source line, and a proposed Lean 4 statement.
>
> The text below is the model's report, edited only to replace machine-local paths and private host and account names. A disposition table, checked against the repository on 2026-11-28, is appended at the end.

The audit found **19 distinct source defects** across SymPy, SageMath, Maxima, FriCAS and Giac. There are 21 numbered records. Records 5 and 6 demonstrate the two formal contractions explicitly described by the Maxima manual and are additional principal-value discrepancies. Sage's use of Maxima for the ODE contributes one shared defect. Related triggers and the five-system IVP comparison appear under their primary finding or in the appendix.

| Area | Records |
|---|---|
| Eager evaluation, refinement and simplification | 1–4, 11–14, 17–19, 21 |
| Definite integrals with a positive parameter and an interior cut crossing | 9, 10 |
| One-sided limit | 8 |
| Parasitic ODE solution, parasitic algebraic roots and a missing real root | 7, 15, 16, 20 |
| Documented formal contractions | 5, 6 |

The source roots used below are relative to the audit root on the build box. SymPy paths begin at `cas-env/lib/python3.12/site-packages/sympy`, Maxima paths at `cas-env/share/maxima/5.50.0`, FriCAS paths at `cas-env/lib/fricas/target/x86_64-conda-linux-gnu/src/algebra`, and Sage paths at `sage-env/lib/python3.12/site-packages/sage`. The Giac source is the source archive from the installed `giac-2.0.0.19-h7a0fafa_2` conda recipe, SHA-256 `edfb8a57cc4d943c8df616b5f8d34752314f8443f4359ded8704572f591c0391`. Its paths are relative to the extracted `giac-2.0.0` directory.

For reproduction, run the shell blocks from `astra_scratch` with `../cas-env/bin` first on PATH, inside the requested 12 GB swarm-build scope. Each CAS block is a standalone session. Some commands filter REPL prompts or Lisp loader chatter. The displayed stdout is for the complete command including its filter. The generic comparison labels below refer to the two sides of an ODE or algebraic equation for a claimed solution, and to a finite-set statistic for record 20. Each independent Python ball calculation uses python-flint 0.9.0 at 256 bits. Display rounds the enclosures outwards. The Lean propositions are proposed statements. Lean 4.35.0 with the warm Mathlib v4.35.0 tree on the build box elaborated all 24 proposed propositions. They are statements awaiting proofs. Use this prelude for the snippets.

```lean
import Mathlib
open Complex
open scoped Interval
noncomputable def csqrt (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ)
```
All angles are in radians.


## 1. SymPy 1.14.0 · `refine` removes the phase of a negative odd power

At the real rational witness `z = -1`, the radicand is on the negative axis. SymPy evaluates the input there exactly as `I`. In `assumptions/refine.py`, `refine_Pow`, lines 143 and 149–151, knowing the inner power to be real suffices to return `abs(inner.base)**(inner.exp*outer.exp)`. A real inner power may be negative.

```sh
python3 - <<'PY'
from sympy import *
z = Symbol('z')
e = sqrt(z**3)
f = refine(e,Q.real(z))
print(f, e.subs(z,-1), f.subs(z,-1))
PY
```

Exact stdout

```text
Abs(z)**(3/2) I 1
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
z = acb(-1)
a, b = (z**3).sqrt(), acb(abs(z))**(acb(3)/2)
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
1.00000000000000000j
1.00000000000000000
```

Suggested Lean proposition

```lean
csqrt ((-1 : ℂ)^3) ≠ (1 : ℂ)
```

### An interior witness for the same rule

At the Gaussian-rational point `z = i`, the stated assumption `Q.positive(z**I)` holds exactly because `i^i = exp(-π/2)`. Both principal powers are evaluated off their cuts. The original magnitude is `exp(-π/4)` and the refinement returns 1.

```sh
python3 - <<'PY'
from sympy import *
z = Symbol('z')
e = sqrt(z**I)
f = refine(e,Q.positive(z**I))
print(f, e.subs(z,I).evalf(15), f.subs(z,I))
PY
```

```text
Abs(z)**(I/2) 0.455938127765996 1
```

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
z, i = acb(0,1), acb(0,1)
p = z**i
assert p.real > 0 and p.imag == 0
a, b = p.sqrt(), acb(abs(z))**(i/2)
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[0.455938127765996237 +/- 2.35e-19]
1.00000000000000000
```

Suggested Lean proposition

```lean
csqrt (I ^ I) ≠ (1 : ℂ)
```

## 2. FriCAS 1.4.0 · the arcsecant composition loses the sign in `sin(asec(z))`

Witness `z = -2` lies inside the real domain of arcsecant. Its cosine argument is −1/2. `elemntry.spad`, `isin`, line 347, returns `sqrt(z^2-1)/z`. Extracting `z` from the denominator under the square root needs its absolute value on this real domain.

```sh
fricas -nosman 2>/dev/null <<'FR' | sed -nE 's/^ +\([0-9]+\)  (.*)/\1/p'
e:=sin(asec(z));
sin(asec(-2.0))
numeric eval(e,z=-2)
)quit
FR
```

Exact stdout

```text
0.8660254037_8443864676
- 0.8660254037_8443864676
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
z = acb(-2)
a, b = (1/z).acos().sin(), (z*z-1).sqrt()/z
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[0.866025403784438647 +/- 2.37e-19]
[-0.866025403784438647 +/- 2.37e-19]
```

Suggested Lean proposition

```lean
Real.sin (Real.arccos (1 / (-2 : ℝ))) ≠ Real.sqrt ((-2 : ℝ)^2 - 1) / (-2)
```

## 3. FriCAS 1.4.0 · `sinh(acoth(z))` has a spurious minus on the positive real component

At `z = 2`, every radical and logarithm involved has a positive real argument. In `elemntry.spad`, `isinh`, line 516, an explicit unary minus precedes `inv sqrt(y^2-1)`. Even on the positive component the rule reverses the sign.

```sh
fricas -nosman 2>/dev/null <<'FR' | sed -nE 's/^ +\([0-9]+\)  (.*)/\1/p'
e:=sinh(acoth(z));
sinh(acoth(2.0))
numeric eval(e,z=2)
)quit
FR
```

Exact stdout

```text
0.5773502691_8962576451
- 0.5773502691_8962576451
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
z = acb(2)
a, b = (1/z).atanh().sinh(), -1/(z*z-1).sqrt()
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[0.577350269189625765 +/- 4.91e-19]
[-0.577350269189625765 +/- 4.91e-19]
```

Suggested Lean proposition

```lean
Real.sinh (Real.log 3 / 2) ≠ -(1 / Real.sqrt 3)
```

## 4. FriCAS 1.4.0 · `sinh(acosh(z))` selects the opposite analytic square root

At `z = -2+i`, both the acosh argument and the output radicand `2-4i` are off their cuts. In `elemntry.spad`, `isinh`, line 514, chooses the single principal `sqrt(y^2-1)`. Analytic continuation of sinh of principal acosh uses `sqrt(y-1)*sqrt(y+1)`.

```sh
fricas -nosman 2>/dev/null <<'FR' | sed -nE 's/^ +\([0-9]+\)  (.*)/\1/p'
e:=sinh(acosh(z));
u:=complex(-2,1);
sinh(acosh(u::Complex(Float)))
complexNumeric eval(e,z=u)
)quit
FR
```

Exact stdout

```text
- 1.7989074399_478672723 + 1.1117859405_02842344 %i
1.7989074399_478672723 - 1.1117859405_02842344 %i
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
z = acb(-2,1)
a, b = z.acosh().sinh(), (z*z-1).sqrt()
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[-1.79890743994786727 +/- 2.27e-18] + [1.11178594050284234 +/- 3.99e-18]j
[1.79890743994786727 +/- 2.27e-18] + [-1.11178594050284234 +/- 3.99e-18]j
```

Suggested Lean proposition

```lean
let z : ℂ := -2 + I
sinh (log (z + csqrt (z-1) * csqrt (z+1))) ≠ csqrt (z^2-1)
```

## 5. Maxima 5.50.0 · `rootscontract` changes the sign of a product of square roots

At `z = -2+i`, the two radicands are in the upper half-plane and their product `1-3i` is in the lower half-plane. `src/comm2.lisp`, `rtcon` lines 421–425 and `rtc-fixitup` lines 461–465, group radicands by their denominator, multiply them, then take one principal root. The manual describes the formal contraction. This is a direct counterexample to principal-value preservation by the requested default command.

```sh
maxima --very-quiet 2>/dev/null <<'MAC' | sed -n 's/^OUT //p'
display2d:false$ linel:1000$
domain:complex$ declare(z,complex)$
e:sqrt(z)*sqrt(z+1)$ f:rootscontract(e)$ w:-2+%i$
printf(true,"OUT ~a~%OUT ~a~%OUT ~a~%",string(f),string(float(rectform(subst(w,z,e)))),string(float(rectform(subst(w,z,f)))))$
MAC
```

Exact stdout

```text
sqrt(z^2+z)
1.0397782600555707*%i-1.442615274452683
1.442615274452683-1.0397782600555705*%i
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
z = acb(-2,1)
a, b = z.sqrt()*(z+1).sqrt(), (z*z+z).sqrt()
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[-1.44261527445268292 +/- 1.57e-19] + [1.03977826005557053 +/- 3.86e-18]j
[1.44261527445268292 +/- 1.57e-19] + [-1.03977826005557053 +/- 3.86e-18]j
```

Suggested Lean proposition

```lean
let z : ℂ := -2 + I
csqrt z * csqrt (z+1) ≠ csqrt (z^2+z)
```

## 6. Maxima 5.50.0 · `logcontract` drops a full turn in a sum of logarithms

At `z = -2+i`, all three principal logs are interior and the imaginary parts differ by `2π`. In `src/comm2.lisp`, `lgcplus` lines 276–278 and 290–293, the collected arguments are multiplied and logged without retaining the winding number. The manual describes the formal contraction. This is a direct counterexample to principal-value preservation by the requested default command.

```sh
maxima --very-quiet 2>/dev/null <<'MAC' | sed -n 's/^OUT //p'
display2d:false$ linel:1000$
domain:complex$ declare(z,complex)$
e:log(z)+log(z+1)$ f:logcontract(e)$ w:-2+%i$
printf(true,"OUT ~a~%OUT ~a~%OUT ~a~%",string(f),string(float(rectform(subst(w,z,e)))),string(float(rectform(subst(w,z,f)))))$
MAC
```

Exact stdout

```text
log(z*(z+1))
5.034139534781332*%i+1.1512925464970227
1.151292546497023-1.2490457723982544*%i
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
z = acb(-2,1)
a, b = z.log()+(z+1).log(), (z*(z+1)).log()
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[1.15129254649702284 +/- 2.01e-18] + [5.03413953478133205 +/- 1.10e-18]j
[1.15129254649702284 +/- 2.01e-18] + [-1.24904577239825443 +/- 4.18e-18]j
```

Suggested Lean proposition

```lean
let z : ℂ := -2 + I
log z + log (z+1) ≠ log (z*(z+1))
```


## 7. Maxima 5.50.0 and SageMath 10.10 · Venselaar IVP selects the negative Bernoulli root

The printed columns after the initial value are the derivative of the returned function and the required right-hand side at `x = 1`. The true solution is `1/(1+x)^2` on `x > -1`, obtained from `u = 1/sqrt(y) > 0`, `u' = u-x`, `u(0)=1`. The CAS candidate is `g(x)=(x+1-2exp(x))⁻²`. Its denominator is strictly negative throughout `[0,1]`. In Maxima `share/diffequations/ode2.mac`, `solvebernoulli` line 150 raises the transformed solution to power `−2` without retaining positivity. `ic1` line 339 calls `solve1` line 67, which takes the first algebraic root for the integration constant (`−2`, while `0` gives the actual solution). Sage `calculus/desolvers.py`, `desolve`, lines 579–583 and 606–613, uses that same `ode2`/`ic1` path. The balls below enclose the two sides of the ODE for `g`. 

```sh
maxima --very-quiet 2>/dev/null <<'MAC' | sed -n 's/^OUT //p'
display2d:false$ linel:1000$
eq:'diff(y,x)=2*y*(x*sqrt(y)-1)$
s:ode2(eq,y,x)$ f:rhs(ic1(s,x=0,y=1))$
printf(true,"OUT ~a~%OUT ~a~%OUT ~a~%OUT ~a~%",string(f),string(subst(0,x,f)),string(float(subst(1,x,diff(f,x)))),string(float(subst(1,x,2*f*(x*sqrt(f)-1)))))$
MAC
PATH="$PWD/../sage-env/bin:$PATH" DOT_SAGE="$PWD/sage-user" MPLCONFIGDIR="$PWD/sage-mpl" sage -c 'x=var("x"); y=function("y")(x)
g=desolve(diff(y,x)==2*y*(x*sqrt(y)-1),y,ics=[0,1])
print(g); print(g.subs(x=0), g.diff(x).subs(x=1).n(), (2*g*(x*sqrt(g)-1)).subs(x=1).n())'
```

Exact stdout

```text
1/(x^2+(2-4*%e^x)*x+4*%e^(2*x)-4*%e^x+1)
1
-0.2186268684492658
-0.12007001888920005
1/(x^2 - 2*x*(2*e^x - 1) + 4*e^(2*x) - 4*e^x + 1)
1 -0.218626868449266 -0.120070018889200
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
x = acb(1)
d = x+1-2*x.exp()
y = 1/d**2
a, b = -2*(1-2*x.exp())/d**3, 2*y*(x*y.sqrt()-1)
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[-0.218626868449265858 +/- 1.13e-19]
[-0.120070018889200037 +/- 3.28e-19]
```

Suggested Lean proposition

```lean
let g : ℝ → ℝ := fun x => (x+1-2*Real.exp x)^(-2 : ℤ)
deriv g 1 ≠ 2 * g 1 * (Real.sqrt (g 1) - 1)
```

## 8. SymPy 1.14.0 · the right limit of an argument below the negative axis uses the upper lip

For every `x > 0`, `arg(-1-ix) = -π+atan(x)`, so the approach expression is constant, including at the rational witness `x = 1`. In `series/limits.py`, `Limit.doit`'s `set_signs`, lines 279 and 285–288, replaces `arg` with `π` based only on the negative real *limit* of its argument. The approach is strictly below the cut.

```sh
python3 - <<'PY'
from sympy import *
x = Symbol('x', real=True)
e = arg(-1-I*x)-atan(x)
print(limit(e,x,0,dir='+'), e.subs(x,1), e.subs(x,Rational(1,8)).simplify())
PY
```

Exact stdout

```text
pi -pi -pi
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
t = acb(1)
a = acb(acb(-1,-1).arg())-t.atan()
b = acb.pi()
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[-3.14159265358979324 +/- 1.54e-18]
[3.14159265358979324 +/- 1.54e-18]
```

Suggested Lean proposition

```lean
¬ Filter.Tendsto (fun x : ℝ => Complex.arg (-1 - I*(x:ℂ)) - Real.arctan x) (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi)
```

## 9. SymPy 1.14.0 · definite integral of a principal square root is negative

The positive parameter is `a = 1`. The integrand is finite at the crossing and the real part is positive away from `x = 0`. Conjugate symmetry gives the integral as twice the real part on `[0,1]`. Rationalizing that real part gives the analytic integrand used by Arb. `integrals/integrals.py`, `Integral.doit`, line 717 calls `core/expr.py`, `Expr._eval_interval`, lines 991 and 998–1014. It subtracts the endpoint values and searches denominator and log zeros for interior jumps. The primitive `2(-1+ix)^(3/2)/(3i)` has neither, yet its two one-sided values at zero differ. The missing correction is `4/3`.

```sh
python3 - <<'PY'
from sympy import *
a = Symbol('a', positive=True)
x = Symbol('x', real=True)
e = sqrt(-a+I*x)
f = integrate(e,(x,-1,1))
print(f)
print(2*re(Integral(e.subs(a,1),(x,0,1)).evalf(12)), f.subs(a,1).evalf(12))
PY
```

Exact stdout

```text
2*I*(-a - I)**(3/2)/3 - 2*I*(-a + I)**(3/2)/3
0.475207662793 -0.858125670541 + 0.e-17*I
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
a = acb.integral(lambda t,h: acb(2).sqrt()*t/((1+t*t).sqrt(analytic=h)+1).sqrt(analytic=h),0,1)
p = acb(3)/2
b = 2*acb(0,1)*(acb(-1,-1)**p-acb(-1,1)**p)/3
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[0.475207662792556500 +/- 3.53e-19]
[-0.858125670540776833 +/- 1.95e-20] + [+/- 1.02e-76]j
```

Suggested Lean proposition

```lean
let F : ℂ → ℂ := fun z => 2*z^(3/2:ℂ)/(3*I)
(∫ x : ℝ in (-1)..1, csqrt (-1 + I*(x:ℂ))) ≠ F (-1+I) - F (-1-I)
```

## 10. Maxima 5.50.0 · a principal log integral loses the jump of its primitive

Witness `a = 1` satisfies the strict assumption. The imaginary part of the integrand is odd away from zero. One point has no effect on the integral. The real part is `log(1+x²)/2`. The wrong answer is low by exactly `2π`. In `src/defint.lisp`, `discontinuities` lines 1005–1007 searches only for zeros of the log argument. `intsubs` lines 964–971 takes the unsplit endpoint difference. A Lisp trace on this input showed it considered only `−a+ix` as a possible zero and called `whole-intsubs` directly over `[-1,1]`. The path crosses the cut at a nonzero argument.

```sh
maxima --very-quiet 2>/dev/null <<'MAC' | sed -n 's/^OUT //p'
display2d:false$ linel:1000$
domain:complex$ assume(a>0)$
e:log(-a+%i*x)$ f:integrate(e,x,-1,1)$
q:first(quad_qags(realpart(subst(1,a,e)),x,-1,1))$
printf(true,"OUT ~a~%OUT ~a~%OUT ~a~%",string(f),string(q),string(float(rectform(subst(1,a,f)))))$
MAC
```

Exact stdout

```text
(%i*log(%i-a)-%i)*a-(%i*log(-a-%i)-%i)*a+log(%i-a)+log(-a-%i)-2
0.26394350735484173
-6.019241799824744
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
a = acb.integral(lambda t,h: (1+t*t).log(analytic=h)/2,-1,1)
u, v, i = acb(-1,1), acb(-1,-1), acb(0,1)
b = ((u*u.log()-u)-(v*v.log()-v))/i
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[0.263943507354841929 +/- 3.52e-19]
[-6.01924179982474455 +/- 1.73e-18] + [+/- 1.66e-76]j
```

Suggested Lean proposition

```lean
let F : ℂ → ℂ := fun z => (z*log z-z)/I
(∫ x : ℝ in (-1)..1, log (-1 + I*(x:ℂ))) ≠ F (-1+I) - F (-1-I)
```


## 11. Giac 2.0.0 (2.0.0.19) · eager logarithm of a reciprocal on the negative axis

The real rational witness is `x = -2`. Both logarithms are finite. This discrepancy is confined to the cut. Giac's own point evaluator chooses `+π` at `−1/2`. `src/usual.cc`, `ln`, lines 473–474, unconditionally negates the denominator's log for a symbolic scalar reciprocal, reversing that boundary value.

```sh
icas 2>/dev/null <<'GI' | sed -n '/^\[/p'
complex_mode:=1;
[ln(1/x),evalf(ln(1/(-2))),evalf(subst(ln(1/x),x=-2))];
GI
```

Exact stdout

```text
[-ln(x),-0.69314718056+3.14159265359*i,-0.69314718056-3.14159265359*i]
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
x = acb(-2)
a, b = (1/x).log(), -x.log()
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[-0.693147180559945309 +/- 4.18e-19] + [3.14159265358979324 +/- 1.54e-18]j
[-0.693147180559945309 +/- 4.18e-19] + [-3.14159265358979324 +/- 1.54e-18]j
```

Suggested Lean proposition

```lean
log (1 / (-2 : ℂ)) ≠ -log (-2 : ℂ)
```

## 12. Giac 2.0.0 (2.0.0.19) · a positive base is insufficient to expand `ln(2^(ix))`

Witness `x = 6` is real. The log argument has strictly negative imaginary part, and `π < 6 log 2 < 2π`. The inner numeric evaluation in Giac forces the log to receive the actual point. `src/usual.cc`, `ln`, lines 485–490, tests positivity of the base and multiplies its log by the exponent without bounding the exponent's imaginary part.

```sh
icas 2>/dev/null <<'GI' | sed -n '/^\[/p'
complex_mode:=1;
[ln(2^(i*x)),evalf(ln(evalf(2^(i*6)))),evalf(subst(ln(2^(i*x)),x=6))];
GI
```

Exact stdout

```text
[i*x*ln(2),-3.59176314193e-15-2.12430222382*i,4.15888308336*i]
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
w = acb(0,6)
a, b = (acb(2)**w).log(), w*acb(2).log()
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[+/- 2.20e-77] + [-2.12430222381991462 +/- 4.22e-19]j
[4.15888308335967186 +/- 3.50e-18]j
```

Suggested Lean proposition

```lean
log ((2:ℂ) ^ (6*I)) ≠ 6*I*log 2
```

## 13. Giac 2.0.0 (2.0.0.19) · `trigsimplify` drops a complex Fourier coefficient

At the real witness `x = 0`, the two results are exactly `2` and `sqrt(3)`. `src/subst.cc`, `tcollect`, lines 2985–3003, uses the real-amplitude formula with amplitude `sqrt(A²+B²)` and angle `arg(A+iB)` on complex coefficients `A=2`, `B=i`. The radicand is 3 and the argument of `arg` is 1. `_trigsimplify` includes this candidate at line 3721.

```sh
icas 2>/dev/null <<'GI' | sed -n '/^\[/p'
complex_mode:=1;
u:=2*cos(x)+i*sin(x);
f:=trigsimplify(u);
[f,subst(u,x=0),subst(f,x=0)];
GI
```

Exact stdout

```text
[sqrt(3)*cos(x),2,sqrt(3)]
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
x, i = acb(0), acb(0,1)
a, b = 2*x.cos()+i*x.sin(), acb(3).sqrt()*x.cos()
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
2.00000000000000000
[1.73205080756887729 +/- 3.53e-18]
```

Suggested Lean proposition

```lean
2*cos (0:ℂ) + I*sin 0 ≠ csqrt 3 * cos 0
```

## 14. Giac 2.0.0 (2.0.0.19) · the half-angle square-root rule substitutes a complex modulus

The variable is explicitly complex and `z = 1+i` lies off the cut since `Im(1+cos(z)) < 0`. `src/usual.cc`, `sqrt`, lines 1369–1373, returns `sqrt(2*a)*abs(cos(z/2))` when the constant equals the cosine coefficient. The modulus of a nonreal cosine discards its phase.

```sh
icas 2>/dev/null <<'GI' | sed -n '/^\[/p'
complex_mode:=1;
assume(z,complex);
f:=sqrt(1+cos(z));
[f,evalf(sqrt(1+evalf(cos(1+i)))),evalf(subst(f,z=1+i))];
GI
```

Exact stdout

```text
[sqrt(2)*abs(cos(z/2)),1.39948436322-0.353307879584*i,1.44339285736]
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
z = acb(1,1)
a, b = (1+z.cos()).sqrt(), acb(2).sqrt()*abs((z/2).cos())
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[1.39948436322356466 +/- 4.20e-18] + [-0.353307879583964591 +/- 5.93e-20]j
[1.44339285736191153 +/- 4.24e-18]
```

Suggested Lean proposition

```lean
let z : ℂ := 1+I
csqrt (1+cos z) ≠ csqrt 2 * (↑‖cos (z/2)‖ : ℂ)
```

## 15. SymPy 1.14.0 · `solveset` accepts a logarithm value outside its range

The claimed solution `z = 1` lies strictly inside the log domain. In `solvers/solveset.py`, `_invert_complex`, lines 550–557, applying the declared inverse `exp` discards the range restriction of principal `log`. Substitution back into the original residual gives `−2πi`.

```sh
python3 - <<'PY'
from sympy import *
z = Symbol('z')
e = log(z)-2*pi*I
s = solveset(e,z,domain=S.Complexes)
print(s, e.subs(z,1))
PY
```

Exact stdout

```text
{1} -2*I*pi
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
a, b = acb(1).log(), 2*acb.pi()*acb(0,1)
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
0
[6.28318530717958648 +/- 3.08e-18]j
```

Suggested Lean proposition

```lean
log (1:ℂ) ≠ 2*(Real.pi:ℂ)*I
```

### The same parasitic logarithm root in Maxima 5.50.0

At the identical witness `z=1`, direct `solve` returns the same spurious root. Maxima's `src/solve.lisp`, `usolve`, lines 857–859, exponentiates the target in its dedicated `%log` clause. That clause bypasses the round-trip test in lines 849–855. The preceding Arb enclosure and Lean statement apply verbatim.

```sh
maxima --very-quiet 2>/dev/null <<'MAC' | sed -n 's/^OUT //p'
display2d:false$ linel:1000$
domain:complex$ declare(z,complex)$
s:solve(log(z)=2*%pi*%i,z)$
printf(true,"OUT ~a~%OUT ~a~%",string(s),string(subst(rhs(first(s)),z,log(z)-2*%pi*%i)))$
MAC
```

Exact stdout

```text
[z = 1]
-(2*%i*%pi)
```

## 16. SymPy 1.14.0 · real-domain `solveset` inverts the wrong cube-root operation

Witness `x = −8` belongs to the declared real search domain. SymPy's input is `Pow(x,1/3)`, whose own point value is `1+i√3`. `solvers/solveset.py`, `_invert_real`, lines 284–291, uses `real_root` and returns the odd-numerator inverse without checking the original principal power. The negative-axis convention is established by the exact in-session substitution.

```sh
python3 - <<'PY'
from sympy import *
x = Symbol('x',real=True)
e = x**Rational(1,3)+2
s = solveset(e,x,domain=S.Reals)
print(s, e.subs(x,-8), expand_complex(e.subs(x,-8)))
PY
```

Exact stdout

```text
{-8} 2 + 2*(-1)**(1/3) 3 + sqrt(3)*I
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
x = acb(-8)
a, b = x**(acb(1)/3), acb(-2)
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[1.00000000000000000 +/- 1e-22] + [1.73205080756887729 +/- 3.53e-18]j
-2.00000000000000000
```

Suggested Lean proposition

```lean
(-8:ℂ) ^ (1/3:ℂ) ≠ -2
```

## 17. SageMath 10.10 · NumPy dispatch of `arccot` returns a different branch from symbolic substitution

At `x = −1`, Sage’s symbolic and scalar point convention is `atan(1/x) = −π/4`. `functions/trig.py`, `Function_arccot._eval_numpy_`, line 808, instead subtracts `arctan(x)` from `π/2`, yielding `3π/4`. Both arguments of atan are real and away from its cuts. This is a discrepancy between evaluation paths for the same public Sage function.

```sh
PATH="$PWD/../sage-env/bin:$PATH" DOT_SAGE="$PWD/sage-user" MPLCONFIGDIR="$PWD/sage-mpl" sage -c 'import numpy as np
x=var("x")
print(arccot(x).subs(x=-1), arccot(-1).n())
print(arccot(np.array([-1.0])))'
```

Exact stdout

```text
-1/4*pi -0.785398163397448
[2.35619449]
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
x = acb(-1)
a, b = (1/x).atan(), acb.pi()/2-x.atan()
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[-0.785398163397448310 +/- 3.85e-19]
[2.35619449019234493 +/- 1.16e-18]
```

Suggested Lean proposition

```lean
Real.arctan (1 / (-1:ℝ)) ≠ Real.pi/2 - Real.arctan (-1)
```

## 18. Giac 2.0.0 (2.0.0.19) · `asin(sin(z))` reduces a complex angle with a complex period index

The witness `z = 1+4i` is in the principal inverse strip, and `sin(z)` has nonzero imaginary part. In `src/usual.cc`, `asin`, lines 2326–2329, `_round` is applied to the entire complex angle divided by π. At this point rounding both coordinates gives `i`. Giac evaluates `(-1)^i` as `exp(-π)`. A strip index must be a real integer. The index for this witness is zero. The Lean expression for principal asin uses its log definition.

```sh
icas 2>/dev/null <<'GI' | sed -n '/^\[/p'
complex_mode:=1;
assume(z,complex);
f:=asin(sin(z));
[f,evalf(asin(evalf(sin(1+4*i)))),evalf(subst(f,z=1+4*i))];
GI
```

Exact stdout

```text
[(-1)^(floor(z/pi+1/2+i/2))*(z-floor(z/pi+1/2+i/2)*pi),1.00000000001+4.0*i,0.432139182637e-1+0.370951449048e-1*i]
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
z, i = acb(1,4), acb(0,1)
a, b = z.sin().asin(), (-acb.pi()).exp()*(z-i*acb.pi())
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[1.00000000000000000 +/- 1e-22] + [4.00000000000000000 +/- 3e-22]j
[0.0432139182637722498 +/- 2.56e-20] + [0.0370951449047923063 +/- 4.17e-20]j
```

Suggested Lean proposition

```lean
let z : ℂ := 1+4*I
let v := sin z
(-I) * log (I*v+csqrt (1-v^2)) ≠ exp (-(Real.pi:ℂ))*(z-I*(Real.pi:ℂ))
```

## 19. SageMath 10.10 · `real_nth_root` pushes a complex outer exponent through the root

At the real witness `x = 1` the original real cube root is `exp(1/3)`. The new inner base is exactly `exp(2πi)=1`, so both sides have valid real-root inputs at the witness. In `functions/other.py`, `Function_real_nth_root._power_`, line 932, returns `real_nth_root(base**power_param,exp)` with no condition on the outer exponent. This moves the principal logarithm reduction ahead of taking the real root.

```sh
PATH="$PWD/../sage-env/bin:$PATH" DOT_SAGE="$PWD/sage-user" MPLCONFIGDIR="$PWD/sage-mpl" sage -c 'x=var("x",domain="real")
h=2*pi*I
f=real_nth_root(exp(x),3)^h
print(f)
print(CC(real_nth_root(RR(exp(1)),3))^CC(h), f.subs(x=1))'
```

Exact stdout

```text
real_nth_root((e^x)^(2*I*pi), 3)
-0.500000000000000 + 0.866025403784439*I 1
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
i, p = acb(0,1), acb.pi()
a = (acb(1)/3).exp()**(2*p*i)
# At x=1 the new inner base is exp(2*pi*i)=1 exactly.
b = acb(1)
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[-0.500000000000000000 +/- 3e-23] + [0.866025403784438647 +/- 2.37e-19]j
1.00000000000000000
```

Suggested Lean proposition

```lean
(exp (1/3:ℂ)) ^ (2*(Real.pi:ℂ)*I) ≠ (1:ℂ)
```


## 20. SymPy 1.14.0 · a real solution is lost when the radical takes a nonreal principal value

The real witnesses are `1` and `2`. Squaring the second factor’s equation forces `3+4ix=(2+i)²`, hence `x=1`. Conversely, at 1 the principal square root is exactly `2+i`, inside its range and off the cut. The other factor gives exactly `x=2`. `solvers/solveset.py`, `_invert_real`, lines 266–281, intersects the target values with `[0,∞)` merely because the unknown is real. The intermediate expression can be complex. This is a different defect from the odd-root inversion in finding 16. For a numerical inequality between sets, the balls compare the sums of their distinct elements (`3` versus `2`). The same calculation checks the missing root's residual exactly.

```sh
python3 - <<'PY'
from sympy import *
x = Symbol('x',real=True)
p = (x-2)*(sqrt(3+4*I*x)-(2+I))
s = solveset(p,x,domain=S.Reals)
print(s, p.subs(x,1).expand(complex=True).simplify(), s.contains(1))
print(solveset(p,x,domain=S.Complexes))
PY
```

Exact stdout

```text
{2} 0 False
{1, 2}
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
w = acb(1)
r = (3+4*acb(0,1)*w).sqrt()
assert r == acb(2,1)
assert (w-2)*(r-acb(2,1)) == acb(0)
# Sums of the two finite root sets, derived below.
a, b = w+2, acb(2)
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
3.00000000000000000
2.00000000000000000
```

Suggested Lean proposition

```lean
{x : ℝ | ((x:ℂ)-2)*(csqrt (3+4*I*(x:ℂ))-(2+I))=0} ≠ ({2} : Set ℝ)
```


## 21. Giac 2.0.0 (2.0.0.19) · floating-point `acosh` negates the boundary angle at −1/2

The real witness `−1/2` is exactly representable in binary. Giac's symbolic substitution and its exact-argument evaluator both choose the positive imaginary principal value. The double-argument evaluator gives the opposite value. In `src/usual.cc`, `acosh` lines 2793–2801 dispatch to `acoshasln`. There, lines 2775–2779 negate the entire logarithm whenever the real argument is known negative. For a symbol of unknown sign that test does not fire. The negative-axis branch of the inner square root is fixed here by the CAS's own exact result. The `~10⁻¹⁵` real components in its output are rounding noise.

```sh
icas 2>/dev/null <<'GI' | sed -n '/^\[/p'
complex_mode:=1;
f:=acosh(x);
[f,evalf(subst(f,x=-1/2)),evalf(acosh(-1/2)),acosh(-0.5)];
GI
```

Exact stdout

```text
[ln(x+sqrt(x*x-1)),-1.00493453252e-15+2.09439510239*i,-4.08167483073e-15+2.09439510239*i,1.00493453252e-15-2.09439510239*i]
```

Independent enclosure of the input or true value, followed by the returned value

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
x = acb(-1)/2
a = x.acosh()
b = -(x+(x*x-1).sqrt()).log()
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

```text
[2.09439510239319549 +/- 2.31e-18]j
[+/- 8.58e-78] + [-2.09439510239319549 +/- 2.31e-18]j
```

Suggested Lean proposition

```lean
let x : ℂ := -1/2
log (x + csqrt (x+1) * csqrt (x-1)) ≠ -log (x+csqrt (x*x-1))
```


## Venselaar IVP across the five systems

These paired sessions use `y' = 2y(x√y+c)` and `y(0)=1`. For `c=-1` the unique positive solution through zero is `(1+x)⁻²` on `x>-1`. For `c=+1` it is `(1-x)⁻²` on `x<1`. Substituting `u=1/√y` gives `u'=-x-cu`, `u(0)=1`, and requires `u>0`. Both true solutions exist at `x=1/2`, where they take the respective values `4/9` and `4`.

| System | Original and sign-flipped IVPs |
|---|---|
| SymPy 1.14.0 | Raised `NotImplementedError` for both. |
| Maxima 5.50.0 | Returned parasitic functions for both. Finding 7 gives the original residual. |
| SageMath 10.10 | Returned the same parasitic functions via Maxima. |
| FriCAS 1.4.0 | Returned the distinguished string `"failed"` for both. |
| Giac 2.0.0 (2.0.0.19) | Returned an empty list for both. Its Bernoulli recognizer missed a product representation of the radical. |

Giac's diagnostic shows `y*sqrt(y)` as the separated dependent-variable factor. In `src/desolve.cc`, `desolve_f`, lines 1445–1452, the Bernoulli recognizer accepts only a single `at_pow` node with base `y`. The product fails that test and the first-order path returns the accumulated empty vector at line 1499. The last Giac output below exhibits the factored term. The outer brackets in the commands preserve the result through the command-line output filter. An empty solver result here records an omitted explicit solution. It contributes no extra entry to the numerical inequality count.

### SymPy

```sh
python3 - <<'PY'
from sympy import *
x = Symbol('x')
y = Function('y')(x)
for c in [-1,1]:
    try:
        print(dsolve(Eq(y.diff(x),2*y*(x*sqrt(y)+c)),y,ics={y.subs(x,0):1}))
    except NotImplementedError as ex:
        print(type(ex).__name__, str(ex))
PY
```

Exact stdout

```text
NotImplementedError Initial conditions produced too many solutions for constants
NotImplementedError Initial conditions produced too many solutions for constants
```

### Maxima

```sh
maxima --very-quiet 2>/dev/null <<'MAC' | sed -n 's/^OUT //p'
display2d:false$ linel:1000$
for c in [-1,1] do block([g],g:rhs(ic1(ode2('diff(y,x)=2*y*(x*sqrt(y)+c),y,x),x=0,y=1)),printf(true,"OUT ~a  ~a  ~a~%",c,string(g),string(float(subst(1/2,x,g)))))$
MAC
```

Exact stdout

```text
-1  1/(x^2+(2-4*%e^x)*x+4*%e^(2*x)-4*%e^x+1)  0.3095208914399914
1  %e^(2*x)/(%e^(2*x)*x^2+(4*%e^x-2*%e^(2*x))*x+%e^(2*x)-4*%e^x+4)  1.9667367958875228
```

### SageMath

```sh
PATH="$PWD/../sage-env/bin:$PATH" DOT_SAGE="$PWD/sage-user" MPLCONFIGDIR="$PWD/sage-mpl" sage -c 'x=var("x")
y=function("y")(x)
for c in [-1,1]:
    g=desolve(diff(y,x)==2*y*(x*sqrt(y)+c),y,ics=[0,1])
    print(c,g,g.subs(x=1/2).n())'
```

Exact stdout

```text
-1 1/(x^2 - 2*x*(2*e^x - 1) + 4*e^(2*x) - 4*e^x + 1) 0.309520891439991
1 e^(2*x)/(x^2*e^(2*x) - 2*x*(e^(2*x) - 2*e^x) + e^(2*x) - 4*e^x + 4) 1.96673679588752
```

### FriCAS

```sh
fricas -nosman 2>/dev/null <<'FR' | sed -nE 's/^ +\([0-9]+\)  (.*)/\1/p'
y:=operator 'y;
solve(D(y(x),x)=2*y(x)*(x*sqrt(y(x))-1),y,x=0,[1])
solve(D(y(x),x)=2*y(x)*(x*sqrt(y(x))+1),y,x=0,[1])
)quit
FR
```

Exact stdout

```text
"failed"
"failed"
```

### Giac

```sh
icas 2>/dev/null <<'GI' | sed -n '/^\[/p'
complex_mode:=1;
step_infolevel(2);
[desolve([y'=2*y*(x*sqrt(y)-1),y(0)=1],x,y)];
[desolve([y'=2*y*(x*sqrt(y)+1),y(0)=1],x,y)];
[factor(subst(2*y*(x*sqrt(y)-1),y=2*y)-2*(2*y*(x*sqrt(y)-1)))];
GI
```

Exact stdout

```text
[[]]
[[]]
[4*sqrt(y)*y*(sqrt(2)-1)*x]
```

### Sign-flipped IVP at one half

At `x=1/2`, the two balls enclose the true value and Maxima/Sage's value respectively. The proposed point inequality is `(4 : ℝ) ≠ ((1/2 : ℝ)-1+2*Real.exp (-1/2))^(-2 : ℤ)`.

```sh
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
x = acb(1)/2
a, b = 1/(1-x)**2, 1/(x-1+2*(-x).exp())**2
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

Exact stdout

```text
4.00000000000000000
[1.96673679588752242 +/- 4.08e-18]
```

## Related FriCAS reciprocal-root rule

The real witness `z=-2` also refutes the eager `cosh(acsch(z))` rule in `elemntry.spad`, `icosh`, line 529. It returns `sqrt(z^2+1)/z` and therefore loses the sign in extracting a denominator from a principal square root. This is grouped with the reciprocal-radical error in finding 2. A Lean statement is `Real.cosh (Real.log ((-1/2 : ℝ) + Real.sqrt (1 + (-1/2 : ℝ)^2))) ≠ Real.sqrt 5 / (-2)`. The CAS prints its two point values first, followed by the two 256-bit enclosures.

```sh
fricas -nosman 2>/dev/null <<'FR' | sed -nE 's/^ +\([0-9]+\)  (.*)/\1/p'
f:=cosh(acsch(z));
cosh(acsch(-2.0))
numeric eval(f,z=-2)
)quit
FR
python3 - <<'PY'
from flint import acb, ctx
ctx.prec = 256
z = acb(-2)
a, b = (1/z).asinh().cosh(), (z*z+1).sqrt()/z
assert a.is_finite() and b.is_finite() and not a.overlaps(b)
print(a.str(18))
print(b.str(18))
PY
```

Exact stdout

```text
1.1180339887_498948482
- 1.1180339887_498948482
[1.11803398874989485 +/- 1.80e-18]
[-1.11803398874989485 +/- 1.80e-18]
```

---

## Disposition (checked 2026-11-28)

Checked against `FINDINGS.md`, `TRIAGE.md`, `HORSESHIT.md`, `lean/CasAudit/**`, `docs/FRICAS-ELEMNTRY-AUDIT.md` and `repros/verify_findings.py`.

| # | Lead in this report | Disposition |
|---|---|---|
| 1 | SymPy `refine(sqrt(z**3), Q.real(z))` → `Abs(z)**(3/2)`, `z = -1` | became F02 (`f02_sympy_refine_sqrt_cube_false`) |
| 1a | Same rule, interior witness: `refine(sqrt(z**I), Q.positive(z**I))` → `Abs(z)**(I/2)`, `z = i` | not followed up |
| 2 | FriCAS `sin(asec(z))` → `sqrt(z^2-1)/z`, `z = -2` | became F09 (`f09_fricas_sin_asec_neg_false`, `sin_asec`). Correction: the ledger classifies F09 as Class III (algebraic-kernel sheet choice; `asec_kernel` holds algebraically), not as a source defect. The ledger's provenance column credits this lead to Devin; it appears in this report and not in `reviews/05`. |
| 3 | FriCAS `sinh(acoth(z))` → `-1/sqrt(z^2-1)`, `z = 2` | became F08 (`f08_fricas_sinh_acoth_pos_false`, `acoth_kernel_false`) |
| 4 | FriCAS `sinh(acosh(z))` → `sqrt(z^2-1)`, `z = -2+i` | became F10 (`f10_fricas_sinh_acosh_cut_false`, `sinh_acosh`). Correction: the ledger classifies F10 as Class III (sheet choice; `acosh_kernel` holds algebraically). Ledger provenance: generator. |
| 5 | Maxima `rootscontract(sqrt(z)*sqrt(z+1))` → `sqrt(z^2+z)`, `z = -2+i` | rejected: documented formal contraction, recorded in `TRIAGE.md` (Maxima `rootscontract` rows) and the header of `lean/CasAudit/Findings/BranchCuts.lean`; the command was dropped from the runner action lists |
| 6 | Maxima `logcontract(log(z)+log(z+1))` → `log(z*(z+1))`, `z = -2+i` | rejected: documented formal contraction, recorded in `TRIAGE.md` (Maxima `logcontract` rows) and the header of `lean/CasAudit/Findings/BranchCuts.lean`; the command was dropped from the runner action lists |
| 7 | Maxima `ode2`+`ic1` and Sage `desolve` on Venselaar's IVP → `1/(x+1-2e^x)^2` | became F22 (`f22_maxima_sage_venselaar_ivp_false`, `venselaar_ivp_unique`, `venselaarCas_solves_conjugate_ode`). Ledger provenance: primary source (MO #16521). |
| 8 | SymPy `limit(arg(-1-I*x)-atan(x), x, 0, '+')` → `pi` | became F16 (`f16_sympy_limit_arg_below_cut_false`) |
| 9 | SymPy `integrate(sqrt(-a+I*x), (x,-1,1))`, `a > 0`, value at `a = 1` is `-0.858…` | became F18 (`f18_sympy_defint_sqrt_cut_false`) |
| 10 | Maxima `integrate(log(-a+%i*x), x, -1, 1)`, `a > 0`, low by `2π` | became F17 (`f17_maxima_defint_log_cut_false`) |
| 11 | Giac `ln(1/x)` → `-ln(x)` under `complex_mode:=1`, `x = -2` | became F12, Giac half (`f12_maxima_giac_log_inv_neg_false`, `f12_log_inv_locus`). The ledger's provenance column credits the Giac half to Grok; it appears in this report and not in `reviews/06`. |
| 12 | Giac `ln(2^(i*x))` → `i*x*ln(2)`, `x = 6` | became F15 (`f15_giac_ln_pos_base_imag_exp_false`, `f15_log_exp_imag_locus`). The ledger's provenance column credits Grok; the lead appears in this report and not in `reviews/06`. |
| 13 | Giac `trigsimplify(2*cos(x)+i*sin(x))` → `sqrt(3)*cos(x)`, `x = 0` | became F13 (`f13_giac_trigsimplify_complex_coeff_false`). Provenance column: as for row 12. |
| 14 | Giac `sqrt(1+cos(z))` → `sqrt(2)*abs(cos(z/2))`, `z = 1+i` | became F14 (`f14_giac_sqrt_one_add_cos_false`). Provenance column: as for row 12. |
| 15 | SymPy `solveset(log(z)-2*pi*I, z, S.Complexes)` → `{1}` | became F19, SymPy half (`f19_sympy_solveset_log_range_false`) |
| 15a | Maxima `solve(log(z)=2*%pi*%i, z)` → `[z = 1]` | became F19, Maxima half (same theorem; checked live in `repros/verify_findings.py`) |
| 16 | SymPy `solveset(x**Rational(1,3)+2, x, S.Reals)` → `{-8}` | became F20 (`f20_sympy_solveset_real_cube_root_false`) |
| 17 | Sage `arccot(np.array([-1.0]))` → `2.356…` against symbolic `-pi/4` | not followed up |
| 18 | Giac `asin(sin(z))` under `assume(z,complex)` uses a complex period index (`usual.cc` 2326–2329); at `z = 1+4i` gives `0.0432…+0.0371…i` against `1+4i` | not followed up in waves one and two; taken up in wave three |
| 19 | Sage `real_nth_root(exp(x),3)^(2*pi*I)` → `real_nth_root((e^x)^(2*I*pi), 3)`, `x = 1` | became F03 (`f03_sage_real_nth_root_cpow_false`). The ledger's provenance column credits Devin; the lead appears in this report and not in `reviews/05`. |
| 20 | SymPy `solveset((x-2)*(sqrt(3+4*I*x)-(2+I)), x, S.Reals)` → `{2}`, missing `1` | became F21 (`f21_sympy_solveset_missed_real_root_false`) |
| 21 | Giac `acosh(-0.5)` → `-2.094…i` against exact-argument `+2.094…i` | not followed up |
| A1 | Appendix: SymPy `dsolve(..., ics={y(0):1})` raises `NotImplementedError` on both IVPs | acted on: the F22 row of `FINDINGS.md` and `repros/verify_findings.py` record that SymPy returns no IVP answer; SymPy is not an F22 system |
| A2 | Appendix: FriCAS returns `"failed"` on both IVPs | not followed up |
| A3 | Appendix: Giac `desolve` returns `[]` on both IVPs; Bernoulli recogniser in `desolve.cc` 1445–1452 misses `y*sqrt(y)` | not followed up |
| A4 | Appendix: sign-flipped IVP `y' = 2y(x√y+1)`, `y(0)=1`: Maxima and Sage return `1.9667…` at `x = 1/2` against `4` | not followed up |
| A5 | FriCAS `cosh(acsch(z))` → `sqrt(z^2+1)/z`, `z = -2` (`elemntry.spad` 529) | acted on: row 529 of `docs/FRICAS-ELEMNTRY-AUDIT.md` (conditional under principal semantics, passes algebraically), theorems `cosh_acsch` and `cosh_acsch_witness` in `lean/CasAudit/FriCAS/ElemntryHyp.lean`; no ledger number |
