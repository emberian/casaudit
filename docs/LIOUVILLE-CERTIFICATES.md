# Two certificates of non-elementary integration

For every characteristic-zero field $k$ of constants, the following two integrands have no antiderivative in any finite elementary differential tower preserving constants over the indicated field.

| Integrand | Base field and derivation | Lean theorem |
| --- | --- | --- |
| $t=e^{x^2}$ | $k(x)(t)$, $x'=1$, $t'=2xt$ | `exp_x_sq_no_elementary_antiderivative` |
| $t/x=e^x/x$ | $k(x)(t)$, $x'=1$, $t'=t$ | `exp_x_div_x_no_elementary_antiderivative` |

Both declarations live in `CasAudit.Liouville`. Here $x$ and $t$ are independent rational-function indeterminates. The exponential notation records the chosen differential equation for $t$. One may take $k=\mathbb Q$ or $k=\mathbb C$. The quantified tower starts at the field containing the integrand. [Certificate statements](../lean/CasAudit/Liouville/Certificates.lean)

For a classical elementary tower $E_0=k(x)\subseteq\cdots\subseteq E_n$ already containing $t$ at its top, the usual change of base takes the intermediate fields $E_j(t)$ inside $E_n$. Each old generator still satisfies its logarithmic or exponential differential equation over the enlarged field, or gives a finite algebraic step if it becomes algebraic. The intermediate fields inherit the common constants from $E_n$. The Lean statements take the resulting tower over $k(x)(t)$ as their input.

## Checking the proof

From the project's `lean` directory, run

```sh
lake build CasAudit.Liouville.Certificates
```

Each certificate and the elementary tower theorem carries a `#assert_trust kernel` check. The hypotheses of `IsElementaryExtension` describe the field adjunctions and their constants. The constructors accept a finite-dimensional extension or a rational-function presentation of a transcendental logarithm or exponential. They also record compatibility of the algebra maps when composing steps. [Tower definition and induction](../lean/CasAudit/Liouville/Tower.lean)

## How the descent works

Mathlib's `IsLiouville F K` descends a representation of a base-field element as a derivative plus a finite sum of logarithmic derivatives with constant coefficients. Its finite-dimensional instance handles algebraic steps. Taking the sum empty gives the starting representation whenever an antiderivative exists at the top of the tower. [Mathlib v4.35.0](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/FieldTheory/Differential/Liouville.lean)

Write $D$ for the differential and let $D t=b+st$, with $b,s\in F$. Euclidean division decomposes each rational function uniquely into a polynomial part and a strictly proper remainder. The quotient rule shows that $D$ preserves both summands. For a nonzero rational function $u$ with reduced numerator $P$ and monic denominator $Q$, the polynomial part of $D u/u$ is

$$
\frac{D(\operatorname{lc}P)}{\operatorname{lc}P} + (\deg P-\deg Q)s.
$$

Subtract the right side for each polynomial logarithmic derivative. Its leading numerator coefficient cancels, leaving a strictly proper fraction. Mathlib defines the logarithmic derivative of zero to be zero, a case covered separately in the proof. [Rational differentiation](../lean/CasAudit/Liouville/DeriveRatFunc.lean) · [Polynomial-part lemmas](../lean/CasAudit/Liouville/PolynomialPart.lean)

* For a logarithm, $s=0$ and $b=Dz/z$. The polynomial part $P$ of the primitive satisfies $DP\in F$. Formal differentiation with respect to $t$ commutes with $D$, so $D(\partial P/\partial t)=0$. Preservation of constants gives $\partial P/\partial t=c\in F$ with $Dc=0$. Its contribution $cb$ is one additional logarithmic derivative. With an arbitrary primitive generator satisfying only $Dt=b\in F$, this calculation still leaves $cb$. Absorbing that term requires a hypothesis on $b$.
* For an exponential, $b=0$ and $s=Dz$. The coefficient of $t^j$ in $DP$ is $D P_j+jsP_j$. In degree zero the integer multiples of $s$ from the logarithmic derivatives are absorbed by adding a constant multiple of $z$ to the primitive. In degree one the logarithmic derivatives contribute zero. A Liouville representation of $at$ therefore gives $y\in F$ satisfying $Dy+sy=a$. [Transcendental descent and coefficient extraction](../lean/CasAudit/Liouville/Transcendental.lean)

The classical proof treats the finite poles by factoring logarithmic derivatives and comparing pole orders at each irreducible polynomial. Rosenlicht states the elementary-tower theorem on p. 968 and proves the two transcendental steps on pp. 969–970. [Rosenlicht, *Integration in Finite Terms*, 1972](https://doi.org/10.1080/00029890.1972.11993166)

## Finite poles and the original primitive

Fix a monic irreducible $p$. For $p\nmid Dp$, differentiating a pole of order $m>0$ produces a pole of order exactly $m+1$, whereas each logarithmic derivative has pole order at most one. Thus the denominator of the primitive has no such factor. The signed multiplicities of $p$ in the logarithmic arguments also sum to zero when weighted by the coefficients of the representation. The formal proof uses the reduced denominator to express regularity at $p$. [Pole order and residue cancellation](../lean/CasAudit/Liouville/PoleReduction.lean)

In a primitive adjunction, every monic irreducible satisfies $p\nmid Dp$. In an exponential adjunction, a monic polynomial dividing its differential must equal $t^{\deg p}$. Indeed, $p/t^{\deg p}$ has derivative zero and therefore lies in the base. This leaves only $p=t$ as a possible denominator factor, giving a Laurent polynomial. For a base-field integrand, the original rational part has the form $ct+d$ with $Dc=0$ in the primitive case and belongs to the base in the exponential case. [Special irreducibles](../lean/CasAudit/Liouville/Poles.lean) · [Reduction theorems](../lean/CasAudit/Liouville/PoleReduction.lean)

## Constant fields and obstructions

In $k(x)$, logarithmic derivatives have zero polynomial part. Thus no nonzero integer multiple of either $2x$ or $1$ can be a logarithmic derivative. This checks every integer resonance. A constant in the exponential field must then have signed degree zero in $t$. Its leading coefficient is constant, and subtracting that coefficient leaves a strictly proper constant. Any nonzero such remainder would have negative signed degree, contradicting the same degree-zero result. [Constant-field proofs](../lean/CasAudit/Liouville/Constants.lean)

For $e^{x^2}$, the extracted equation is $y'+2xy=1$. Write $y=P/Q$ in lowest terms. Clearing denominators gives $Q\mid P Q'$, hence $Q\mid Q'$. Characteristic zero and monicity force $Q=1$. For nonzero $P$, the coefficient of degree $\deg P+1$ in $P'+2xP$ is twice its leading coefficient. The right side has zero coefficient there, and $P=0$ fails as well.

For $e^x/x$, the equation is $y'+y=1/x$. Clearing denominators gives $Q(0)=0$ and $xQ'=Qg$ for a polynomial $g$. Cancelling $Q$ gives $x(P'+P)-Pg=Q$. Coprimality implies $P(0)\ne0$, so $g(0)=0$. Cancelling $x$ now gives $Q\mid Q'$, which forces $Q=1$ and contradicts $Q(0)=0$. [Both rational obstructions](../lean/CasAudit/Liouville/Risch.lean)

## Live CAS comparison

The following calls were run on 2026-11-28. SymPy's Risch routine returned objects of class `NonElementaryIntegral`. FriCAS expressed both primitives using special functions.

| Input | SymPy 1.14.0, `risch_integrate(f, x)` | FriCAS 1.4.0, `integrate(f,x)` |
| --- | --- | --- |
| $e^{x^2}$ | `Integral(exp(x**2), x)` | `erfi(x)*sqrt(%pi)/2` |
| $e^x/x$ | `Integral(exp(x)/x, x)` | `Ei(x)` |

To reproduce the SymPy values and their runtime types, run

```python
from sympy import Symbol, exp
from sympy.integrals.risch import risch_integrate

x = Symbol("x")
for f in (exp(x**2), exp(x)/x):
    answer = risch_integrate(f, x)
    print(type(answer).__name__, answer)
```

The FriCAS inputs are

```text
)version
integrate(exp(x^2),x)
integrate(exp(x)/x,x)
```

The two explicit proof objects cover these inputs. Entry 40's broader goal of a general certifying integration algorithm remains open.
