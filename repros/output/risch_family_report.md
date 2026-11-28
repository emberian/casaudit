Instances: 120; certified elementary: 50; certified non-elementary: 70.

| System | elementary: closed elementary form | special functions | unevaluated | failed | non-elementary: unevaluated | special functions | elementary form | failed | derivative mismatch |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| sympy | 50 | 0 | 0 | 0 | 32 | 23 | 0 | 15 | 0 |
| maxima | 37 | 10 | 3 | 0 | 48 | 22 | 0 | 0 | 4 |
| fricas | 50 | 0 | 0 | 0 | 29 | 41 | 0 | 0 | 0 |
| sage | 42 | 8 | 0 | 0 | 38 | 24 | 0 | 8 | 0 |

SymPy `risch_integrate` returned `NonElementaryIntegral` on 64 of the 70 certified non-elementary integrands and on 0 of the 50 certified elementary ones.

### Closed forms whose derivative differs from the integrand (4)

| Instance | Integrand | System | Answer | Certified primitive |
|---|---|---|---|---|
| `fam_042` | `(-x**2 + x - 1)*exp(x**3)/x` | maxima | `[gamma_incomplete(2/3,-x^3)/3+gamma_incomplete(1/3,-x^3)/3+gamma_incomplete(0,-x^3)/3]` MISMATCH (relative defect 2.0) | `None` |
| `fam_072` | `(2*x - 1)*exp(2*x**3)` | maxima | `[-((2^(1/3)*gamma_incomplete(2/3,-(2*x^3)))/3)-gamma_incomplete(1/3,-(2*x^3))/(3*2^(1/3))]` MISMATCH (relative defect 2.44) | `None` |
| `fam_094` | `(3*x**3 + 1)*exp(x**3) + (-6*x**4 + 6*x**2 - x - 3)*exp(-2*x**3)/(x**3 - 3*x**2 + 3*x - 1)` | maxima | `[(%e^-(2*x^3)*(x+1))/(x^2-2*x+1)-gamma_incomplete(4/3,-x^3)+gamma_incomplete(1/3,-x^3)/3]` MISMATCH (relative defect 1.84) | `x*exp(x**3) + (x + 1)*exp(-2*x**3)/(x**2 - 2*x + 1)` |
| `fam_103` | `(18*x**4 + 6*x)*exp(2*x**3)` | maxima | `[(3*gamma_incomplete(5/3,-(2*x^3)))/2^(2/3)-2^(1/3)*gamma_incomplete(2/3,-(2*x^3))]` MISMATCH (relative defect 1.73) | `3*x**2*exp(2*x**3)` |

### Elementary form returned for a certified non-elementary integrand (0)

### Elementary primitive exists, system left an integral or failed (3)

| Instance | Integrand | System | Answer | Certified primitive |
|---|---|---|---|---|
| `fam_004` | `(-24*x**3 - 28*x**2 - 8*x - 4)*exp(-2*x**2 - 2*x)/x**2` | maxima | `[-'integrate((%e^(-(2*x^2)-2*x)*(24*x^3+8*x+4))/x^2,x)-7*sqrt(2)*sqrt(%e)*sqrt(%pi)*erf(sqrt(2)*x+1/sqrt(2))]`  | `(6*x + 4)*exp(-2*x**2 - 2*x)/x` |
| `fam_007` | `(-12*x**2 - 20*x - 7)*exp(-4*x)/(x**2 + 2*x + 1)` | maxima | `[-'integrate((%e^-(4*x)*(x+5))/(x^3+3*x^2+3*x+1),x)+(7*%e^4*expintegral_e(2,4*(x+1)))/(x+1)+(%e^-(4*x)*(3*x^2+5*x))/(x^2+2*x+1)]`  | `(3*x + 2)*exp(-4*x)/(x + 1)` |
| `fam_119` | `(-x**5 + 3*x**4 - 3*x**3 + 3*x**2 - 4*x - 2)*exp(x)/(x**3 - 3*x**2 + 3*x - 1)` | maxima | `['integrate((%e^x*(4*x-10))/(x^4-4*x^3+6*x^2-4*x+1),x)-(%e^x*(x^5-5*x^4+11*x^3-15*x^2+10*x))/(x^3-3*x^2+3*x-1)+(2*%e*expintegral_e(3,1-x))/(x-1)^2]`  | `(-x**4 + 4*x**3 - 7*x**2 + 8*x - 2)*exp(x)/(x**2 - 2*x + 1)` |

### Elementary primitive exists, system answered with special functions (18)

| Instance | Integrand | System | Answer | Certified primitive |
|---|---|---|---|---|
| `fam_037` | `(-12*x**3 + 12*x**2 + 2)*exp(-3*x**2)/x**2` | maxima | `[2*sqrt(3)*sqrt(%pi)*erf(sqrt(3)*x)-(sqrt(3)*gamma_incomplete(-(1/2),3*x^2)*abs(x))/x+2*%e^-(3*x^2)]` ok | `(2*x - 2)*exp(-3*x**2)/x` |
| `fam_037` | `(-12*x**3 + 12*x**2 + 2)*exp(-3*x**2)/x**2` | sage | `2*sqrt(3)*sqrt(pi)*erf(sqrt(3)*x) - sqrt(3)*sqrt(x^2)*gamma(-1/2, 3*x^2)/x + 2*e^(-3*x^2)` ok | `(2*x - 2)*exp(-3*x**2)/x` |
| `fam_064` | `(-3*x**3 + 3*x**2)*exp(-3*x) + (-2*x**2 + 2*x + 1)*exp(-2*x)/x**2` | maxima | `[%e^-(3*x)*x^3-2*gamma_incomplete(0,2*x)-2*gamma_incomplete(-1,2*x)+%e^-(2*x)]` ok | `x**3*exp(-3*x) + (x - 1)*exp(-2*x)/x` |
| `fam_064` | `(-3*x**3 + 3*x**2)*exp(-3*x) + (-2*x**2 + 2*x + 1)*exp(-2*x)/x**2` | sage | `x^3*e^(-3*x) + 2*Ei(-2*x) + e^(-2*x) - 2*gamma(-1, 2*x)` ok | `x**3*exp(-3*x) + (x - 1)*exp(-2*x)/x` |
| `fam_067` | `(8*x**2 - 4*x - 2)*exp(2*x**2 + 2*x) + (-12*x**5 + 6*x**4 - 18*x**3 + 3*x**2 - 6*x - 9)*exp(-2*x**2 - 2*x)/(x**4 + 2*x**2 + 1)` | maxima | `[(%i*sqrt(%pi)*erf(sqrt(2)*%i*x+%i/sqrt(2)))/(sqrt(2)*sqrt(%e))+(sqrt(2)*((%i*gamma_incomplete(1/2,-((4*x+2)^2/8))*(4*x+2))/(2*abs(4*x+2))-gamma_incomplete(1...` ok | `(2*x - 2)*exp(2*x**2 + 2*x) + (3*x**2 - 3*x + 3)*exp(-2*x**2 - 2*x)/(x**2 + 1)` |
| `fam_067` | `(8*x**2 - 4*x - 2)*exp(2*x**2 + 2*x) + (-12*x**5 + 6*x**4 - 18*x**3 + 3*x**2 - 6*x - 9)*exp(-2*x**2 - 2*x)/(x**4 + 2*x**2 + 1)` | sage | `1/2*I*sqrt(2)*sqrt(pi)*erf(I*sqrt(2)*x + 1/2*I*sqrt(2))*e^(-1/2) + 1/2*sqrt(2)*(sqrt(pi)*(2*x + 1)*(erf(sqrt(1/2)*sqrt(-(2*x + 1)^2)) - 1)/sqrt(-(2*x + 1)^2)...` ok | `(2*x - 2)*exp(2*x**2 + 2*x) + (3*x**2 - 3*x + 3)*exp(-2*x**2 - 2*x)/(x**2 + 1)` |
| `fam_070` | `(-6*x - 3)*exp(-2*x)/x**2 + (-3*x**3 - 3*x - 2)*exp(-3*x)/x**3` | maxima | `[(%e^-(3*x)*(x^2+1))/x^2+6*gamma_incomplete(0,2*x)+6*gamma_incomplete(-1,2*x)]` ok | `3*exp(-2*x)/x + (x**2 + 1)*exp(-3*x)/x**2` |
| `fam_070` | `(-6*x - 3)*exp(-2*x)/x**2 + (-3*x**3 - 3*x - 2)*exp(-3*x)/x**3` | sage | `(x^2 + 1)*e^(-3*x)/x^2 - 6*Ei(-2*x) + 6*gamma(-1, 2*x)` ok | `3*exp(-2*x)/x + (x**2 + 1)*exp(-3*x)/x**2` |
| `fam_076` | `(x**4 + 3*x**2)*exp(x**2/2) + (4*x**2 + 4*x + 2)*exp(x**2)` | maxima | `[4*((%i*sqrt(%pi)*erf(%i*x))/4+(%e^x^2*x)/2)-%i*sqrt(%pi)*erf(%i*x)+%e^(x^2/2)*x^3+2*%e^x^2]` ok | `x**3*exp(x**2/2) + (2*x + 2)*exp(x**2)` |
| `fam_079` | `(-2*x**2 - 2*x - 1)*exp(x**2)` | maxima | `[-(2*((%i*sqrt(%pi)*erf(%i*x))/4+(%e^x^2*x)/2))+(%i*sqrt(%pi)*erf(%i*x))/2-%e^x^2]` ok | `(-x - 1)*exp(x**2)` |
| `fam_085` | `(54*x**2 + 63*x + 27)*exp(3*x**2 + 3*x)` | maxima | `[-((3^(5/2)*%e^-(3/4)*%i*sqrt(%pi)*erf(sqrt(3)*%i*x+(sqrt(3)*%i)/2))/2)-3^(5/2)*%e^-(3/4)*((%i*gamma_incomplete(3/2,-((6*x+3)^2/12))*(6*x+3))/(3*abs(6*x+3))-...` ok | `(9*x + 6)*exp(3*x**2 + 3*x)` |
| `fam_085` | `(54*x**2 + 63*x + 27)*exp(3*x**2 + 3*x)` | sage | `-9/2*I*sqrt(3)*sqrt(pi)*erf(I*sqrt(3)*x + 1/2*I*sqrt(3))*e^(-3/4) - 3/4*sqrt(3)*(4*(2*x + 1)^3*gamma(3/2, -3/4*(2*x + 1)^2)/(-(2*x + 1)^2)^(3/2) - 3*sqrt(pi)...` ok | `(9*x + 6)*exp(3*x**2 + 3*x)` |
| `fam_094` | `(3*x**3 + 1)*exp(x**3) + (-6*x**4 + 6*x**2 - x - 3)*exp(-2*x**3)/(x**3 - 3*x**2 + 3*x - 1)` | maxima | `[(%e^-(2*x^3)*(x+1))/(x^2-2*x+1)-gamma_incomplete(4/3,-x^3)+gamma_incomplete(1/3,-x^3)/3]` MISMATCH (relative defect 1.84) | `x*exp(x**3) + (x + 1)*exp(-2*x**3)/(x**2 - 2*x + 1)` |
| `fam_094` | `(3*x**3 + 1)*exp(x**3) + (-6*x**4 + 6*x**2 - x - 3)*exp(-2*x**3)/(x**3 - 3*x**2 + 3*x - 1)` | sage | `-x^4*gamma(4/3, -x^3)/(-x^3)^(4/3) - 1/3*x*gamma(1/3, -x^3)/(-x^3)^(1/3) + (x + 1)*e^(-2*x^3)/(x^2 - 2*x + 1)` ok | `x*exp(x**3) + (x + 1)*exp(-2*x**3)/(x**2 - 2*x + 1)` |
| `fam_103` | `(18*x**4 + 6*x)*exp(2*x**3)` | maxima | `[(3*gamma_incomplete(5/3,-(2*x^3)))/2^(2/3)-2^(1/3)*gamma_incomplete(2/3,-(2*x^3))]` MISMATCH (relative defect 1.73) | `3*x**2*exp(2*x**3)` |
| `fam_103` | `(18*x**4 + 6*x)*exp(2*x**3)` | sage | `-3/2*2^(1/3)*x^5*gamma(5/3, -2*x^3)/(-x^3)^(5/3) - 2^(1/3)*x^2*gamma(2/3, -2*x^3)/(-x^3)^(2/3)` ok | `3*x**2*exp(2*x**3)` |
| `fam_106` | `(-4*x**2 - 6*x - 1)*exp(-2*x**2 - 2*x)` | maxima | `[-((sqrt(%e)*sqrt(%pi)*erf(sqrt(2)*x+1/sqrt(2)))/2^(3/2))-sqrt(2)*sqrt(%e)*%i*(-((%i*gamma_incomplete(3/2,(-(4*x)-2)^2/8)*(-(4*x)-2)^3)/(2*(4*x+2)^2*abs(4*x+...` ok | `(x + 1)*exp(-2*x**2 - 2*x)` |
| `fam_106` | `(-4*x**2 - 6*x - 1)*exp(-2*x**2 - 2*x)` | sage | `-1/4*sqrt(2)*sqrt(pi)*erf(sqrt(2)*x + 1/2*sqrt(2))*e^(1/2) + 1/4*I*sqrt(2)*(-2*I*(2*x + 1)^3*gamma(3/2, 1/2*(2*x + 1)^2)/((2*x + 1)^2)^(3/2) + I*sqrt(pi)*(2*...` ok | `(x + 1)*exp(-2*x**2 - 2*x)` |

Closed forms whose derivative could not be evaluated by the checker: 8.
