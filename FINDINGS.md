# Confirmed Wrong Answers (`F01`–`F23`)

Every entry below pairs:
1. A reproducible input and wrong output from a current free computer algebra system (**SymPy 1.14.0**, **SageMath 10.10**, **FriCAS 1.4.0**, **Maxima 5.50.0**, **Giac 2.0.0**) under its documented value-preserving commands and declared assumptions (never `force=True`, `radcan`, `logcontract`, `rootscontract`, `lncollect`, `canonicalize_radical`, or `powexpand`);
2. A 256-bit certified complex ball witness (`python-flint` / `Arb` `acb`, executable via `python3 repros/verify_findings.py`);
3. The upstream CAS source file and line numbers responsible for the bug; and
4. A Lean 4.35.0 + Mathlib `v4.35.0` + `LeanCert` (`leancert.trust = "kernel"`) refutation theorem depending solely on `[propext, Classical.choice, Quot.sound]`, verified at compile time by `lean/CasAudit/Audit.lean`.

---

## Summary Table

| ID | System(s) | Family | Input (under declared assumptions) | CAS Output | Witness | True Value vs. CAS Value | Upstream Root Cause | Lean 4 Theorem |
|---|---|---|---|---|---|---|---|---|
| **F01** | SymPy 1.14.0 | Radical / power | `radsimp((x**(-2))**Rational(3,4))` (`x` real) | `Abs(x)**(3/2)/x**3` | `x = -2` | `+0.353553...` vs `-0.353553...` | `simplify/radsimp.py` power pullout | `f01_sympy_radsimp_even_neg_pow_false` |
| **F02** | SymPy 1.14.0 | Assumptions / `refine` | `refine(sqrt(z**3), Q.real(z))` | `Abs(z)**(3/2)` | `z = -1` | `i` vs `1` | `assumptions/refine.py:149–151` (`refine_Pow`) | `f02_sympy_refine_sqrt_cube_false` |
| **F03** | SageMath 10.10 | Real root + `cpow` | `real_nth_root(exp(x), 3)**(2*pi*I)` (`x` real) | `real_nth_root((e^x)^(2*I*pi), 3)` | `x = 1` | `-1/2 + i*sqrt(3)/2` vs `1` | `sage/functions/other.py:932` (`_power_`) | `f03_sage_real_nth_root_cpow_false` |
| **F04** | Sage 10.10 & Maxima 5.50.0 | Negative-real radical | `sqrt(1/x) - 1/sqrt(x)` (`assume(x < 0)`) | `0` | `x = -1` | `2i` vs `0` | Pynac `SR` & Maxima `simp.lisp` power inversion | `f04_sage_maxima_sqrt_inv_neg_false` |
| **F05** | SageMath 10.10 | Logarithm cut | `(log(x*y) - log(x) - log(y)).simplify_real()` (`x<0, y<0`) | `0` | `x = -2, y = -2` | `-2*pi*i` vs `0` | `simplify_real` `radcan`/Maxima pipeline | `f05_sage_simplify_real_log_prod_neg_false` |
| **F06** | FriCAS 1.4.0 | Radical normalization | `normalize(sqrt((1 - z)^2) / (1 - z))` | `-1` | `z = 0` (`OffBranchCut`) | `+1` vs `-1` | `efstruc.spad` `(1-z)^2 -> (z-1)^2` kernel extraction | `f06_fricas_normalize_sqrt_sq_false` |
| **F07** | FriCAS 1.4.0 & Giac 2.0.0 | Logarithm interior | `normalize(log(z^2)-2*log(z))` / `simplify(ln(z^2)-2*ln(z))` | `0` | `z = -2 + i` (`OffBranchCut`) | `-2*pi*i` vs `0` | `efstruc.spad` / Giac `usual.cc` log-power rule | `f07_fricas_giac_log_sq_interior_false` |
| **F08** | FriCAS 1.4.0 | Inverse hyperbolic | `sinh(acoth(z))` | `-1/sqrt(z^2 - 1)` | `z = 2` (`OffBranchCut`) | `+1/sqrt(3)` vs `-1/sqrt(3)` | `elemntry.spad:516` (`isinh` spurious minus) | `f08_fricas_sinh_acoth_pos_false` |
| **F09** | FriCAS 1.4.0 | Inverse trig | `sin(asec(z))` | `sqrt(z^2 - 1)/z` | `z = -2` | `+sqrt(3)/2` vs `-sqrt(3)/2` | `elemntry.spad:347` (`isin` missing `|z|`) | `f09_fricas_sin_asec_neg_false` |
| **F10** | FriCAS 1.4.0 | Inverse hyperbolic sheet | `sinh(acosh(z))` | `sqrt(z^2 - 1)` | `z = -2 + i` (`OffBranchCut`) | `-1.7989... + 1.1117...i` vs `+1.7989... - 1.1117...i` | `elemntry.spad:514` (`isinh` single-root sheet) | `f10_fricas_sinh_acosh_cut_false` |
| **F11** | Maxima 5.50.0 & Sage 10.10 | Principal argument | `carg(z*w)` / `(arg(z*w)-arg(z)-arg(w)).simplify_full()` | `carg(z) + carg(w)` / `0` | `z = w = -2 + i` (`OffBranchCut`) | `-0.92729...` vs `+5.35589...` | Maxima `rpart.lisp` `carg` additivity | `f11_maxima_sage_carg_mul_false` |
| **F12** | Maxima 5.50.0 & Giac 2.0.0 | Reciprocal logarithm | `log(1/x) + log(x)` (`x < 0`) / `ln(1/x)` (`complex_mode:=1`) | `0` / `-ln(x)` | `x = -2` | `2*pi*i` vs `0` | Maxima `simp.lisp` / Giac `usual.cc:473` | `f12_maxima_giac_log_inv_neg_false` |
| **F13** | Giac 2.0.0 | Trig simplification | `trigsimplify(2*cos(x) + i*sin(x))` | `sqrt(3)*cos(x)` | `x = 0` | `2` vs `sqrt(3)` | `src/subst.cc:2985–3003` (`tcollect` complex `A,B`) | `f13_giac_trigsimplify_complex_coeff_false` |
| **F14** | Giac 2.0.0 | Complex half-angle `sqrt` | `sqrt(1 + cos(z))` (`complex_mode:=1; assume(z,complex)`) | `sqrt(2)*abs(cos(z/2))` | `z = 1 + i` (`OffBranchCut`) | `1.39948... - 0.35330...i` vs `1.44339...` | `src/usual.cc:1369–1373` (`sqrt` real modulus) | `f14_giac_sqrt_one_add_cos_false` |
| **F15** | Giac 2.0.0 | Exponential logarithm | `ln(2^(i*x))` (`complex_mode:=1`) | `i*x*ln(2)` | `x = 6` (`OffBranchCut`) | `(6*ln 2 - 2*pi)i ≈ -2.1243i` vs `+4.1588i` | `src/usual.cc:485–490` (`ln` base-positivity only) | `f15_giac_ln_pos_base_imag_exp_false` |
| **F16** | SymPy 1.14.0 | One-sided limit at cut | `limit(arg(-1 - I*x) - atan(x), x, 0, dir='+')` (`x` real) | `pi` | `x -> 0+` (`x = 1/8`) | `-pi` vs `+pi` | `series/limits.py:285–288` (`set_signs`) | `f16_sympy_limit_arg_below_cut_false` |
| **F17** | Maxima 5.50.0 | Parametric `defint` across `log` cut | `integrate(log(-a + %i*x), x, -1, 1)` (`assume(a > 0)`) | `(%i*log(%i-a)-%i)*a - ... - 2` | `a = 1` | `+0.26394...` vs `-6.01924...` (off by `2*pi`) | `src/defint.lisp:1005–1007` (`discontinuities`) | `f17_maxima_defint_log_cut_false` |
| **F18** | SymPy 1.14.0 | Parametric `integrate` across `sqrt` cut | `integrate(sqrt(-a + I*x), (x, -1, 1))` (`a > 0`) | `2*I*(-a-I)**(3/2)/3 - 2*I*(-a+I)**(3/2)/3` | `a = 1` | `+0.47520...` vs `-0.85812...` (off by `4/3`) | `core/expr.py:998–1014` (`_eval_interval`) | `f18_sympy_defint_sqrt_cut_false` |
| **F19** | SymPy 1.14.0 & Maxima 5.50.0 | Transcendental solver | `solveset(log(z) - 2*pi*I, z, S.Complexes)` / `solve(...)` | `{1}` / `[z = 1]` | `z = 1` | `log(1) = 0 != 2*pi*I` (true set `∅`) | `solvers/solveset.py:550` / `solve.lisp:857` | `f19_sympy_solveset_log_range_false` |
| **F20** | SymPy 1.14.0 | Real fractional-power solver | `solveset(x**Rational(1,3) + 2, x, S.Reals)` | `{-8}` | `x = -8` | `(-8)**(1/3) + 2 = 3 + i*sqrt(3) != 0` | `solvers/solveset.py:284–291` (`_invert_real`) | `f20_sympy_solveset_real_cube_root_false` |
| **F21** | SymPy 1.14.0 | Missing real root | `solveset((x-2)*(sqrt(3+4*I*x)-(2+I)), x, S.Reals)` | `{2}` (drops `1`) | `x = 1` (`OffBranchCut`) | `{1, 2}` vs `{2}` | `solvers/solveset.py:266–281` (`[0,oo)` filter) | `f21_sympy_solveset_missed_real_root_false` |
| **F22** | Maxima 5.50.0, Sage 10.10, SymPy 1.14.0 | Nonlinear ODE IVP (Venselaar) | `y' = 2*y*(x*sqrt(y) - 1), y(0) = 1` (`ode2`+`ic1` / `desolve`) | Maxima and Sage return `1 / (x + 1 - 2*e^x)^2`. SymPy includes this branch at `C1 = -2` in its unrestricted `dsolve` family. Its `checkodesol` rejects that specialization, and `dsolve(..., ics={y(0): 1})` raises `NotImplementedError`. | all `x != 0` (e.g. `x = 1`) | `(1+x)^(-2)` is the unique positive solution on `(-1,∞)`. The CAS branch solves the sign-flipped ODE and fails the original for every `x != 0`. | `ode2.mac:150,339` (`solvebernoulli` + `ic1`) | `f22_maxima_sage_sympy_venselaar_ivp_false` |
| **F23** | SymPy 1.14.0 | Parametric pole integral | `integrate(1 / (x - a)**2, (x, 0, 2))` | `-1/(2 - a) - 1/a` | `a = 1` | `+oo` (`¬IntervalIntegrable`) vs `-2` | Missing interior parameter-pole guard | `f23_sympy_parametric_pole_integral_false` |

---

## Reproducing Locally

1. **Lean 4 kernel verification** (checks `CasAudit.Expr`, all 23 theorems in `BranchCuts.lean` and `CalculusAndSolvers.lean`, the AST-level `RefutesRewriteOffCut` witnesses, and the `Lean.collectAxioms` check in `Audit.lean`):
   ```sh
   cd lean && lake build
   ```
2. **Live CAS + adaptive-precision `Arb` verification** (runs standalone checks against whichever of `sympy`, `sage`, `fricas`, `maxima`, `icas`, and `python-flint` are on `PATH`, or `--require-all` to require every system):
   ```sh
   python3 repros/verify_findings.py --require-all
   ```
