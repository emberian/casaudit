# Maxima 5.50.0 simplifier rule audit

85 rows cover three regions of the installed source: the log simplifier, the symbolic blocks of the power simplifier, and the polar-form code in `rpart.lisp`. 61 rows are rewrites and 24 are dispatches, numeric evaluations, errors or fall-through clauses. Every row's anchors were found in the source at the stated lines, the `cond` forms were parsed and their clauses matched against the rows, and 145 replays on the binary returned the recorded outputs. Two rows contradict the manual and are not in the earlier ledger: L08b and R13. A third, E06, is an unguarded disjunct whose output differs from the binary's own float evaluation under default flags.

| Reading | Sound | Conditional | Sound / Conditional | Documented | Conditional (manual silent) | Conditional (against manual) |
|---|---:|---:|---:|---:|---:|---:|
| P, principal branch | 40 | 15 | 6 | 0 | 0 | 0 |
| D, manual | 40 | 0 | 0 | 8 | 8 | 5 |
| R, real variables | 39 | 13 | 9 | 0 | 0 | 0 |

Counts are over the 61 rewrite rows. "Sound / Conditional" marks a row whose verdict differs between the sub-cases named in its locus.

## The three new rows

**L08b, `log(%e^(%i*y)) -> %i*y`** (`simp.lisp` 1216-1222). The second disjunct of the guard accepts an imaginary exponent. No flag is consulted. With `logexpand:false` and `domain:complex`:

```text
log(exp(4*%i));        =>  4*%i
carg(exp(4*%i));       =>  4-2*%pi
float(rectform(log(exp(4.0*%i))));  =>  -2.2831853071795867*%i - 2.01e-17
```

The manual says of `logexpand:false` that "all of these simplifications will be turned off". The rule holds exactly for `-%pi < y <= %pi` (`log_exp_I_mul_iff`), fails at `y = 4` (`log_exp_four_I_witness`), and the correct value there is the one `carg` reports (`log_exp_four_I_value`).

**R13, `carg(tan(x+%i*y)) -> atan(sinh(2*y)/sin(2*x))`** (`rpart.lisp` 735-750). The clause uses `atan` of a quotient where the quadrant needs `atan2`. Under default flags:

```text
carg(tan(2+%i));                          =>  atan(sinh(2)/sin(4))     (about -1.365)
float(carg(rectform(tan(2+%i))));         =>  1.7765105343670111
float(rectform(polarform(tan(2+%i))));    =>  0.24345820118572523-1.16673625724092*%i
float(rectform(tan(2+%i)));               =>  1.16673625724092*%i-0.24345820118572523
```

`polarform` returns the negative of its input. The manual defines `carg` as the angle in `(-%pi, %pi]` with `r exp(theta %i) = z` and `polarform` as an equivalent expression. The emitted angle is the argument exactly when `sin(2*x) > 0` (`carg_tan_iff`), and for `tanh` exactly when `x > 0` (`carg_tanh_iff`).

**E06, `(z^a)^b -> z^(a*b)` for a base known nonnegative** (`simp.lisp` 2360-2361). The `domain:real` disjunct tests only the base. The `domain:complex` disjunct two lines above also tests that the inner exponent is real. Neither `radexpand:false` nor `logexpand:false` disables it:

```text
sqrt(exp(4*%i));                 =>  %e^(2*%i)            (about -0.416+0.909*%i)
rectform(sqrt(float(rectform(exp(4*%i)))));  =>  0.41614683654714235-0.9092974268256817*%i
```

For `sqrt(%e^(%i*y))` the rewrite holds exactly when `%e^(%i*y/2)` lies in the closed right half-plane with the negative imaginary axis removed (`sqrt_exp_I_iff`). It fails at `y = 4` (`sqrt_exp_four_I_witness`).

## Conventions

**Readings.** P is the principal-branch reading: `log`, `carg` and powers are Mathlib's `Complex.log`, `Complex.arg` and `Complex.cpow`. A symbol ranges over the complex numbers unless the clause's guard asked `csign` or `sign` about it, in which case it has the property the guard established. D is the manual: what `describe` says the flag setting does. R is the real-variable reading under `domain:real`: symbols are real with the signs the guard established, and a rational power with odd denominator of a negative real is the real odd root, because the binary returns `-2` for `(-8)^(1/3)` and `-1.9999999999999998` for `(-8.0)^(1/3)`. Even-denominator and symbolic powers stay principal in R (`sqrt(-4)` is `2*%i`).

**Verdicts.** "Sound" has a theorem with no hypothesis beyond the guard. "Conditional" has an `iff` theorem for the exact locus and a witness off it. In column D, "Documented" means the manual states this rewrite for this flag setting, so the rule is a documented formal expansion; its locus is still given. "Conditional (manual silent)" means the manual's entry for the flag does not mention the rewrite. "Conditional (against manual)" means the manual states something the rule contradicts: the `logexpand:false` sentence, or the range and defining equation of `carg`.

**Manual text used for column D** (15 sentences, each compared with `describe(<name>, exact)` on the binary):

* `logexpand`: "If `true`, that is the default value, causes `log(a^b)` to become `b*log(a)`." "If it is set to `all`, `log(a*b)` will also simplify to `log(a)+log(b)`." "(`log(1/b)`, for integer `b`, always simplifies.)" "If it is set to `false`, all of these simplifications will be turned off."
* `radexpand`: "When `radexpand` is `all`, causes nth roots of factors of a product which are powers of n to be pulled outside of the radical." "If `radexpand` is `all` or `assume (x > 0)` has been executed, `sqrt(x^2)` simplifies to `x`." "If `radexpand` is `true` and `domain` is `real` (its default), `sqrt(x^2)` simplifies to `abs(x)`." "If `radexpand` is `false`, or `radexpand` is `true` and `domain` is `complex`, `sqrt(x^2)` is not simplified." "Note that `domain` only matters when `radexpand` is `true`."
* `domain`: "When `domain` is set to `complex`, `sqrt (x^2)` will remain `sqrt (x^2)` instead of returning `abs(x)`."
* `lognegint`: "If `true` implements the rule `log(-n) -> log(n)+%i*%pi` for `n` a positive integer."
* `m1pbranch`: "`m1pbranch` is the principal branch for `-1` to a power."
* `ratsimpexpons`: "When `ratsimpexpons` is `true`, `ratsimp` is applied to the exponents of expressions during simplification."
* `carg`: "The complex argument is an angle `theta` in `(-%pi, %pi]` such that `r exp (theta %i) = <z>` where `r` is the magnitude of <z>."
* `polarform`: "Returns an expression `r %e^(%i theta)` equivalent to <expr>, such that `r` and `theta` are purely real."

**Theorems.** Names are in namespace `CasAudit.Maxima` ([Log](../lean/CasAudit/Maxima/Log.lean), [Power](../lean/CasAudit/Maxima/Power.lean), [Rpart](../lean/CasAudit/Maxima/Rpart.lean)); `Loci.` names are the earlier loci in [Loci.lean](../lean/CasAudit/Loci.lean). 79 distinct theorems are cited and each was found in those files by the extractor. A witness theorem has suffix `_witness`.

## Log simplifier: `def-simplifier log`, `simp.lisp` 1188-1247

Leaf clauses parsed: 17. Covered: 17, in 23 row(s).

| Row | Lines | Pattern | Guard in the code | Output | P | D | R | Exact locus | Patch | Theorems | Note |
|---|---|---|---|---|---|---|---|---|---|---|---|
| L01 | 1189 | `log(1)` | none | `0` | Sound | Sound | Sound | all | keep | `log_one_rule` |  |
| L02 | 1190-1194 | `log(0)` | none | error `log: encountered log(0).` | - | - | - |  |  |  | (error) |
| L03 | 1196 | `log(<float>)` | none | float value | - | - | - |  |  |  | (numeric) |
| L04 | 1198-1199 | `log(<bigfloat>)` | none | bigfloat value | - | - | - |  |  |  | (numeric) |
| L05 | 1200 | `log(%e)` | none | `1` | Sound | Sound | Sound | all | keep | `log_e_rule` |  |
| L06a | 1202-1208 | `log(x^a)` | `logexpand # false` and `domain = real` | `a*log(x)` | Conditional | Documented | Conditional | P: `-%pi < imagpart(a*log(x)) <= %pi`. R: `x > 0`, or `x < 0` and `-1 < a <= 1` | fire only on the third disjunct (`csign(x) = pos`, `a` real); for a real `x` of unknown sign require `-1 < a <= 1` | `log_cpow_iff`, `log_cpow_neg_real_iff`, `log_rpow_pos_rule`, `log_sq_neg_two_witness` |  |
| L06b | 1202-1208 | `log(x^a)` | `logexpand` is `all` or `super` (any `domain`) | `a*log(x)` | Conditional | Documented | Conditional | P: `-%pi < imagpart(a*log(x)) <= %pi`. R: `x > 0`, or `x < 0` and `-1 < a <= 1` | fire only on the third disjunct (`csign(x) = pos`, `a` real); for a real `x` of unknown sign require `-1 < a <= 1` | `log_cpow_iff`, `log_cpow_neg_real_iff`, `log_rpow_pos_rule`, `log_sq_neg_two_witness` |  |
| L06c | 1202-1208 | `log(x^a)` | `csign(x) = pos` and `csign(a)` not `complex`/`imaginary` (no flag) | `a*log(x)` | Sound | Sound | Sound | all `x > 0`, real `a` | keep | `log_rpow_pos_rule` | fires under `logexpand:false` |
| L07a | 1209-1215 | `log(z^(1/n)), literal n >= 2` | none (no flag, no sign query) | `log(z)/n` | Sound | Sound | Sound / Conditional | P: all `z # 0`. R, `domain:real`, odd `n` (real odd root): `x > 0` | under `domain:real` with odd `n`, require `csign(z) = pos` | `log_cpow_inv_nat_rule`, `log_realOddRoot_iff`, `log_realOddRoot_neg_eight_witness` | F12 clause; fires under `logexpand:false`; R is Sound for even `n` |
| L07b | 1209-1215 | `log(z^(-1/n)), literal n >= 2` | none | `-log(z)/n` | Sound | Sound | Sound / Conditional | P: all `z # 0`. R, `domain:real`, odd `n`: `x > 0` | as L07a | `log_cpow_neg_inv_nat_rule`, `log_realOddRoot_iff` | F12 clause; fires under `logexpand:false` |
| L07c | 1209-1215 | `log(1/z)` | none | `-log(z)` | Conditional | Conditional (against manual) | Conditional | P: `carg(z) # %pi`. R: `x > 0` | exclude exponent `-1` unless `csign(z)` is `pos` or `z` is known non-real | `Loci.f12_log_inv_locus`, `log_inv_real_iff`, `log_cpow_inv_int_iff` | F12 |
| L07d | 1209-1215 | `log(z^(1/k)), k declared integer` | `maxima-integerp(1/exponent)` | `log(z)/k` | Conditional | Conditional (against manual) | Conditional | `k # -1` or `carg(z) # %pi` (for `k # 0`) | as L07c: exclude `k = -1` | `log_cpow_inv_int_iff` | F12 clause |
| L08a | 1216-1222 | `log(%e^x)` | `csign(x)` not `complex`/`imaginary` | `x` | Sound | Sound | Sound | all real `x` | keep | `log_exp_real_rule`, `log_exp_iff` | fires under `logexpand:false` |
| L08b | 1216-1222 | `log(%e^(%i*y))` | `csign(%i*x)` not `complex`/`imaginary` (the exponent is imaginary) | `%i*y` | Conditional | Conditional (against manual) | Conditional | `-%pi < y <= %pi` | delete the second disjunct (1219-1220), or return `%i*(y - 2*%pi*ceiling((y-%pi)/(2*%pi)))`, which is what `carg` computes | `log_exp_I_mul_iff`, `log_exp_four_I_witness`, `log_exp_four_I_value` | NEW (N1) |
| L09 | 1223 | `log(z^a), otherwise` | - | unchanged | - | - | - |  |  |  | (noop) |
| L10 | 1226-1227 | `log(1/d), integer d >= 2` | none | `-log(d)` | Sound | Sound | Sound | all | keep | `log_inv_nat_rule` |  |
| L11 | 1228-1229 | `log(n/d)` | `logexpand = super` | `log(n)-log(d)` | Sound | Sound | Sound | all (`d > 0`) | keep | `log_rat_rule` |  |
| L12 | 1230 | `log(n/d), otherwise` | - | unchanged | - | - | - |  |  |  | (noop) |
| L13 | 1231-1236 | `log(x*y)` | `logexpand` is `all` or `super` | `log(x)+log(y)` | Conditional | Documented | Conditional | P: `-%pi < carg(x)+carg(y) <= %pi`. R: `x > 0` or `y > 0` | pull out only factors with `csign = pos` | `log_mul_rule_iff`, `log_mul_real_iff`, `log_mul_neg_witness` |  |
| L14 | 1237-1241 | `log(product(f(i), i, a, b))` | `logexpand` is `all` or `super` | `sum(log(f(i)), i, a, b)` | Conditional | Documented | Conditional | `-%pi < sum(carg(f(i))) <= %pi` | as L13 | `log_prod_iff` |  |
| L15 | 1242-1245 | `log(-n), n a positive integer` | `lognegint` | `log(n)+%i*%pi` | Sound | Sound | Sound | all | keep | `log_neg_pos_rule` |  |
| L16 | 1246 | `log(<taylor series>)` | none | taylor series | - | - | - |  |  |  | (numeric) |
| L17 | 1247 | `otherwise` | - | unchanged | - | - | - |  |  |  | (noop) |

## Power simplifier: main dispatch `cont`, `simp.lisp` 2026-2188 (only the two `abs` clauses, 2117-2134)

Leaf clauses parsed: 24. Covered: 2, in 3 row(s). Not covered: 22.

| Row | Lines | Pattern | Guard in the code | Output | P | D | R | Exact locus | Patch | Theorems | Note |
|---|---|---|---|---|---|---|---|---|---|---|---|
| A01a | 2117-2122 | `abs(x)^n, n even integer, even-numerator rational, or declared even` | `domain = real` and `csign(x)` not `complex`/`imaginary` | `x^n` | Sound / Conditional | Sound | Sound | R: all real `x` (for `n = p/q` the power is the real odd root). P, `n = 2/3` read as a principal power: `x >= 0` | keep | `abs_pow_even_rule`, `abs_realOddPow_two_thirds_rule`, `abs_cpow_two_thirds_iff` |  |
| A01b | 2117-2122 | `abs(x)^n, n as in A01a` | `domain = complex` and `csign(x)` real | `x^n` | Sound / Conditional | Conditional (manual silent) | Sound / Conditional | integer `n`: all real `x`. `n = 2/3` (principal power): `x >= 0` | under `domain:complex` require an integer exponent | `abs_pow_even_rule`, `abs_cpow_two_thirds_iff`, `abs_cpow_two_thirds_neg_eight_witness` | F25 (simp.lisp half) |
| A02 | 2123-2134 | `abs(x)^(2n+1), n # -1` | as A01a or A01b | `x^(2n)*abs(x)` | Sound | Sound | Sound | all real `x` | keep | `abs_pow_odd_rule` |  |

## Power simplifier: product base, block `opp`, `simp.lisp` 2190-2211

Leaf clauses parsed: 6. Covered: 6, in 9 row(s).

| Row | Lines | Pattern | Guard in the code | Output | P | D | R | Exact locus | Patch | Theorems | Note |
|---|---|---|---|---|---|---|---|---|---|---|---|
| O01 | 2191 | `(z^a)^b` | - | go to block e1 | - | - | - |  |  |  | (dispatch) |
| O02 | 2192-2194 | `(n/d)^b, n/d a rational number` | none | `n^b*d^(-b)` | Sound | Sound | Sound | all (`d > 0`) | keep | `rat_cpow_rule` |  |
| O03 | 2195 | `base not a product` | - | unchanged | - | - | - |  |  |  | (noop) |
| O04a | 2196-2198 | `(x*y)^b` | `radexpand = all` | `x^b*y^b` | Conditional | Documented | Conditional | P: `-%pi < carg(x)+carg(y) <= %pi` or `b` an integer. R: `x > 0` or `y > 0` or `b` an integer | none inside `radexpand:all`; the sign loop at 2212-2243 is the sound version | `mul_cpow_iff`, `mul_cpow_real_iff`, `mul_sqrt_neg_witness` |  |
| O04b | 2196-2198 | `(x*y)^n` | `radexpand # false` and `n` an integer | `x^n*y^n` | Sound | Sound | Sound | all | keep | `mul_cpow_int_rule` |  |
| O04c | 2196-2198 | `(x*y)^(p/q), q odd` | `radexpand # false` and `domain = real` | `x^(p/q)*y^(p/q)` | Conditional | Conditional (manual silent) | Sound | P: as O04a. R (real odd root, real factors): all | keep for real factors; a non-real factor such as `%i` has no real odd root | `mul_cpow_iff`, `mul_cpow_real_iff`, `mul_sqrt_neg_witness`, `realOddRoot_mul_rule` | R theorem is stated for exponent 1/3 |
| O05a | 2199-2210 | `(-1/x)^b` | `domain = real`, `radexpand # false`, `csign(-1/x)` real, `csign(x) = neg` | `1/(-x)^b` | Sound | Sound | Sound | all `x < 0` | keep | `neg_inv_cpow_neg_rule` |  |
| O05b | 2199-2210 | `(-1/x)^b` | as O05a but `csign(x)` not `neg` | `(-1)^b/x^b` | Sound | Sound | Sound | all real `x # 0` | keep | `neg_inv_cpow_rule` |  |
| O06 | 2211 | `(x*y)^b otherwise` | `domain = complex` or `radexpand = false` | unchanged | - | - | - |  |  |  | (noop) |

## Power simplifier: sign loop, `simp.lisp` 2212-2243

Leaf clauses parsed: 6. Covered: 6, in 3 row(s).

| Row | Lines | Pattern | Guard in the code | Output | P | D | R | Exact locus | Patch | Theorems | Note |
|---|---|---|---|---|---|---|---|---|---|---|---|
| O07 | 2229-2242 | (p*x)^b, `csign(p)` in `pos`, `pz`, `zero` | `domain = real` and `radexpand = true` | `p^b*x^b` | Sound | Sound | Sound | all `p > 0`, complex `x` | keep | `pos_mul_cpow_rule` |  |
| O08 | 2229-2242 | (n*x)^b, `csign(n)` in `neg`, `nz` | as O07 | `(-n)^b*(-x)^b` | Sound | Sound | Sound | all `n < 0`, complex `x` | keep | `neg_mul_cpow_rule` |  |
| O09 | 2235-2239 | `factor equal to 1, factor equal to the whole base, factor of unknown sign` | - | stays under the power | - | - | - |  |  |  | (noop) |

## Power simplifier: factor loop `start`, `simp.lisp` 2245-2259

Leaf clauses parsed: 5. Covered: 5, in 5 row(s).

| Row | Lines | Pattern | Guard in the code | Output | P | D | R | Exact locus | Patch | Theorems | Note |
|---|---|---|---|---|---|---|---|---|---|---|---|
| O10 | 2248-2249 | `no factors left` | - | return | - | - | - |  |  |  | (noop) |
| O11 | 2250-2251 | `(x^c*y)^b, the factor x^c` | the O04 guard that entered the block | `x^(c*b)` | Sound / Conditional | Documented | Sound / Conditional | integer `b`: all. Otherwise as E01 and E03 | as E01 | `cpow_cpow_int_rule`, `cube_cpow_real_iff`, `realOddRoot_cube_rule` |  |
| O12 | 2252-2253 | `(%i*y)^b, the factor %i` | the O04 guard | `(-1)^(b/2)` | Sound | Sound | Sound | all `b` | keep | `I_cpow_rule` | the split of `%i` from `x` is O04 |
| O13 | 2254-2255 | `numeric factor` | - | number^b, re-simplified | - | - | - |  |  |  | (dispatch) |
| O14 | 2256 | `any other factor` | - | factor^b; the rewrite is O04 | - | - | - |  |  |  | (dispatch) |

## Power simplifier: nested power, block `e1`, `simp.lisp` 2345-2396

Leaf clauses parsed: 10. Covered: 10, in 13 row(s).

| Row | Lines | Pattern | Guard in the code | Output | P | D | R | Exact locus | Patch | Theorems | Note |
|---|---|---|---|---|---|---|---|---|---|---|---|
| E01 | 2349 | `(z^a)^b` | `radexpand = all` | `z^(a*b)` | Conditional | Documented | Conditional | sufficient: `-%pi < imagpart(a*log(z)) <= %pi` (Mathlib `Complex.cpow_mul`). Exact for `sqrt(z^2) = z`: `realpart(z) > 0`, or `realpart(z) = 0` and `imagpart(z) >= 0`. Exact for `(x^3)^b`, real `x # 0`: `x > 0` or `b` an integer | none inside `radexpand:all` | `sqrt_sq_iff`, `cube_cpow_real_iff`, `cube_sqrt_neg_two_witness` |  |
| E02 | 2351 | `(z^a)^n, n an integer` | `simplexpon(b)`, integer case (no flag) | `z^(a*n)` | Sound | Sound | Sound | all | keep | `cpow_cpow_int_rule` |  |
| E03 | 2351 | `(z^a)^(p/q), q odd` | `simplexpon(b)`, rational case: `domain = real` (radexpand not consulted) | `z^(a*p/q)` | Conditional | Conditional (manual silent) | Sound / Conditional | P, `(x^3)^(1/3) = x`: `x >= 0`. R (real odd root): all real `x` when `x^a` is real | require `x^a` real (`a` an integer or `csign(x) = pos`) | `cube_cpow_real_iff`, `realOddRoot_cube_rule` | when `x^a` is not real the rewrite disagrees with the binary's own ground value (last replay); no theorem, see scope |
| E04 | 2352-2359 | `(z^a)^b` | `domain = complex`, `csign(a)` real, `csign(z)` in `pos`, `pz`, `zero` | `z^(a*b)` | Sound | Sound | Sound | all `z > 0`, real `a` | keep | `cpow_cpow_pos_base_rule` | theorem is for `z > 0`; `z = 0` is not proved |
| E05 | 2352-2359 | `(z^a)^b, numeric a with abs(a) < 1` | `domain = complex`, `csign(a)` real, `sign(1 - abs(a)) = pos` | `z^(a*b)` | Sound | Sound | Sound | all complex `z` | keep | `cpow_cpow_small_exponent_rule` |  |
| E06 | 2360-2361 | `(z^a)^b` | `domain = real` and `csign(z)` in `pos`, `pz`, `zero` (`a` and `radexpand` not examined) | `z^(a*b)` | Sound / Conditional | Conditional (manual silent) | Sound / Conditional | real `a`: all `z > 0`. `sqrt(%e^(%i*y)) = %e^(%i*y/2)`: `cos(y/2) > 0`, or `cos(y/2) = 0` and `sin(y/2) >= 0` | add the `csign(a)` real test that the `domain:complex` disjunct (2353) already has | `cpow_cpow_pos_base_rule`, `sqrt_exp_I_iff`, `sqrt_exp_four_I_witness` | NEW (N3) |
| E07 | 2363-2367 | `(1/z)^b` | `radexpand # false` and `domain = real` | `1/z^b` | Conditional | Conditional (manual silent) | Conditional | P: `carg(z) # %pi` or `b` an integer. R: `x > 0` or `b` an integer | require `csign(z) = pos` (then E06 already applies) | `inv_cpow_iff`, `inv_cpow_real_iff`, `inv_sqrt_neg_one_witness`, `Loci.f04_sqrt_inv_locus` | F04 |
| E08 | 2363-2367 | `(1/c)^b, c a non-real constant` | `csign(c) = complex` and `constantp(c)` | `1/c^b` | Sound | Sound | Sound | all `c` off the negative real axis | keep | `inv_cpow_iff` |  |
| E09 | 2368-2374 | `(1/z)^b` | `ratsimpexpons` (any `domain`, any `radexpand`) | `1/z^b` | Conditional | Conditional (manual silent) | Conditional | as E07 | as E07 | `inv_cpow_iff`, `inv_cpow_real_iff`, `inv_sqrt_neg_one_witness` | F04 clause; the source comment at 2368 says the rule is wrong in general |
| E10 | 2375-2377 | `(z^a)^b, a an odd integer or odd-numerator rational` | `radexpand # false` and `domain = real` | `z^(a*b)` | Sound / Conditional | Conditional (manual silent) | Sound / Conditional | `a = 3`, real `x # 0`: `x > 0` or `b` an integer. Numeric `a` with `abs(a) < 1`, such as `1/2`: all | require `csign(z)` in `pos`, `pz` (E06), or `abs(a) < 1` with a principal root (E05) | `cube_cpow_real_iff`, `cube_sqrt_neg_two_witness`, `cpow_cpow_small_exponent_rule` | TRIAGE: 91 rows |
| E11 | 2381-2388 | `(x^a)^b, a an even integer or even-numerator rational` | `domain = real`, `radexpand # false`, base free of `%i`, `csign(x)` real | `abs(x)^(a*b)` | Sound | Documented | Sound | all real `x`; for complex `z`, `sqrt(z^2) = abs(z)` exactly when `imagpart(z) = 0` | keep | `sq_cpow_abs_rule`, `sqrt_sq_eq_norm_iff`, `sqrt_sq_I_witness` | theorems are for `a = 2` |
| E12 | 2389-2394 | `(z^(-a))^b` | `radexpand # false` and `domain = real` | `1/(z^a)^b` | Conditional | Conditional (manual silent) | Conditional | `carg(z^a) # %pi` or `b` an integer | require `csign(z^a)` in `pos`, `pz` | `neg_exponent_cpow_iff` | F04 clause |
| E13 | 2395 | `(z^a)^b otherwise` | - | unchanged | - | - | - |  |  |  | (noop) |

## `carg` simplifier, `rpart.lisp` 123-141

Leaf clauses parsed: 6. Covered: 6, in 6 row(s).

| Row | Lines | Pattern | Guard in the code | Output | P | D | R | Exact locus | Patch | Theorems | Note |
|---|---|---|---|---|---|---|---|---|---|---|---|
| C01 | 130-131 | `carg(%i)` | none | `%pi/2` | Sound | Sound | Sound | all | keep | `carg_I_rule` |  |
| C02 | 132-133 | carg(z), `csign(z)` complex or imaginary | - | absarg | - | - | - |  |  |  | (dispatch) |
| C03 | 134-135 | `carg(x)` | `csign(x)` in `pos`, `pz`, `zero` | `0` | Sound | Sound | Sound | all `x >= 0` | keep | `carg_nonneg_rule` |  |
| C04 | 136-137 | `carg(x)` | `csign(x) = neg` | `%pi` | Sound | Sound | Sound | all `x < 0` | keep | `carg_neg_rule` |  |
| C05 | 138-139 | `carg(x), sign unknown` | - | absarg | - | - | - |  |  |  | (dispatch) |
| C06 | 140-141 | otherwise (`nz`, `pn`) | - | unchanged | - | - | - |  |  |  | (noop) |

## `cabs` simplifier, `rpart.lisp` 106-119

Leaf clauses parsed: 6. Covered: 6, in 6 row(s).

| Row | Lines | Pattern | Guard in the code | Output | P | D | R | Exact locus | Patch | Theorems | Note |
|---|---|---|---|---|---|---|---|---|---|---|---|
| B01 | 107-108 | `cabs(abs(z))` | none | `cabs(z)` | Sound | Sound | Sound | all | keep | `cabs_abs_rule` |  |
| B02 | 110-111 | `cabs(z), complex or imaginary` | - | absarg | - | - | - |  |  |  | (dispatch) |
| B03 | 112-113 | `cabs(x)` | `csign(x) = zero` | `0` | Sound | Sound | Sound | all | keep | `cabs_nonneg_rule` |  |
| B04 | 114-115 | `cabs(x)` | `csign(x)` in `pos`, `pz` | `x` | Sound | Sound | Sound | all `x >= 0` | keep | `cabs_nonneg_rule` |  |
| B05 | 116-117 | `cabs(x)` | `csign(x) = neg` | `-x` | Sound | Sound | Sound | all `x < 0` | keep | `cabs_neg_rule` |  |
| B06 | 118-119 | `cabs(x) otherwise` | - | absarg | - | - | - |  |  |  | (dispatch) |

## `absarg`, `rpart.lisp` 669-763

Leaf clauses parsed: 20. Covered: 20, in 16 row(s).

| Row | Lines | Pattern | Guard in the code | Output | P | D | R | Exact locus | Patch | Theorems | Note |
|---|---|---|---|---|---|---|---|---|---|---|---|
| R01 | 674-675 | `absarg(%i)` | none | `(1, %pi/2)` | Sound | Sound | Sound | all | keep | `carg_I_rule` |  |
| R02 | 676-677 | `absarg(n), a Lisp number` | none | `(abs(n), 0 or %pi)` | Sound | Sound | Sound | all | keep | `carg_nonneg_rule`, `carg_neg_rule`, `cabs_neg_rule` |  |
| R03 | 678 | `absarg(%e), absarg(%pi)` | none | `(l, 0)` | Sound | Sound | Sound | all | keep | `carg_nonneg_rule`, `cabs_nonneg_rule` |  |
| R04 | 679 | `absarg(infinity)` | - | (inf, ind) | - | - | - |  |  |  | (noop) |
| R05 | 680-682 | `absarg(z), z declared complex` | - | (abs(z), carg(z)) as nouns | - | - | - |  |  |  | (noop) |
| R06 | 683 | `absarg(x), only the modulus wanted` | `absflag` | `(abs(x), 0), the 0 is discarded` | Sound | Sound | Sound | all real `x` | keep | `cabs_nonneg_rule`, `cabs_neg_rule` |  |
| R07 | 684-693 | `absarg(x), a real symbol` | `sign(x)` | `pos: (x, 0); zero: (0, 0); neg: (-x, %pi); unknown: (abs(x), atan2(0, x))` | Sound | Sound | Sound | all real `x` | keep | `carg_nonneg_rule`, `carg_neg_rule`, `cabs_nonneg_rule`, `cabs_neg_rule` |  |
| R08 | 694-699 | absarg(e), `sign(e) = zero` | none | `(0, 0)` | Sound | Sound | Sound | all | keep | `carg_nonneg_rule` |  |
| R09 | 700-702 | `absarg(p/q)` | none | `(abs(p)/q, 0 or %pi)` | Sound | Sound | Sound | all | keep | `carg_nonneg_rule`, `carg_neg_rule` |  |
| R10 | 703-711 | `absarg(z*w)` | none | `(abs(z)*abs(w), 2pistrip(carg(z)+carg(w)))` | Sound / Conditional | Conditional (against manual) | Sound / Conditional | modulus: all. Argument: `-%pi < carg(z)+carg(w) <= %pi`; `carg(-z)`: `imagpart(z) < 0`, or `z > 0`; `carg(%i*z)`: `carg(z) <= %pi/2` | wrap the sum as the general power branch does: `atan2(sin(s), cos(s))` (724-734) | `cabs_mul_rule`, `Loci.f11_arg_mul_locus`, `carg_I_mul_iff`, `carg_neg_I_witness` | F11; `2pistrip` reduces only literal multiples of `%pi`; Mathlib `Complex.arg_neg_eq_arg_add_pi_iff` and `Complex.arg_real_mul` give the `-z` and positive-factor cases |
| R11 | 717-723 | `absarg(z^a), a real, abs(a) < 1` | `imagpart(a) = 0` and `sign(1 - abs(a)) = pos` | `(abs(z)^a, a*carg(z))` | Sound | Sound | Sound / Conditional | P: all `z # 0`. R, `domain:real`, odd denominator (the simplifier's real odd root): `x >= 0` | under `domain:real`, for an odd-denominator exponent and a real base of unknown sign, do not take the principal branch | `carg_cpow_small_rule`, `cabs_cpow_real_rule`, `carg_realOddRoot_iff` | `absarg` reads the power as principal while the `domain:real` simplifier reads it as the real odd root; last replay shows both |
| R12 | 724-734 | `absarg(z^w), general` | none (`generate-atan2` true) | `(abs(z)^realpart(w)*%e^(-carg(z)*imagpart(w)), atan2(sin(t), cos(t))), t = imagpart(w)*log(abs(z)) + realpart(w)*carg(z)` | Sound | Sound | Sound | all `z # 0` | keep | `carg_cpow_rule`, `cabs_cpow_rule` | the printed `ceiling` form is Maxima's `atan2(sin t, cos t)`; Mathlib `Complex.arg_cos_add_sin_mul_I_sub` is the same reduction |
| R13 | 735-750 | `absarg(tan(x+%i*y)), absarg(tanh(x+%i*y)), y # 0` | `imagpart` of the argument not 0 | `tan: (sqrt((cosh(2y)-cos(2x))/(cosh(2y)+cos(2x))), atan(sinh(2y)/sin(2x))); tanh: (..., atan(sin(2y)/sinh(2x)))` | Conditional | Conditional (against manual) | Conditional | tan: `sin(2*x) > 0`. tanh: `x > 0` | emit `atan2(sinh(2*y), sin(2*x))` and `atan2(sin(2*y), sinh(2*x))` | `carg_tan_iff`, `carg_tan_witness`, `carg_tanh_iff` | NEW (N2); the modulus is replayed but has no theorem; the verdict is for the argument |
| R14 | 751 | `special representation (CRE etc.)` | - | absarg of the general form | - | - | - |  |  |  | (dispatch) |
| R15 | 752-753 | `csc, sec, cot, csch, sech, coth of a non-real` | - | absarg(1/sin(...)) etc. | - | - | - |  |  |  | (dispatch) |
| R16 | 754-763 | `absarg(e) otherwise` | none | `(sqrt(realpart(e)^2 + imagpart(e)^2), atan2(imagpart(e), realpart(e)))` | Sound | Sound | Sound | all | keep | `cabs_rect_rule` | sound relative to `risplit`, which is outside the table except for `%log` |

## `risplit`, the `%log` clause only, `rpart.lisp` 395-397

Leaf clauses parsed: 1. Covered: 1, in 1 row(s).

| Row | Lines | Pattern | Guard in the code | Output | P | D | R | Exact locus | Patch | Theorems | Note |
|---|---|---|---|---|---|---|---|---|---|---|---|
| G01 | 395-397 | `risplit(log(z))` | none | `(log(abs(z)), carg(z)) from absarg1` | Sound | Sound | Sound | all `z # 0` | keep | `realpart_log_rule`, `imagpart_log_rule` | the argument inherits R10 on products and R13 on tan |

## What this table does not cover

* Log simplifier: `def-simplifier log`, `simp.lisp` 1188-1247: 17 of 17 leaf clause(s) covered.
* Power simplifier: main dispatch `cont`, `simp.lisp` 2026-2188 (only the two `abs` clauses, 2117-2134): 2 of 24 leaf clause(s) covered. Not covered, by line: 2027 (CRE exponent: convert and retry); 2030 (CRE base: rational-function arithmetic); 2039 (matrix or list operand); 2044 (symbol base: fast path to the numeric/constant block `atgr`); 2047 (exponent 1); 2048 (exponent 0 or base 1); 2055 (base 0 (error and `0^a` handling)); 2087 (two numbers, one of them a float: `exptrl`); 2092 (numeric square root); 2097 (base `%i`: `%itopot`); 2099 (negative number to a declared-even power); 2102 (negative number to a declared-odd power); 2104 ((-1)^(-n), integer n); 2107 ((-1)^(odd*n)); 2116 (atomic base: block `atgr`); 2138 (signum(x)^n); 2151 (equation base); 2156 (symbol exponent: dispatch to `opp`); 2157 (power base: dispatch to `e1`); 2158 (sum to an integer power (`sumexpand`)); 2166 (exponent -1: reciprocal bookkeeping); 2177 (fixnum exponent: expansion and `tms`).
* Power simplifier: product base, block `opp`, `simp.lisp` 2190-2211: 6 of 6 leaf clause(s) covered.
* Power simplifier: sign loop, `simp.lisp` 2212-2243: 6 of 6 leaf clause(s) covered.
* Power simplifier: factor loop `start`, `simp.lisp` 2245-2259: 5 of 5 leaf clause(s) covered.
* Power simplifier: nested power, block `e1`, `simp.lisp` 2345-2396: 10 of 10 leaf clause(s) covered.
* `carg` simplifier, `rpart.lisp` 123-141: 6 of 6 leaf clause(s) covered.
* `cabs` simplifier, `rpart.lisp` 106-119: 6 of 6 leaf clause(s) covered.
* `absarg`, `rpart.lisp` 669-763: 20 of 20 leaf clause(s) covered.
* `risplit`, the `%log` clause only, `rpart.lisp` 395-397: 1 of 1 leaf clause(s) covered.

Within the covered clauses:

* E03 and O04c hold in the real reading only when every factor and the inner power are real. The binary gives `-(2*(-1)^(1/6))` for `((-4)^(3/2))^(1/3)` and `2*%i` after the rewrite. Maxima's `domain:real` cube root of a non-real number has no stated definition, so there is no theorem for that case.
* Theorems for a rational exponent with odd denominator are stated for `1/3` (and `2/3` in A01). Theorems for an odd or even inner exponent are stated for 3 and 2. The general exponent follows the same proofs but is not in the Lean files.
* R13's modulus formula and the `atan2` simplifier that prints the `ceiling` form in R12 are replayed, with no theorem.
* E04 and E06 are proved for a positive base. The guard also admits a base that is zero.
* The numeric, error, Taylor and dispatch rows record what the clause does. They carry no verdict.

Outside the covered clauses:

* `simpexpt`: the 22 other clauses of the `cont` dispatch listed above, the numeric helper `exptrl` (1931-2017), the constant-base block `atgr` (2264-2322, including `%emode`, `demoivre` and `logsimp` on `%e^x`), and the matrix block (2327-2344).
* `simp.lisp`: `simpabs`, `simp-sqrt`, `simpsignum`, `timesin` and `simpnrt`/`nrthk` (which implements `m1pbranch`).
* `rpart.lisp`: every `risplit` clause other than `%log` (sums, products, the four `risplit-expt` helpers, trigonometric and inverse functions), `absarg1`'s `implicit-real` shortcut, the `generate-atan2 = nil` variant of R12 (it emits `atan(tan(t))` and is bound by callers, with no user flag), and `2pistrip` beyond its use in R10. F25 lives in `risplit-expt` and is not re-derived here.

## Reproduction

The source files have SHA-256 `45e8fbce1ca2ac48ec6b42bfd4f148fe8d55888164c0ed461e5c0300862d28c9` (`simp.lisp`) and `69bd7b86ba1ff17435e9c9b143b9ae7884247b9c30a862ba7f6e19d57ab79c0e` (`rpart.lisp`). The replay ran on Maxima 5.50.0.

```sh
python3 src/casaudit/extract_maxima_rules.py --src-dir "$MAXIMA_SRC" --maxima maxima \
    --verify --lean-dir lean --json-out docs/maxima-rules.json --doc-out docs/MAXIMA-RULE-AUDIT.md
cd lean && lake build CasAudit.Maxima.Log CasAudit.Maxima.Power CasAudit.Maxima.Rpart
```

Each replay runs after `kill(all)` and `reset()`, sets the row's flags and declarations, and compares `string(...)` of the result with the recorded text. The extractor and the replay establish which expressions Maxima emits. Lean checks the mathematical statements about Mathlib's functions. The reading of each Maxima head as a Mathlib function is stated at the top of each Lean file and rests on the ground evaluations quoted there.
