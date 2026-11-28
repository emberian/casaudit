# Branch-cut generator triage

The five saved files contain **284 candidates**. The often-quoted 270 counts just Maxima and FriCAS. The unit is the first flagged witness for a (system, input template, operation) triple. Several operations can receive the same already-simplified input. There are 71 distinct (system, template) pairs.

| Saved file | System in rows | Rows | Distinct templates | Rows in fresh sweep |
|---|---|---:|---:|---:|
| hits_sympy.json | SymPy | 1 | 1 | 1 |
| hits_maxima.json | Maxima | 128 | 32 | 82 |
| hits_fricas.json | FriCAS | 142 | 32 | 142 |
| hits_giac.json | Giac | 0 | 0 | 0 |
| hits_giac_sage.json | SageMath only | 13 | 6 | 13 |
| **Total** | | **284** | **71** | **238** |

The unmodified generator at `d49a644` submitted 154 cases per selected system before backend-specific skips. Every field of each of the 238 surviving rows matched the archive, including the witness and the numeric output. The only removals were 24 Maxima `rootscontract` and 22 `logcontract` rows. The fresh file's SHA-256 was `e27721871be4b2d6b48832b469b0ef8a16f0fbd48d8c381a310bee9d92ef5b34`.

With both environments on the executable search path, these commands reproduce the comparison. The second command accepts the directory containing the five historical files. It checks their digests, reads each candidate, independently encloses both FriCAS expression trees at its recorded witness, and prints every disposition and every changed key. A new or changed result needs its own review.

```sh
PYTHONPATH=src python -m casaudit.gen_branch_cuts --out hits_current.json
PYTHONPATH=src python -m casaudit.triage_hits "$DUMP_DIR" --current hits_current.json --rows
```

## Which runner produced the observations?

The JSON contains operations, expressions, version strings and witnesses. It omits the runner revision, option transcript, interpreter diagnostics and count of successful evaluations. Git history and controlled replays bound what can be recovered.

* At `b646ecc`, Maxima selected `domain:real` for cases without a complex variable, even if a power had odd denominator. It already set `m1pbranch:true`. Giac selected `complex_mode` and `complex_variables` from the variables. The action lists included the two Maxima contractions and Giac's `lncollect`.
* At `f6edb65`, both mode selectors also recognized `_has_odd_rat_pow`. Maxima had a longer output line, and the Python workers acquired per-step time limits. The saved first Sage attempt failed importing `abs` from `sage.all`. The later combined file contains a successful Sage run. A surviving working copy has the corrected import, the odd-power guard, and all three contraction commands. The early Giac printer used `printf`, the later working copy used `print`. Neither file records a successful Giac candidate.
* On the same 154 inputs, enabling the archived Maxima actions and selecting real mode for real-variable odd powers gave **195** rows. All 128 archive keys occurred, but only 127 complete rows matched. The single changed shared row was `pow_int_rat_-1_2_3_r / rectform`. The other 67 keys all involved thirds. For example, the real odd-root value of `(x^3)^(2/3)` at −2 is 4. Comparing that to the complex principal value creates an oracle mismatch. Some extra `rectform` rows even have positive inner base, where the root conventions agree. For example, `(x^2)^(1/3)` at −2 is positive in either convention, yet the real-mode rectangular form has nonzero imaginary part. The 67 cannot all be dismissed on parity alone.
* Replaying the surviving runner with its odd-power guard and archived action list reproduced **all 128 Maxima rows field for field**, keyed by template and operation. Only the outer process timeout was extended to accommodate host contention. The single thirds case also exhibits the expected complex-mode numeric value. This identifies a reproducing configuration, although the JSON does not identify the exact commit that first wrote it. Assigning all the pre-guard rows to that archive would invent candidates. A full run of the first committed runner exceeded its built-in 180-second limit. The 195-row comparison above changed only the mode selector in the surviving runner. At `d49a644`, the action lists drop the three formal contractions and the decimal filter acquires a relative tolerance. The complete-row comparison measures their combined effect here.

## Maxima and the Sage front end

The rows below are disjoint. Attribution follows the first operation that changes the mathematical claim. A contraction run on an input already simplified to zero inherits that earlier result.

| System | Rows | Root cause and disposition |
|---|---:|---|
| Maxima | 91 | Real-domain `radexpand:true` denests reciprocal and odd inner powers. The 12 templates with inner exponent −1 or 3, outer exponent −1/2, 1/2 or 3/4, and real or negative variables account for 84. The other seven are `sqrt_inv_x_neg`. Each occurs under all seven operations. The −2 examples leave real-valued radical semantics. Changing the mode before constructing the input preserves the principal value. See F04 for the scope of the manual's examples. |
| Maxima | 7 | All operations inherit the eager `log_inv_neg` cancellation (F12). Default log expansion is documented. This particular cancellation also survives the documented off switch. |
| Maxima | 13 | Missing reduction to the specified argument range (F11). Seven rows for `arg_prod_zw` already receive zero. Six further `rectform` outputs use an unwrapped sum or difference of arguments inside a log or half-angle. These occur in `exp_log_prod`, `log_prod_zw`, `log_quot_zw`, `sqrt_prod_zw`, `sqrt_quot_zw`, `sqrt_quot_xz_neg`. The printed forms expose exactly where a multiple of 2π matters. |
| Maxima | 1 | `pow_int_rat_-1_2_3_r / rectform` is a separate defect. Under `domain:complex, m1pbranch:true`, let `e:(1/x)^(2/3)`. At −2, rectangular evaluation after substitution is approximately −0.314980 + 0.545562i. Substituting into the symbolic rectangular form gives +0.629961. The latter uses a phase involving `atan2(0,x/sqrt(x^2))` together with the complex denominator `x^(2/3)`. Both routes ran in the same mode. |
| Maxima | 7 | Explicit `logcontract` drives the difference for log square/cube, two log products, log quotient, conjugated log and `atanh_log_quot_r`. Its specified coefficient-to-exponent/product transformation loses branch constants. |
| Maxima | 9 | Explicit `rootscontract` drives the difference for `exp_log_prod`, both square-root products, both quotients, both `sqrt_diff_sq` cases and the two sinh/acosh cases. It combines roots under its documented algebraic rules. |
| SageMath | 4 | `arg_prod_zw` under simplify, full, trig and rectform. The expression is still symbolic in SR and already zero on conversion to Maxima. Same F11 cause. |
| SageMath | 5 | `log_inv_neg` under the same four methods plus `simplify_real`. The ordinary Maxima conversion already returns zero. Same F12 cause. |
| SageMath | 2 | `simplify_real` on `log_prod_xy_neg` and `conj_log_neg`. It advertises log contraction and promises equivalence for real variables. Both examples meet the variable condition and contain complex-valued logs. For the conjugate, the ordinary conversion gives −iπ + log(−x) − log(x), whereas the subsequent contraction gives zero. These expose a contract that needs stronger hypotheses. |
| SageMath | 1 | `sqrt_inv_x_neg / auto`. The Pynac square-root constructor has already denested the reciprocal. Ground arithmetic disagrees (F04). |
| SageMath | 1 | `atanh_log_quot_r / auto`, x = −2. The Sage ground input and symbolic output both evaluate to −πi, while the Arb comparison is zero. Boundary convention, with no evidence of a bad Sage rewrite. |
| SymPy | 1 | `pow_int_rat_-2_3_4_r / radsimp`. At −2 the input is positive and the rationalized output negative, with all denominators nonzero (F01). |

Of the 46 dropped contraction rows, 16 were driven by the explicit contraction and 30 inherited an already changed input. The current 82 Maxima rows still include 65 real-mode denestings. Command filtering alone cannot establish a principal-branch contract. The Sage emitter also prints powers with `^` into plain Python `eval`. Unsupported constructions can raise and be skipped, so 154 submissions do not establish 154 tested Sage expressions.

## FriCAS

In the verbatim batch, an unsuccessful `vv := eval(eo,[...])::Complex(Float)` leaves the old `vv` bound. The separate print then pairs a genuine new symbolic output with an unrelated old number. For example, the `sqrt_fourth_z / normalize` row prints the correct output `z^2` and reports −1 at −2+i, where its exact value is 3−4i. In a standalone control, initializing `vv := 37::Complex(Float)`, then attempting the invalid conversion of a symbolic log, left 37 in `vv`. Unbound `vv` can instead cause the print itself to fail.

I replayed the exact generated FriCAS command stream and matched each printed row and witness to the preceding input, operator and point assignments. All 142 symbolic input and operator assignments succeeded. Only **25** selected point assignments succeeded. Many of the other 117 failed dispatch on an equation list over `Polynomial(Complex(Fraction(Integer)))`. Coercion to `Complex(Float)` can also fail. Moving the sentinel into a differently typed session or shortening the rational literal syntax can change overload resolution. The table uses the original stream for freshness. The interpreter produced 8,848 prompt responses for 8,848 input lines. The parser also reads only the first physical line of a print. Exactly one archived row wrapped, `acosh_log_form_c / auto`. Its imaginary field was recorded as `0.` before the continuation supplied the last zero. The numeric value was unaffected here.

To verify freshness directly, capture stdout from the full FriCAS generator invocation (for example, have the `fricas_bin` launcher passed to `run_fricas_batch` pipe the interpreter's stdout through `tee fricas.stdout`). The following check associates each tagged output with its archived witness, matches both the printed expression and the decimal that the runner actually consumed, and inspects the preceding point-assignment response. A changed or missing row fails the check.

```sh
PYTHONPATH=src python -m casaudit.triage_hits "$DUMP_DIR" --fricas-stdout fricas.stdout
```

| Mathematical disposition of the saved symbolic output at the saved point | Fresh | Stale | Rows |
|---|---:|---:|---:|
| No supported discrepancy after independent evaluation | 0 | 106 | 106 |
| Documented/formal algebraic radical extraction | 5 | 2 | 7 |
| Logarithmic normalization changes an additive period | 6 | 1 | 7 |
| Algebraically permissible acosh sheet | 14 | 0 | 14 |
| Inverse composition chooses a nonprincipal preimage | 0 | 6 | 6 |
| Inverse sine fails its defining identity on every branch | 0 | 2 | 2 |
| **Total** | **25** | **117** | **142** |

The mathematical checks use the printed `InputForm` output, including the complex coefficients, and the generator's input IR. Both were evaluated at the saved rational witness at 256 bits. Overlap supplies no counterexample. Many of the 106 rows simply print the original expression, a correct simplification, or a different expression agreeing at this witness. In particular `sqrt(z^4) → z^2` can fail elsewhere but agrees at −2+i. The 36 separated pairs break down as follows.

* The seven radical rows are `sqrt_inv_x_neg / rootSimp` and `normalize, rootSimp` for each of `sqrt_sq_one_minus_z`, `sqrt_lorentz_neg`, and `sqrt_rat_cancel2_c`. The last two rows for `sqrt_rat_cancel2_c` were stale. Extraction selects compatible algebraic roots. The `rootSimp` specification explicitly describes this transformation.
* The seven log rows come from applying `normalize` to a square, a cube, a reciprocal, two products, a quotient, and `log_exp_2pi_i`. Only the last was stale. A branch-dependent constant survives on principal evaluation.
* Fourteen acosh rows consist of all five operations for each of `cosh_acosh_sinh` and `sinh_acosh_neg`, plus `normalize, complexElementary` on both acosh/log forms. The square root of the polynomial and the product of two principal square roots have the same square. Their signs can differ.
* The other six permissible preimages are `normalize` on `acos_cos_c/r`, `atan_tan_c/r` and `acosh_cosh_c/neg`. Applying the forward function recovers the input to the inverse in each case.
* The two remaining rows are **one newly isolated defect**, `normalize(asin(sin(z))) → -z` on the real and complex templates. Every inverse sine of `sin(z)` must have sine `sin(z)`. At z = 1, FriCAS gives −1 and the forward values differ by 2 sin(1). This argument requires no branch convention. Here even a stale row preserved the evidence needed to recover a genuine bug.

## Giac coverage

Both files advertised as Giac runs contain zero Giac rows. A direct `icas` session gave zero for `simplify(ln(z^2)-2*ln(z))`, with −2πi on direct ground input at −2+i. In this build `print("GIAC_ROW|...")` writes the tagged value to stderr and returns 0 on stdout. The runner reads only stdout. The older C-style `printf("...%s...",...)` also leaves the literal conversion specifier in the diagnostic stream. The five `None` results from the standalone Giac reproducer have the same transport problem. Reading ordinary expression return values recovers F07, F12, F13, F14 and F15. None of these hand reproductions increases the archive count.

## Post-fix runner verification

After repairing `src/casaudit/runners.py` and `src/casaudit/ir.py` (`5d7136c`, `cd06a59`, `b1dbc4f`, `a625c28`) — emitting `**` in `to_sage_str`, returning expression vectors on `stdout` in Giac, passing both FriCAS numeric evaluations into a single typed `pointRow` call (eliminating stale-`vv` carryover) while escaping `_` as `__` in row tags and skipping non-`COMPLEX` FriCAS declarations, decoding supported elementary outputs via `parse_elementary` into adaptive `128 → 256 → 512`-bit `Arb` enclosures, and requiring same-session ground/symbolic disagreement whenever `OffBranchCut` does not hold — re-running the 154-case corpus across all five systems produced **601 admitted candidate rows** across **202 distinct `(system, template)` pairs**:

| System | Admitted rows | Distinct templates | `parsed-arb` | `native-decimal` | `OffBranchCut` | On-cut (same-session disagreement) |
|---|---:|---:|---:|---:|---:|---:|
| SymPy 1.14.0 | 1 | 1 | 1 | 0 | 1 | 0 |
| SageMath 10.10 | 45 | 38 | 45 | 0 | 4 | 41 |
| Maxima 5.50.0 | 82 | 22 | 73 | 9 | 8 | 74 |
| Giac 2.0.0 | 372 | 89 | 362 | 10 | 203 | 169 |
| FriCAS 1.4.0 | 101 | 52 | 101 | 0 | 89 | 12 |
| **Total** | **601** | **202** | **582** | **19** | **305** | **296** |

Of the 601 candidates, **582 (96.8%)** are separated directly by exact-coordinate `Arb` enclosures on decoded input and output trees (`comparison="parsed-arb"`), with zero stale FriCAS point values and regression coverage in [`repros/test_runner_evidence.py`](repros/test_runner_evidence.py). Notice that candidate admission still tests principal-value preservation: as documented above, FriCAS `normalize`/`rootSimp` rows on algebraic or logarithmic kernels and Maxima `domain:real, radexpand:true` radical denestings require per-command semantic classification rather than automatic bug counting.

The mathematical contracts and the scope of each published proof are documented in the [semantic review](reviews/01-documented-semantics-and-framing.md). The historical per-row accounting is executable in [triage_hits.py](src/casaudit/triage_hits.py).
