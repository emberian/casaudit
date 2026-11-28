"""First generator: simplification under branch cuts across SymPy, Sage, Maxima, FriCAS, Giac.

Generates algebraic/analytic compositions whose positive-real identities fail across
principal-branch cuts, evaluates candidate input/output pairs against Arb 256-bit balls
and each CAS's own point evaluator, and deduplicates by (system, operation, bug skeleton).
"""

from __future__ import annotations
import json
import os
import subprocess
import sys
from fractions import Fraction

from .ir import (
    Expr,
    VarDecl,
    VarDom,
    abs_,
    acos,
    acosh,
    arg,
    asin,
    asinh,
    atan,
    atanh,
    conj,
    cos,
    cosh,
    cpow,
    exp,
    im_,
    log,
    pow_int,
    pow_rat,
    re_,
    sin,
    sinh,
    sqrt,
    tan,
    tanh,
    to_fricas_str,
    to_giac_str,
    to_maxima_str,
    to_sage_str,
    to_sympy_str,
)
from .oracle import ComplexRat, candidate_points_for_dom, eval_expr_acb
from .runners import QueryCase


def generate_branch_cut_corpus() -> list[QueryCase]:
    """Generate structured families of expressions probing branch-cut simplifications."""
    cases: list[QueryCase] = []
    z = Expr.var("z")
    w = Expr.var("w")
    x = Expr.var("x")
    y = Expr.var("y")
    one = Expr.lit(1)
    two = Expr.lit(2)

    zc = (VarDecl("z", VarDom.COMPLEX),)
    zwc = (VarDecl("z", VarDom.COMPLEX), VarDecl("w", VarDom.COMPLEX))
    xr = (VarDecl("x", VarDom.REAL),)
    xn = (VarDecl("x", VarDom.NEGATIVE),)
    xyn = (VarDecl("x", VarDom.NEGATIVE), VarDecl("y", VarDom.NEGATIVE))
    xyr = (VarDecl("x", VarDom.REAL), VarDecl("y", VarDom.REAL))
    xzc = (VarDecl("x", VarDom.NEGATIVE), VarDecl("z", VarDom.COMPLEX))

    def add(cid: str, fam: str, vs: tuple[VarDecl, ...], ex: Expr) -> None:
        cases.append(QueryCase(cid, fam, vs, ex))

    # Schema 1: Power-of-power & radical denesting across (-inf, 0]
    for p, q in [(1, 2), (1, 3), (2, 3), (3, 4), (-1, 2)]:
        for n in [2, 3, 4, -1, -2]:
            add(f"pow_int_rat_{n}_{p}_{q}_c", "pow_nest", zc, pow_rat(pow_int(z, n), p, q))
            add(f"pow_int_rat_shift_{n}_{p}_{q}_c", "pow_nest", zc, pow_rat(pow_int(one - z, n), p, q))
            add(f"pow_int_rat_{n}_{p}_{q}_r", "pow_nest", xr, pow_rat(pow_int(x, n), p, q))
            add(f"pow_int_rat_{n}_{p}_{q}_neg", "pow_nest", xn, pow_rat(pow_int(x, n), p, q))

    add("sqrt_inv_z_c", "pow_nest", zc, sqrt(one / z) - one / sqrt(z))
    add("sqrt_inv_x_neg", "pow_nest", xn, sqrt(one / x) - one / sqrt(x))
    add("sqrt_sq_one_minus_z", "pow_nest", zc, sqrt(pow_int(one - z, 2)) / (one - z))
    add("sqrt_fourth_z", "pow_nest", zc, pow_rat(pow_int(z, 4), 1, 2))
    add("cpow_exp_z", "pow_nest", zwc, cpow(exp(z), w))
    add("exp_log_prod", "pow_nest", zwc, cpow(z * w, Expr.lit(Fraction(1, 2))) - sqrt(z) * sqrt(w))

    # Schema 2: Product & quotient distribution of fractional powers / radicals
    add("sqrt_prod_zw", "rad_prod", zwc, sqrt(z * w) / (sqrt(z) * sqrt(w)))
    add("sqrt_prod_xy_neg", "rad_prod", xyn, sqrt(x * y) - sqrt(x) * sqrt(y))
    add("sqrt_quot_zw", "rad_quot", zwc, sqrt(z / w) - sqrt(z) / sqrt(w))
    add("sqrt_quot_xz_neg", "rad_quot", xzc, sqrt(z / x) - sqrt(z) / sqrt(x))
    add("sqrt_diff_sq_c", "rad_quad", zc, sqrt(pow_int(z, 2) - one) - sqrt(z - one) * sqrt(z + one))
    add("sqrt_one_minus_sq_c", "rad_quad", zc, sqrt(one - pow_int(z, 2)) - sqrt(one - z) * sqrt(one + z))
    add("sqrt_diff_sq_neg", "rad_quad", xn, sqrt(pow_int(x, 2) - one) / (sqrt(x - one) * sqrt(x + one)))
    add("sqrt_rat_cancel_c", "rad_cancel", zc, (pow_int(z, 2) - one) / sqrt(pow_int(z, 2) - one))
    add("sqrt_rat_cancel2_c", "rad_cancel", zc, sqrt(one - pow_int(z, 2)) / sqrt(one - z))
    add("sqrt_lorentz_neg", "rad_cancel", xn, x / sqrt(pow_int(x, 2)))

    # Schema 3: Logarithm & argument identities across (-inf, 0]
    add("log_sq_c", "log_cut", zc, log(pow_int(z, 2)) - two * log(z))
    add("log_cube_c", "log_cut", zc, log(pow_int(z, 3)) - Expr.lit(3) * log(z))
    add("log_inv_c", "log_cut", zc, log(one / z) + log(z))
    add("log_inv_neg", "log_cut", xn, log(one / x) + log(x))
    add("log_prod_zw", "log_cut", zwc, log(z * w) - log(z) - log(w))
    add("log_prod_xy_neg", "log_cut", xyn, log(x * y) - log(x) - log(y))
    add("log_quot_zw", "log_cut", zwc, log(z / w) - (log(z) - log(w)))
    add("log_exp_z", "log_cut", zc, log(exp(z)))
    add("log_exp_2pi_i", "log_cut", zc, log(exp(z + two * Expr.pi() * Expr.i())))
    add("log_sqrt_z", "log_cut", zc, log(sqrt(z)) - log(z) / two)
    add("arg_sq_c", "arg_cut", zc, arg(pow_int(z, 2)) - two * arg(z))
    add("arg_inv_neg", "arg_cut", xn, arg(one / x) + arg(x))
    add("arg_prod_zw", "arg_cut", zwc, arg(z * w) - arg(z) - arg(w))

    # Schema 4: Inverse trig & inverse hyperbolic branch cuts & logarithmic forms
    add("asin_sin_c", "inv_trig", zc, asin(sin(z)))
    add("acos_cos_c", "inv_trig", zc, acos(cos(z)))
    add("atan_tan_c", "inv_trig", zc, atan(tan(z)))
    add("asin_sin_r", "inv_trig", xr, asin(sin(x)))
    add("acos_cos_r", "inv_trig", xr, acos(cos(x)))
    add("atan_tan_r", "inv_trig", xr, atan(tan(x)))
    add("asinh_sinh_c", "inv_hyp", zc, asinh(sinh(z)))
    add("acosh_cosh_c", "inv_hyp", zc, acosh(cosh(z)))
    add("atanh_tanh_c", "inv_hyp", zc, atanh(tanh(z)))
    add("acosh_cosh_neg", "inv_hyp", xn, acosh(cosh(x)))
    add("acosh_log_form_c", "inv_hyp_log", zc, acosh(z) - log(z + sqrt(pow_int(z, 2) - one)))
    add("acosh_log_form_neg", "inv_hyp_log", xn, acosh(x) - log(x + sqrt(pow_int(x, 2) - one)))
    add("atan_sum_r", "inv_trig_add", xyr, atan(x) + atan(y))
    add("atan_inv_neg", "inv_trig_add", xn, atan(x) + atan(one / x))
    add("atanh_log_quot_r", "inv_hyp_log", xr, atanh(x) - (log(one + x) - log(one - x)) / two)
    add("cos_acos_ok_vs_sin", "inv_trig_rad", zc, sin(acos(z)))
    add("cosh_acosh_sinh", "inv_hyp_rad", zc, sinh(acosh(z)) - sqrt(pow_int(z, 2) - one))
    add("sinh_acosh_neg", "inv_hyp_rad", xn, sinh(acosh(x)) / sqrt(pow_int(x, 2) - one))

    # Schema 5: Conjugate, modulus, real/imag projections across cuts
    add("conj_log_neg", "conj_cut", xn, conj(log(x)) - log(conj(x)))
    add("conj_sqrt_neg", "conj_cut", xn, conj(sqrt(x)) - sqrt(conj(x)))
    add("conj_log_c", "conj_cut", zc, conj(log(z)) - log(conj(z)))
    add("conj_pow_rat_c", "conj_cut", zc, conj(pow_rat(z, 1, 3)) - pow_rat(conj(z), 1, 3))
    add("abs_cpow_c", "abs_cut", zwc, abs_(cpow(z, w)))
    add("im_log_neg", "re_im_cut", xn, im_(log(x)))
    add("re_sqrt_neg", "re_im_cut", xn, re_(sqrt(x)))

    return cases


def build_witness_envs(c: QueryCase, max_envs: int = 6) -> list[dict[str, ComplexRat]]:
    if len(c.vars) == 1:
        v = c.vars[0]
        return [{v.name: pt} for pt in candidate_points_for_dom(v.dom)[:max_envs]]
    v0, v1 = c.vars[0], c.vars[1]
    pts0 = candidate_points_for_dom(v0.dom)[:5]
    pts1 = candidate_points_for_dom(v1.dom)[:5]
    out = []
    for p0 in pts0:
        for p1 in pts1:
            out.append({v0.name: p0, v1.name: p1})
            if len(out) >= max_envs:
                return out
    return out


def main() -> None:
    import argparse
    from .runners import (
        run_fricas_batch,
        run_giac_batch,
        run_maxima_batch,
        run_sage_batch,
        run_sympy_batch,
    )

    ap = argparse.ArgumentParser(description="Run branch-cut simplification generator against free CASes.")
    ap.add_argument(
        "--systems",
        default="sympy,sage,maxima,giac,fricas",
        help="Comma-separated list of systems to query",
    )
    ap.add_argument("--out", default="", help="Optional JSON output file")
    args = ap.parse_args()

    cases = generate_branch_cut_corpus()
    wb = {c.case_id: build_witness_envs(c) for c in cases}
    wanted = {s.strip().lower() for s in args.systems.split(",") if s.strip()}

    all_hits = []
    runners = [
        ("sympy", run_sympy_batch),
        ("sage", run_sage_batch),
        ("maxima", run_maxima_batch),
        ("giac", run_giac_batch),
        ("fricas", run_fricas_batch),
    ]
    for name, fn in runners:
        if name not in wanted:
            continue
        hits = fn(cases, wb)
        print(f"[{name}] {len(hits)} candidate discrepancies across {len(cases)} generated cases", flush=True)
        for h in hits:
            all_hits.append(
                {
                    "system": h.system,
                    "version": h.version,
                    "operation": h.operation,
                    "case_id": h.case_id,
                    "family": h.family,
                    "vars": [(v.name, v.dom.value) for v in h.vars],
                    "input_code": h.input_code,
                    "output_code": h.output_code,
                    "witness": h.witness,
                    "arb_true": h.arb_true,
                    "cas_ground_in": h.cas_ground_in,
                    "cas_sym_out_at_witness": h.cas_sym_out_at_witness,
                    "off_branch_cut": h.off_branch_cut,
                    "comparison": h.comparison,
                    "precision": h.precision,
                }
            )
    if args.out:
        with open(args.out, "w") as f:
            json.dump(all_hits, f, indent=2)


if __name__ == "__main__":
    main()
