"""Certified complex ball evaluator (FLINT/Arb) with explicit domain and slit-plane guards."""

from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from typing import Mapping, Sequence
import flint

from .ir import Expr, VarDecl, VarDom


ComplexRat = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class BallEvalResult:
    val: flint.acb
    defined: bool
    off_cut: bool


def _frac_to_arb(f: Fraction, prec: int) -> flint.arb:
    with flint.ctx.workprec(prec):
        return flint.arb(int(f.numerator)) / flint.arb(int(f.denominator))


def complex_rat_to_acb(z: ComplexRat, prec: int) -> flint.acb:
    with flint.ctx.workprec(prec):
        return flint.acb(_frac_to_arb(z[0], prec), _frac_to_arb(z[1], prec))


def _in_slit_plane(z: flint.acb) -> bool:
    """True iff every point in complex ball z avoids (-inf, 0]."""
    if not z.imag.contains(0):
        return True
    return bool(z.real > 0)


def _away_from_unit_rays_real(z: flint.acb) -> bool:
    """True iff ball z avoids (-inf, -1] U [1, inf) on the real axis."""
    if not z.imag.contains(0):
        return True
    return bool(z.real > -1 and z.real < 1)


def _away_from_unit_rays_imag(z: flint.acb) -> bool:
    """True iff ball z avoids -i[1, inf) U i[1, inf) on the imaginary axis."""
    if not z.real.contains(0):
        return True
    return bool(z.imag > -1 and z.imag < 1)


def eval_expr_acb(e: Expr, env: Mapping[str, ComplexRat], prec: int = 128) -> BallEvalResult:
    """Evaluate CasExpr in Arb complex ball arithmetic with DefinedAt and OffBranchCut flags."""
    with flint.ctx.workprec(prec):
        op, a = e.op, e.args
        if op == "var":
            return BallEvalResult(complex_rat_to_acb(env[a[0]], prec), True, True)
        if op == "int":
            return BallEvalResult(flint.acb(int(a[0])), True, True)
        if op == "rat":
            return BallEvalResult(flint.acb(flint.arb(int(a[0])) / flint.arb(int(a[1]))), a[1] > 0, a[1] > 0)
        if op == "i":
            return BallEvalResult(flint.acb(0, 1), True, True)
        if op == "pi":
            return BallEvalResult(flint.acb(flint.arb.pi()), True, True)
        if op == "neg":
            r0 = eval_expr_acb(a[0], env, prec)
            return BallEvalResult(-r0.val, r0.defined, r0.off_cut)
        if op in {"add", "sub", "mul"}:
            r0 = eval_expr_acb(a[0], env, prec)
            r1 = eval_expr_acb(a[1], env, prec)
            v = (r0.val + r1.val) if op == "add" else ((r0.val - r1.val) if op == "sub" else (r0.val * r1.val))
            return BallEvalResult(v, r0.defined and r1.defined, r0.off_cut and r1.off_cut)
        if op == "div":
            r0 = eval_expr_acb(a[0], env, prec)
            r1 = eval_expr_acb(a[1], env, prec)
            nz = not r1.val.contains(0)
            if not (r0.defined and r1.defined and nz):
                return BallEvalResult(flint.acb(0), False, False)
            return BallEvalResult(r0.val / r1.val, True, r0.off_cut and r1.off_cut)
        if op == "pow_int":
            r0 = eval_expr_acb(a[0], env, prec)
            n = int(a[1])
            if n < 0 and r0.val.contains(0):
                return BallEvalResult(flint.acb(0), False, False)
            return BallEvalResult(r0.val ** n, r0.defined, r0.off_cut)
        if op == "pow_rat":
            r0 = eval_expr_acb(a[0], env, prec)
            p, q = int(a[1]), int(a[2])
            if q <= 0 or not r0.defined or (p <= 0 and r0.val.contains(0)):
                return BallEvalResult(flint.acb(0), False, False)
            exp_ball = flint.acb(flint.arb(p) / flint.arb(q))
            sc = _in_slit_plane(r0.val)
            return BallEvalResult(r0.val ** exp_ball, True, r0.off_cut and sc)
        if op == "cpow":
            r0 = eval_expr_acb(a[0], env, prec)
            r1 = eval_expr_acb(a[1], env, prec)
            if not (r0.defined and r1.defined) or r0.val.contains(0):
                return BallEvalResult(flint.acb(0), False, False)
            sc = _in_slit_plane(r0.val)
            return BallEvalResult(r0.val ** r1.val, True, r0.off_cut and r1.off_cut and sc)
        if op == "sqrt":
            r0 = eval_expr_acb(a[0], env, prec)
            if not r0.defined:
                return BallEvalResult(flint.acb(0), False, False)
            sc = _in_slit_plane(r0.val)
            return BallEvalResult(r0.val.sqrt(), True, r0.off_cut and sc)
        if op == "exp":
            r0 = eval_expr_acb(a[0], env, prec)
            return BallEvalResult(r0.val.exp(), r0.defined, r0.off_cut)
        if op == "log":
            r0 = eval_expr_acb(a[0], env, prec)
            if not r0.defined or r0.val.contains(0):
                return BallEvalResult(flint.acb(0), False, False)
            return BallEvalResult(r0.val.log(), True, r0.off_cut and _in_slit_plane(r0.val))
        if op == "arg":
            r0 = eval_expr_acb(a[0], env, prec)
            if not r0.defined or r0.val.contains(0):
                return BallEvalResult(flint.acb(0), False, False)
            return BallEvalResult(flint.acb(r0.val.arg()), True, r0.off_cut and _in_slit_plane(r0.val))
        if op == "abs":
            r0 = eval_expr_acb(a[0], env, prec)
            return BallEvalResult(flint.acb(abs(r0.val)), r0.defined, r0.off_cut)
        if op == "conj":
            r0 = eval_expr_acb(a[0], env, prec)
            return BallEvalResult(r0.val.conjugate(), r0.defined, r0.off_cut)
        if op == "re":
            r0 = eval_expr_acb(a[0], env, prec)
            return BallEvalResult(flint.acb(r0.val.real), r0.defined, r0.off_cut)
        if op == "im":
            r0 = eval_expr_acb(a[0], env, prec)
            return BallEvalResult(flint.acb(r0.val.imag), r0.defined, r0.off_cut)
        if op in {"sin", "cos", "sinh", "cosh"}:
            r0 = eval_expr_acb(a[0], env, prec)
            fn = getattr(r0.val, op)
            return BallEvalResult(fn(), r0.defined, r0.off_cut)
        if op == "tan":
            r0 = eval_expr_acb(a[0], env, prec)
            c = r0.val.cos()
            if not r0.defined or c.contains(0):
                return BallEvalResult(flint.acb(0), False, False)
            return BallEvalResult(r0.val.tan(), True, r0.off_cut)
        if op == "tanh":
            r0 = eval_expr_acb(a[0], env, prec)
            c = r0.val.cosh()
            if not r0.defined or c.contains(0):
                return BallEvalResult(flint.acb(0), False, False)
            return BallEvalResult(r0.val.tanh(), True, r0.off_cut)
        if op in {"asin", "acos"}:
            r0 = eval_expr_acb(a[0], env, prec)
            if not r0.defined:
                return BallEvalResult(flint.acb(0), False, False)
            fn = r0.val.asin if op == "asin" else r0.val.acos
            return BallEvalResult(fn(), True, r0.off_cut and _away_from_unit_rays_real(r0.val))
        if op == "atan":
            r0 = eval_expr_acb(a[0], env, prec)
            i_pos, i_neg = flint.acb(0, 1), flint.acb(0, -1)
            if not r0.defined or r0.val.contains(i_pos) or r0.val.contains(i_neg):
                return BallEvalResult(flint.acb(0), False, False)
            return BallEvalResult(r0.val.atan(), True, r0.off_cut and _away_from_unit_rays_imag(r0.val))
        if op == "asinh":
            r0 = eval_expr_acb(a[0], env, prec)
            if not r0.defined:
                return BallEvalResult(flint.acb(0), False, False)
            # asinh(z) = -i * asin(i * z)
            iz = flint.acb(0, 1) * r0.val
            return BallEvalResult(flint.acb(0, -1) * iz.asin(), True, r0.off_cut and _away_from_unit_rays_imag(r0.val))
        if op == "acosh":
            r0 = eval_expr_acb(a[0], env, prec)
            if not r0.defined:
                return BallEvalResult(flint.acb(0), False, False)
            # Principal acosh(z) = log(z + sqrt(z + 1) * sqrt(z - 1))
            sc = (not r0.val.imag.contains(0)) or bool(r0.val.real > 1)
            v = (r0.val + (r0.val + 1).sqrt() * (r0.val - 1).sqrt()).log()
            return BallEvalResult(v, True, r0.off_cut and sc)
        if op == "atanh":
            r0 = eval_expr_acb(a[0], env, prec)
            if not r0.defined or r0.val.contains(1) or r0.val.contains(-1):
                return BallEvalResult(flint.acb(0), False, False)
            return BallEvalResult(r0.val.atanh(), True, r0.off_cut and _away_from_unit_rays_real(r0.val))
        raise ValueError(f"Unknown Expr op: {op}")


@dataclass(frozen=True)
class ArbWitness:
    prec: int
    ball_in: BallEvalResult
    ball_out: BallEvalResult


def eval_disjoint_acb(
    e_in: Expr,
    e_out: Expr,
    env: Mapping[str, ComplexRat],
    precs: Sequence[int] = (128, 256, 512),
) -> ArbWitness | None:
    """Re-evaluate from the exact environment until finite, defined balls separate.

    Overlap (equivalently, a difference enclosure containing zero) is inconclusive.
    A domain guard that could not exclude a pole may also resolve at higher precision.
    """
    for prec in precs:
        with flint.ctx.workprec(prec):
            lhs = eval_expr_acb(e_in, env, prec)
            rhs = eval_expr_acb(e_out, env, prec)
            if not (lhs.defined and rhs.defined and lhs.val.is_finite() and rhs.val.is_finite()):
                continue
            if not lhs.val.overlaps(rhs.val):
                return ArbWitness(prec, lhs, rhs)
            if lhs.val.is_exact() and rhs.val.is_exact():
                break
    return None


def candidate_points_for_dom(dom: VarDom) -> list[ComplexRat]:
    """Ordered witness bank: interior complex Gaussian rationals first, then clean reals."""
    F = Fraction
    if dom == VarDom.COMPLEX:
        return [
            (F(-2), F(1)),
            (F(-1), F(1)),
            (F(-1), F(-1)),
            (F(-2), F(-1)),
            (F(0), F(2)),
            (F(0), F(-2)),
            (F(1), F(2)),
            (F(1), F(-2)),
            (F(-3, 2), F(1, 2)),
            (F(-2), F(0)),
            (F(-3), F(0)),
        ]
    if dom == VarDom.REAL:
        return [
            (F(-2), F(0)),
            (F(-3), F(0)),
            (F(-1, 2), F(0)),
            (F(-3, 2), F(0)),
            (F(2), F(0)),
            (F(1, 2), F(0)),
        ]
    if dom == VarDom.NEGATIVE:
        return [(F(-2), F(0)), (F(-3), F(0)), (F(-1, 2), F(0)), (F(-4), F(0))]
    if dom == VarDom.POSITIVE:
        return [(F(2), F(0)), (F(3), F(0)), (F(1, 2), F(0)), (F(4), F(0))]
    if dom == VarDom.NONZERO_REAL:
        return [(F(-2), F(0)), (F(-3), F(0)), (F(-1, 2), F(0)), (F(2), F(0))]
    raise ValueError(f"Unknown domain: {dom}")
