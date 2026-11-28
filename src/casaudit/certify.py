"""Stage-2 automated Lean theorem emitter for `CasExpr` refutations.

Takes a live SymPy simplification discrepancy, parses both `e_in` and `e_out` into
`casaudit.ir.Expr`, verifies disjointness of *both* expressions directly in 256-bit
`flint.acb` (eliminating CAS-side float tolerances) under `OffBranchCut`, and emits a
complete Lean 4 `RefutesRewriteOffCut` declaration for `CasAudit`.
"""

from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from typing import Mapping
import flint

from .ir import Expr, VarDecl
from .oracle import ComplexRat, eval_expr_acb
from .parser import expr_to_lean_cas_expr, sympy_to_ir, vars_to_lean_gamma


@dataclass(frozen=True)
class CertifiedAstDiscrepancy:
    name: str
    decls: tuple[VarDecl, ...]
    e_in: Expr
    e_out: Expr
    env: dict[str, ComplexRat]
    ball_in: flint.acb
    ball_out: flint.acb
    off_cut: bool


def certify_sympy_rewrite(
    name: str,
    decls: tuple[VarDecl, ...],
    sympy_in,
    sympy_out,
    env: Mapping[str, ComplexRat],
    prec: int = 256,
) -> CertifiedAstDiscrepancy | None:
    """Parse both SymPy ASTs into `ir.Expr` and verify certified `acb` separation."""
    e_in = sympy_to_ir(sympy_in)
    e_out = sympy_to_ir(sympy_out)
    r_in = eval_expr_acb(e_in, env, prec=prec)
    r_out = eval_expr_acb(e_out, env, prec=prec)
    if not (r_in.defined and r_out.defined):
        return None
    if not (r_in.val.is_finite() and r_out.val.is_finite()):
        return None
    if r_in.val.overlaps(r_out.val):
        return None
    return CertifiedAstDiscrepancy(
        name=name,
        decls=decls,
        e_in=e_in,
        e_out=e_out,
        env=dict(env),
        ball_in=r_in.val,
        ball_out=r_out.val,
        off_cut=(r_in.off_cut and r_out.off_cut),
    )


def _rat_to_lean_complex(z: ComplexRat) -> str:
    re_q, im_q = z
    re_s = f"({re_q.numerator} / {re_q.denominator} : ℂ)" if re_q.denominator != 1 else f"({re_q.numerator} : ℂ)"
    if im_q == 0:
        return re_s
    im_s = f"({im_q.numerator} / {im_q.denominator} : ℂ)" if im_q.denominator != 1 else f"({im_q.numerator} : ℂ)"
    if re_q == 0:
        return f"({im_s} * Complex.I)"
    return f"({re_s} + {im_s} * Complex.I)"


def emit_lean_refutation_spec(cert: CertifiedAstDiscrepancy) -> str:
    """Emit a Lean `RefutesRewriteOffCut` / `RefutesRewrite` goal specification."""
    gamma_s, idx_map = vars_to_lean_gamma(cert.decls)
    lhs_s = expr_to_lean_cas_expr(cert.e_in, idx_map)
    rhs_s = expr_to_lean_cas_expr(cert.e_out, idx_map)
    pred = "RefutesRewriteOffCut" if cert.off_cut else "RefutesRewrite"
    arms = []
    for d in cert.decls:
        idx = idx_map[d.name]
        arms.append(f"  | {idx} => {_rat_to_lean_complex(cert.env[d.name])}")
    arms.append("  | _ => 0")
    rho_s = "fun k => match k with\n" + "\n".join(arms)
    return (
        f"/-- Auto-emitted AST refutation `{cert.name}`:\n"
        f"    `ball_in  = {cert.ball_in}`\n"
        f"    `ball_out = {cert.ball_out}` -/\n"
        f"def {cert.name}_env : Nat → ℂ :=\n{rho_s}\n\n"
        f"abbrev {cert.name}_prop : Prop :=\n"
        f"  {pred} {gamma_s}\n"
        f"    {lhs_s}\n"
        f"    {rhs_s}\n"
    )
