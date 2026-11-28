"""Mechanical translation from SymPy ASTs (`sp.Basic`) and `ir.Expr` into Lean `CasExpr`.

Eliminates hand-transcription between a CAS output expression and the `CasExpr` tree
checked by `RefutesRewriteOffCut` in `lean/CasAudit/Expr.lean`.
"""

from __future__ import annotations
from fractions import Fraction
from typing import Sequence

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
)


def sympy_to_ir(node) -> Expr:
    """Convert a live `sympy.Basic` expression tree into `casaudit.ir.Expr`.

    Raises `ValueError` if any operator outside the verified `CasExpr` fragment appears
    (fail-closed: never guesses or approximates an unknown head).
    """
    import sympy as sp

    if isinstance(node, sp.Symbol):
        return Expr.var(node.name)
    if node is sp.I or isinstance(node, sp.core.numbers.ImaginaryUnit):
        return Expr.i()
    if node is sp.pi or isinstance(node, sp.core.numbers.Pi):
        return Expr.pi()
    if node is sp.E or isinstance(node, sp.core.numbers.Exp1):
        return exp(Expr.lit(1))
    if isinstance(node, sp.Integer):
        return Expr.lit(int(node))
    if isinstance(node, sp.Rational):
        return Expr.lit(Fraction(int(node.p), int(node.q)))
    if isinstance(node, sp.Add):
        args = [sympy_to_ir(a) for a in node.args]
        acc = args[0]
        for nxt in args[1:]:
            acc = acc + nxt
        return acc
    if isinstance(node, sp.Mul):
        args = [sympy_to_ir(a) for a in node.args]
        if len(args) >= 2 and args[0] == Expr.lit(-1):
            rest = args[1]
            for nxt in args[2:]:
                rest = rest * nxt
            return -rest
        acc = args[0]
        for nxt in args[1:]:
            acc = acc * nxt
        return acc
    if isinstance(node, sp.Pow):
        base, expo = node.args
        if base is sp.E:
            return exp(sympy_to_ir(expo))
        b_ir = sympy_to_ir(base)
        if isinstance(expo, sp.Integer):
            return pow_int(b_ir, int(expo))
        if isinstance(expo, sp.Rational):
            if int(expo.p) == 1 and int(expo.q) == 2:
                return sqrt(b_ir)
            return pow_rat(b_ir, int(expo.p), int(expo.q))
        return cpow(b_ir, sympy_to_ir(expo))

    unary_map = {
        sp.exp: exp,
        sp.log: log,
        sp.arg: arg,
        sp.Abs: abs_,
        sp.conjugate: conj,
        sp.re: re_,
        sp.im: im_,
        sp.sin: sin,
        sp.cos: cos,
        sp.tan: tan,
        sp.asin: asin,
        sp.acos: acos,
        sp.atan: atan,
        sp.sinh: sinh,
        sp.cosh: cosh,
        sp.tanh: tanh,
        sp.asinh: asinh,
        sp.acosh: acosh,
        sp.atanh: atanh,
    }
    fn = unary_map.get(node.func)
    if fn is not None and len(node.args) == 1:
        return fn(sympy_to_ir(node.args[0]))

    raise ValueError(f"Unsupported SymPy node head: {node.func!r} in {sp.srepr(node)}")


def parse_elementary(text: str, symbols):
    """Decode the exact infix fragment printed by the elementary CAS reproducers.

    Keep nested powers and function calls unevaluated until the IR ball evaluator
    sees them. Names must be declared variables, constants, or known unary heads.
    """
    import ast
    import sympy as sp

    constants = {"i": sp.I, "I": sp.I, "pi": sp.pi, "e": sp.E, "E": sp.E}
    functions = {
        "ln": sp.log, "log": sp.log, "exp": sp.exp, "sqrt": sp.sqrt,
        "abs": sp.Abs, "Abs": sp.Abs, "cabs": sp.Abs, "arg": sp.arg, "carg": sp.arg,
        "conjugate": sp.conjugate, "conj": sp.conjugate, "re": sp.re, "im": sp.im,
        "realpart": sp.re, "imagpart": sp.im, "real_part": sp.re, "imag_part": sp.im,
        "sin": sp.sin, "cos": sp.cos, "tan": sp.tan, "sinh": sp.sinh, "cosh": sp.cosh,
        "tanh": sp.tanh, "asin": sp.asin, "acos": sp.acos, "atan": sp.atan,
        "asinh": sp.asinh, "acosh": sp.acosh, "atanh": sp.atanh, "arcsin": sp.asin,
        "arccos": sp.acos, "arctan": sp.atan, "arcsinh": sp.asinh, "arccosh": sp.acosh,
        "arctanh": sp.atanh,
    }

    def decode(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return sp.Integer(node.value)
        if isinstance(node, ast.Name):
            if node.id in symbols:
                return symbols[node.id]
            if node.id in constants:
                return constants[node.id]
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            v = decode(node.operand)
            return -v if v.is_Integer else sp.Mul(-1, v, evaluate=False)
        if isinstance(node, ast.BinOp):
            a, b = decode(node.left), decode(node.right)
            if isinstance(node.op, ast.Add):
                return sp.Add(a, b, evaluate=False)
            if isinstance(node.op, ast.Sub):
                return sp.Add(a, sp.Mul(-1, b, evaluate=False), evaluate=False)
            if isinstance(node.op, ast.Mult):
                return sp.Mul(a, b, evaluate=False)
            if isinstance(node.op, ast.Div):
                if a.is_Integer and b.is_Integer and b != 0:
                    return sp.Rational(a, b)
                return sp.Mul(a, sp.Pow(b, -1, evaluate=False), evaluate=False)
            if isinstance(node.op, ast.Pow):
                return sp.Pow(a, b, evaluate=False)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and not node.keywords:
            # Gaussian integer coefficients and the nullary pi in FriCAS InputForm.
            if node.func.id == "pi" and not node.args:
                return sp.pi
            if node.func.id == "complex" and len(node.args) == 2:
                real, imag = map(decode, node.args)
                if real.is_Integer and imag.is_Integer:
                    return real + sp.I * imag
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                and node.func.id in functions and len(node.args) == 1 and not node.keywords):
            return functions[node.func.id](decode(node.args[0]), evaluate=False)
        raise ValueError(f"Unsupported elementary CAS syntax in {text!r}: {ast.dump(node)}")

    source = text.strip().replace("^", "**").replace("%pi", "pi").replace("%i", "i").replace("%e", "e")
    return decode(ast.parse(source, mode="eval").body)


def _lean_int(n: int) -> str:
    return str(n) if n >= 0 else f"({n})"


def expr_to_lean_cas_expr(e: Expr, var_indices: dict[str, int]) -> str:
    """Emit a Lean `CasAudit.CasExpr` constructor expression matching `Expr.lean`."""
    op, a = e.op, e.args
    if op == "var":
        return f"(.var {var_indices[a[0]]})"
    if op == "int":
        return f"(.intLit {_lean_int(int(a[0]))})"
    if op == "rat":
        return f"(.ratLit {_lean_int(int(a[0]))} {int(a[1])})"
    if op == "i":
        return ".iUnit"
    if op == "pi":
        return ".piConst"
    if op == "neg":
        return f"(.neg {expr_to_lean_cas_expr(a[0], var_indices)})"
    if op in {"add", "sub", "mul", "div", "cpow"}:
        lhs = expr_to_lean_cas_expr(a[0], var_indices)
        rhs = expr_to_lean_cas_expr(a[1], var_indices)
        return f"(.{op} {lhs} {rhs})"
    if op == "pow_int":
        return f"(.powInt {expr_to_lean_cas_expr(a[0], var_indices)} {_lean_int(int(a[1]))})"
    if op == "pow_rat":
        return f"(.powRat {expr_to_lean_cas_expr(a[0], var_indices)} {_lean_int(int(a[1]))} {int(a[2])})"
    lean_unary = {
        "sqrt": "sqrt",
        "exp": "exp",
        "log": "log",
        "arg": "arg",
        "abs": "abs",
        "conj": "conj",
        "re": "rePart",
        "im": "imPart",
        "sin": "sin",
        "cos": "cos",
        "tan": "tan",
        "asin": "asin",
        "acos": "acos",
        "atan": "atan",
        "sinh": "sinh",
        "cosh": "cosh",
        "tanh": "tanh",
        "asinh": "asinh",
        "acosh": "acosh",
        "atanh": "atanh",
    }
    if op in lean_unary:
        return f"(.{lean_unary[op]} {expr_to_lean_cas_expr(a[0], var_indices)})"
    raise ValueError(f"Unsupported IR op for Lean CasExpr: {op}")


def vars_to_lean_gamma(decls: Sequence[VarDecl]) -> tuple[str, dict[str, int]]:
    """Return `(lean_gamma_list, name_to_index)` for `EnvSatisfies`."""
    dom_map = {
        VarDom.COMPLEX: "VarDom.complexAny",
        VarDom.REAL: "VarDom.realAny",
        VarDom.POSITIVE: "VarDom.realPos",
        VarDom.NEGATIVE: "VarDom.realNeg",
        VarDom.NONZERO_REAL: "VarDom.realNonzero",
    }
    idx_map = {d.name: idx for idx, d in enumerate(decls)}
    entries = ", ".join(f"({idx}, {dom_map[d.dom]})" for idx, d in enumerate(decls))
    return f"[{entries}]", idx_map
