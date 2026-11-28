"""Typed symbolic expression IR and target-CAS emitters."""

from __future__ import annotations
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import Sequence


class VarDom(str, Enum):
    COMPLEX = "complex"
    REAL = "real"
    POSITIVE = "positive"
    NEGATIVE = "negative"
    NONZERO_REAL = "nonzero_real"


@dataclass(frozen=True)
class VarDecl:
    name: str
    dom: VarDom = VarDom.COMPLEX


@dataclass(frozen=True)
class Expr:
    op: str
    args: tuple = ()

    @staticmethod
    def var(name: str) -> "Expr":
        return Expr("var", (name,))

    @staticmethod
    def lit(n: int | Fraction) -> "Expr":
        f = Fraction(n)
        if f.denominator == 1:
            return Expr("int", (int(f.numerator),))
        return Expr("rat", (int(f.numerator), int(f.denominator)))

    @staticmethod
    def i() -> "Expr":
        return Expr("i", ())

    @staticmethod
    def pi() -> "Expr":
        return Expr("pi", ())

    def __neg__(self) -> "Expr":
        return Expr("neg", (self,))

    def __add__(self, other: "Expr") -> "Expr":
        return Expr("add", (self, other))

    def __sub__(self, other: "Expr") -> "Expr":
        return Expr("sub", (self, other))

    def __mul__(self, other: "Expr") -> "Expr":
        return Expr("mul", (self, other))

    def __truediv__(self, other: "Expr") -> "Expr":
        return Expr("div", (self, other))


def pow_int(a: Expr, n: int) -> Expr:
    return Expr("pow_int", (a, int(n)))


def pow_rat(a: Expr, p: int, q: int) -> Expr:
    f = Fraction(p, q)
    if f.denominator == 1:
        return pow_int(a, int(f.numerator))
    return Expr("pow_rat", (a, int(f.numerator), int(f.denominator)))


def cpow(a: Expr, b: Expr) -> Expr:
    return Expr("cpow", (a, b))


def sqrt(a: Expr) -> Expr:
    return Expr("sqrt", (a,))


def exp(a: Expr) -> Expr:
    return Expr("exp", (a,))


def log(a: Expr) -> Expr:
    return Expr("log", (a,))


def arg(a: Expr) -> Expr:
    return Expr("arg", (a,))


def abs_(a: Expr) -> Expr:
    return Expr("abs", (a,))


def conj(a: Expr) -> Expr:
    return Expr("conj", (a,))


def re_(a: Expr) -> Expr:
    return Expr("re", (a,))


def im_(a: Expr) -> Expr:
    return Expr("im", (a,))


def sin(a: Expr) -> Expr:
    return Expr("sin", (a,))


def cos(a: Expr) -> Expr:
    return Expr("cos", (a,))


def tan(a: Expr) -> Expr:
    return Expr("tan", (a,))


def asin(a: Expr) -> Expr:
    return Expr("asin", (a,))


def acos(a: Expr) -> Expr:
    return Expr("acos", (a,))


def atan(a: Expr) -> Expr:
    return Expr("atan", (a,))


def asinh(a: Expr) -> Expr:
    return Expr("asinh", (a,))


def acosh(a: Expr) -> Expr:
    return Expr("acosh", (a,))


def atanh(a: Expr) -> Expr:
    return Expr("atanh", (a,))


def sinh(a: Expr) -> Expr:
    return Expr("sinh", (a,))


def cosh(a: Expr) -> Expr:
    return Expr("cosh", (a,))


def tanh(a: Expr) -> Expr:
    return Expr("tanh", (a,))


def to_sympy_str(e: Expr) -> str:
    op, a = e.op, e.args
    if op == "var":
        return a[0]
    if op == "int":
        return f"sp.Integer({a[0]})"
    if op == "rat":
        return f"sp.Rational({a[0]}, {a[1]})"
    if op == "i":
        return "sp.I"
    if op == "pi":
        return "sp.pi"
    if op == "neg":
        return f"(-({to_sympy_str(a[0])}))"
    if op == "add":
        return f"({to_sympy_str(a[0])} + {to_sympy_str(a[1])})"
    if op == "sub":
        return f"({to_sympy_str(a[0])} - {to_sympy_str(a[1])})"
    if op == "mul":
        return f"({to_sympy_str(a[0])} * {to_sympy_str(a[1])})"
    if op == "div":
        return f"({to_sympy_str(a[0])} / {to_sympy_str(a[1])})"
    if op == "pow_int":
        return f"(({to_sympy_str(a[0])}) ** sp.Integer({a[1]}))"
    if op == "pow_rat":
        return f"(({to_sympy_str(a[0])}) ** sp.Rational({a[1]}, {a[2]}))"
    if op == "cpow":
        return f"(({to_sympy_str(a[0])}) ** ({to_sympy_str(a[1])}))"
    if op == "abs":
        return f"sp.Abs({to_sympy_str(a[0])})"
    if op == "conj":
        return f"sp.conjugate({to_sympy_str(a[0])})"
    if op in {"sqrt", "exp", "log", "arg", "re", "im", "sin", "cos", "tan",
              "asin", "acos", "atan", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh"}:
        return f"sp.{op}({to_sympy_str(a[0])})"
    raise ValueError(f"Unsupported op for SymPy: {op}")


def to_sage_str(e: Expr) -> str:
    op, a = e.op, e.args
    if op == "var":
        return a[0]
    if op == "int":
        return f"QQ({a[0]})"
    if op == "rat":
        return f"(QQ({a[0]})/QQ({a[1]}))"
    if op == "i":
        return "I"
    if op == "pi":
        return "pi"
    if op == "neg":
        return f"(-({to_sage_str(a[0])}))"
    if op == "add":
        return f"({to_sage_str(a[0])} + {to_sage_str(a[1])})"
    if op == "sub":
        return f"({to_sage_str(a[0])} - {to_sage_str(a[1])})"
    if op == "mul":
        return f"({to_sage_str(a[0])} * {to_sage_str(a[1])})"
    if op == "div":
        return f"({to_sage_str(a[0])} / {to_sage_str(a[1])})"
    if op == "pow_int":
        return f"(({to_sage_str(a[0])}) ** ({a[1]}))"
    if op == "pow_rat":
        return f"(({to_sage_str(a[0])}) ** (QQ({a[1]})/QQ({a[2]})))"
    if op == "cpow":
        return f"(({to_sage_str(a[0])}) ** ({to_sage_str(a[1])}))"
    sage_fn = {
        "sqrt": "sqrt", "exp": "exp", "log": "log", "arg": "arg", "abs": "abs",
        "conj": "conjugate", "re": "real_part", "im": "imag_part",
        "sin": "sin", "cos": "cos", "tan": "tan",
        "asin": "arcsin", "acos": "arccos", "atan": "arctan",
        "sinh": "sinh", "cosh": "cosh", "tanh": "tanh",
        "asinh": "arcsinh", "acosh": "arccosh", "atanh": "arctanh",
    }
    if op in sage_fn:
        return f"{sage_fn[op]}({to_sage_str(a[0])})"
    raise ValueError(f"Unsupported op for Sage: {op}")


def to_maxima_str(e: Expr) -> str:
    op, a = e.op, e.args
    if op == "var":
        return a[0]
    if op == "int":
        return f"({a[0]})"
    if op == "rat":
        return f"(({a[0]})/({a[1]}))"
    if op == "i":
        return "%i"
    if op == "pi":
        return "%pi"
    if op == "neg":
        return f"(-({to_maxima_str(a[0])}))"
    if op == "add":
        return f"({to_maxima_str(a[0])} + {to_maxima_str(a[1])})"
    if op == "sub":
        return f"({to_maxima_str(a[0])} - {to_maxima_str(a[1])})"
    if op == "mul":
        return f"({to_maxima_str(a[0])} * {to_maxima_str(a[1])})"
    if op == "div":
        return f"({to_maxima_str(a[0])} / {to_maxima_str(a[1])})"
    if op == "pow_int":
        return f"(({to_maxima_str(a[0])}) ^ ({a[1]}))"
    if op == "pow_rat":
        return f"(({to_maxima_str(a[0])}) ^ (({a[1]})/({a[2]})))"
    if op == "cpow":
        return f"(({to_maxima_str(a[0])}) ^ ({to_maxima_str(a[1])}))"
    max_fn = {
        "sqrt": "sqrt", "exp": "exp", "log": "log", "arg": "carg", "abs": "cabs",
        "conj": "conjugate", "re": "realpart", "im": "imagpart",
        "sin": "sin", "cos": "cos", "tan": "tan",
        "asin": "asin", "acos": "acos", "atan": "atan",
        "sinh": "sinh", "cosh": "cosh", "tanh": "tanh",
        "asinh": "asinh", "acosh": "acosh", "atanh": "atanh",
    }
    if op in max_fn:
        return f"{max_fn[op]}({to_maxima_str(a[0])})"
    raise ValueError(f"Unsupported op for Maxima: {op}")


def to_fricas_str(e: Expr) -> str:
    op, a = e.op, e.args
    if op == "var":
        return a[0]
    if op == "int":
        return f"({a[0]})"
    if op == "rat":
        return f"(({a[0]})/({a[1]}))"
    if op == "i":
        return "%i"
    if op == "pi":
        return "%pi"
    if op == "neg":
        return f"(-({to_fricas_str(a[0])}))"
    if op == "add":
        return f"({to_fricas_str(a[0])} + {to_fricas_str(a[1])})"
    if op == "sub":
        return f"({to_fricas_str(a[0])} - {to_fricas_str(a[1])})"
    if op == "mul":
        return f"({to_fricas_str(a[0])} * {to_fricas_str(a[1])})"
    if op == "div":
        return f"({to_fricas_str(a[0])} / {to_fricas_str(a[1])})"
    if op == "pow_int":
        return f"(({to_fricas_str(a[0])}) ^ ({a[1]}))"
    if op == "pow_rat":
        return f"(({to_fricas_str(a[0])}) ^ (({a[1]})/({a[2]})))"
    if op == "cpow":
        return f"exp(({to_fricas_str(a[1])}) * log({to_fricas_str(a[0])}))"
    fri_fn = {
        "sqrt": "sqrt", "exp": "exp", "log": "log",
        "sin": "sin", "cos": "cos", "tan": "tan",
        "asin": "asin", "acos": "acos", "atan": "atan",
        "sinh": "sinh", "cosh": "cosh", "tanh": "tanh",
        "asinh": "asinh", "acosh": "acosh", "atanh": "atanh",
    }
    if op in fri_fn:
        return f"{fri_fn[op]}({to_fricas_str(a[0])})"
    raise ValueError(f"Unsupported op for FriCAS: {op}")


def to_giac_str(e: Expr) -> str:
    op, a = e.op, e.args
    if op == "var":
        return a[0]
    if op == "int":
        return f"({a[0]})"
    if op == "rat":
        return f"(({a[0]})/({a[1]}))"
    if op == "i":
        return "i"
    if op == "pi":
        return "pi"
    if op == "neg":
        return f"(-({to_giac_str(a[0])}))"
    if op == "add":
        return f"({to_giac_str(a[0])} + {to_giac_str(a[1])})"
    if op == "sub":
        return f"({to_giac_str(a[0])} - {to_giac_str(a[1])})"
    if op == "mul":
        return f"({to_giac_str(a[0])} * {to_giac_str(a[1])})"
    if op == "div":
        return f"({to_giac_str(a[0])} / {to_giac_str(a[1])})"
    if op == "pow_int":
        return f"(({to_giac_str(a[0])}) ^ ({a[1]}))"
    if op == "pow_rat":
        return f"(({to_giac_str(a[0])}) ^ (({a[1]})/({a[2]})))"
    if op == "cpow":
        return f"(({to_giac_str(a[0])}) ^ ({to_giac_str(a[1])}))"
    giac_fn = {
        "sqrt": "sqrt", "exp": "exp", "log": "ln", "arg": "arg", "abs": "abs",
        "conj": "conj", "re": "re", "im": "im",
        "sin": "sin", "cos": "cos", "tan": "tan",
        "asin": "asin", "acos": "acos", "atan": "atan",
        "sinh": "sinh", "cosh": "cosh", "tanh": "tanh",
        "asinh": "asinh", "acosh": "acosh", "atanh": "atanh",
    }
    if op in giac_fn:
        return f"{giac_fn[op]}({to_giac_str(a[0])})"
    raise ValueError(f"Unsupported op for Giac: {op}")
