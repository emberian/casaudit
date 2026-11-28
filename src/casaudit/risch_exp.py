"""Decide elementary integrability of  sum_j a_j(x) * exp(j*g(x))  and emit Lean certificates.

Class: g a nonconstant polynomial over Q, j ranging over a finite set of nonzero integers,
a_j rational functions over Q.  By `CasAudit.Liouville.no_elementary_of_laurent_sum` and
`laurent_sum_antiderivative` the integrand has an elementary antiderivative (in a tower with
no new constants over k(x, exp g)) iff every Risch equation  y' + j g' y = a_j  has a solution
y in k(x).  `decide_rde` settles one equation and returns one of three certificates, whose
polynomial identities are re-checked here and then checked again by the Lean kernel:

  Solution    y = P/Q
  SimplePole  the right side has a pole of order exactly one
  Degree      y = P/Q is forced with Q from gcd(D, D'), and R P' + M P = A has no polynomial
              solution because the unique candidate leaves a remainder of degree < deg M

Nothing in this file is trusted by the Lean side.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from math import lcm

import sympy as sp

x = sp.Symbol("x")
QQ = sp.QQ


def P_(e) -> sp.Poly:
    return sp.Poly(e, x, domain=QQ)


def _den_lcm(*polys: sp.Poly) -> int:
    out = 1
    for p in polys:
        for c in p.all_coeffs():
            out = lcm(out, int(sp.Rational(c).q))
    return out


def _int_bezout(a: sp.Poly, b: sp.Poly):
    """u, v in Z[x] and a positive integer c with u*a + v*b = c.  Requires gcd(a, b) = 1."""
    s, t, h = sp.gcdex(a, b)
    if h.degree() != 0:
        raise ValueError("not coprime")
    s, t = P_(s.as_expr() / h.LC()), P_(t.as_expr() / h.LC())
    c = _den_lcm(s, t)
    return s * c, t * c, c


def _nonroot(p: sp.Poly) -> int:
    for r in (0, 1, -1, 2, -2, 3, -3, 4, 5, 6, 7):
        if p.eval(r) != 0:
            return r
    raise ValueError("no small non-root")


@dataclass
class Solution:
    S: sp.Poly
    A: sp.Poly
    D: sp.Poly
    P: sp.Poly
    Q: sp.Poly
    kind: str = "solution"

    def check(self):
        P, Q, S, A, D = self.P, self.Q, self.S, self.A, self.D
        assert D * (P.diff() * Q - P * Q.diff() + S * P * Q) == A * Q**2
        assert not Q.is_zero and not D.is_zero

    def y(self):
        return sp.cancel(self.P.as_expr() / self.Q.as_expr())


@dataclass
class SimplePole:
    S: sp.Poly
    A: sp.Poly
    D: sp.Poly
    ps: sp.Poly
    E: sp.Poly
    b1: tuple
    b2: tuple
    b3: tuple
    kind: str = "simple_pole"

    def check(self):
        ps, E, A, D = self.ps, self.E, self.A, self.D
        assert D == ps * E and ps.degree() > 0
        for (u, v, c), other in ((self.b1, ps.diff()), (self.b2, E), (self.b3, A)):
            assert u * ps + v * other == P_(c) and c > 0


@dataclass
class Degree:
    S: sp.Poly
    A: sp.Poly
    D: sp.Poly
    Q: sp.Poly
    R: sp.Poly
    T: sp.Poly
    M: sp.Poly
    P0: sp.Poly
    rho: sp.Poly
    u: sp.Poly
    v: sp.Poly
    c0: int
    c: int
    kind: str = "degree"

    def check(self):
        S, A, D, Q, R, T, M, P0, rho = (self.S, self.A, self.D, self.Q, self.R, self.T,
                                         self.M, self.P0, self.rho)
        assert P_(self.c0) * Q == self.u * D + self.v * D.diff() and self.c0 > 0
        assert D == Q * R and Q.diff() * R == T * Q and M == S * R - T
        assert R.degree() <= M.degree() and not rho.is_zero and rho.degree() < M.degree()
        assert R * P0.diff() + M * P0 == P_(self.c) * A + rho and self.c > 0


def decide_rde(S: sp.Poly, a) -> Solution | SimplePole | Degree:
    """Decide  y' + S y = a  over Q(x), for a nonzero polynomial S and a nonzero a."""
    if S.is_zero:
        raise ValueError("S = 0 is integration in the base field, not this procedure")
    num, den = sp.fraction(sp.cancel(sp.together(a)))
    A, D = P_(num), P_(den)
    cl = lcm(_den_lcm(A), _den_lcm(D))
    A, D = A * cl, D * cl
    g = sp.gcd(A, D)
    A, D = A.exquo(g), D.exquo(g)
    if D.LC() < 0:
        A, D = -A, -D
    cont, factors = D.sqf_list()
    ps = P_(1)
    for p, e in factors:
        if e == 1:
            ps *= p
    if ps.degree() > 0:
        E = D.exquo(ps)
        cert = SimplePole(S, A, D, ps, E, _int_bezout(ps, ps.diff()),
                          _int_bezout(ps, E), _int_bezout(ps, A))
        cert.check()
        return cert
    Q, R = P_(1), P_(cont)
    for p, e in factors:
        Q *= p ** (e - 1)
        R *= p
    s, t, h = sp.gcdex(D, D.diff())
    # h is the monic gcd, equal to Q / lc(Q)
    s, t = P_(s.as_expr() * Q.LC() / h.LC()), P_(t.as_expr() * Q.LC() / h.LC())
    assert s * D + t * D.diff() == Q
    c0 = _den_lcm(s, t)
    u, v = s * c0, t * c0
    T = (Q.diff() * R).exquo(Q)
    M = S * R - T
    dM = M.degree()
    Pcand, rem = P_(0), A
    while not rem.is_zero and rem.degree() >= dM:
        i = rem.degree() - dM
        term = P_(rem.LC() / M.LC() * x**i)
        Pcand += term
        rem -= R * term.diff() + M * term
    if rem.is_zero:
        cq = _den_lcm(Pcand)
        cert = Solution(S, A, D, Pcand * cq, Q * cq)
        cert.check()
        return cert
    c = _den_lcm(Pcand)
    cert = Degree(S, A, D, Q, R, T, M, Pcand * c, -rem * c, u, v, c0, c)
    cert.check()
    return cert


@dataclass
class Instance:
    name: str
    gprime: sp.Poly                      # g'
    g: sp.Expr
    terms: dict                          # j -> a_j (sympy expression in x)
    certs: dict = field(default_factory=dict)

    def integrand(self):
        return sum(a * sp.exp(j * self.g) for j, a in self.terms.items())

    def decide(self):
        self.certs = {j: decide_rde(P_(j) * self.gprime, a) for j, a in self.terms.items()}
        return self

    @property
    def elementary(self) -> bool:
        return all(c.kind == "solution" for c in self.certs.values())

    def antiderivative(self):
        assert self.elementary
        return sum(c.y() * sp.exp(j * self.g) for j, c in self.certs.items())


# ---------------------------------------------------------------- Lean emission

def lean_poly(p: sp.Poly) -> str:
    """An integer-coefficient polynomial as a Lean term of type k[X]."""
    if p.is_zero:
        return "(0 : k[X])"
    out = []
    for (i,), c in p.terms():
        c = int(c)
        mag = abs(c)
        if i == 0:
            body = str(mag)
        else:
            mon = "X" if i == 1 else f"X ^ {i}"
            body = mon if mag == 1 else f"{mag} * {mon}"
        out.append(("-" if c < 0 else "+", body))
    s = ("-" if out[0][0] == "-" else "") + out[0][1]
    for sign, body in out[1:]:
        s += f" {sign} {body}"
    return f"({s} : k[X])"


def _num(r: int) -> str:
    return f"({r} : k)"


def _ne_zero(p: sp.Poly) -> str:
    return f"(ne_zero_of_eval {_num(_nonroot(p))} (by norm_num))"


def _ite(entries: list[tuple[int, str]]) -> str:
    body = "0"
    for j, val in reversed(entries):
        body = f"if j = {j} then {val} else {body}"
    return f"(fun j : ℤ => {body})"


def _ite_rw(pos: int) -> str:
    return ", ".join(["ite_eq_right (by decide)"] * pos + ["ite_eq_left rfl"])


def _frac(A: sp.Poly, D: sp.Poly) -> str:
    return f"ι {lean_poly(A)} / ι {lean_poly(D)}"


def _obstruction(cert) -> str:
    S, A, D = lean_poly(cert.S), lean_poly(cert.A), lean_poly(cert.D)
    if cert.kind == "simple_pole":
        (u1, v1, c1), (u2, v2, c2), (u3, v3, c3) = cert.b1, cert.b2, cert.b3
        ps = cert.ps
        return (
            f"rde_unsolvable_of_simple_pole {S} {A} {D}\n"
            f"      {lean_poly(ps)} {lean_poly(cert.E)}\n"
            f"      {lean_poly(u1)} {lean_poly(v1)} {lean_poly(u2)} {lean_poly(v2)}\n"
            f"      {lean_poly(u3)} {lean_poly(v3)} {c1} {c2} {c3}\n"
            f"      (by norm_num) (by norm_num) (by norm_num) {_ne_zero(cert.D)}\n"
            f"      (by rw [show {lean_poly(ps)}.natDegree = {ps.degree()} by compute_degree!]; norm_num)\n"
            f"      (by poly_id) (by poly_id) (by poly_id) (by poly_id)"
        )
    dM, drho = cert.M.degree(), cert.rho.degree()
    return (
        f"rde_unsolvable_of_degree {S} {A} {D}\n"
        f"      {lean_poly(cert.Q)} {lean_poly(cert.R)} {lean_poly(cert.T)} {lean_poly(cert.M)}\n"
        f"      {lean_poly(cert.P0)} {lean_poly(cert.rho)} {lean_poly(cert.u)} {lean_poly(cert.v)}\n"
        f"      {cert.c0} {cert.c} {dM} {drho}\n"
        f"      (by norm_num) {_ne_zero(cert.D)}\n"
        f"      (by poly_id) (by poly_id) (by poly_id) (by poly_id)\n"
        f"      (by compute_degree!) (by poly_deg_le) (by poly_deg_le) (by norm_num)\n"
        f"      {_ne_zero(cert.rho)} (by poly_id)"
    )


def emit_instance(inst: Instance) -> str:
    js = list(inst.terms)
    J = "({" + ", ".join(str(j) for j in js) + "} : Finset ℤ)"
    alpha = _ite([(j, _frac(inst.certs[j].A, inst.certs[j].D)) for j in js])
    gp = lean_poly(inst.gprime)
    show = lambda e: sp.sstr(e).replace("**", "^")  # noqa: E731
    doc = f"/-- `∫ {show(inst.integrand())} dx`, with `t = exp({show(inst.g)})`: "
    head = "    letI := exponentialDifferential k (ι " + gp + ")\n"
    if inst.elementary:
        ys = _ite([(j, _frac(inst.certs[j].P, inst.certs[j].Q)) for j in js])
        prim = show(inst.antiderivative())
        cases = []
        for pos, j in enumerate(js):
            c = inst.certs[j]
            cases.append(
                f"  · rw [{_ite_rw(pos)}, {_ite_rw(pos)}]\n"
                f"    rw [rde_scale k ({j}) {gp} {lean_poly(c.S)} (by poly_id)]\n"
                f"    exact rde_solution {lean_poly(c.S)} {lean_poly(c.A)} {lean_poly(c.D)}\n"
                f"      {lean_poly(c.P)} {lean_poly(c.Q)} {_ne_zero(c.Q)} {_ne_zero(c.D)} (by poly_id)"
            )
        pat = " | ".join(["rfl"] * len(js))
        return (
            f"{doc}elementary, with primitive `{prim}`. -/\n"
            f"theorem {inst.name} :\n{head}"
            f"    (∑ j ∈ {J}, RatFunc.C ({ys} j) *\n"
            f"        (RatFunc.X : RatFunc (RatFunc k)) ^ j)′ =\n"
            f"      ∑ j ∈ {J}, RatFunc.C ({alpha} j) *\n"
            f"        (RatFunc.X : RatFunc (RatFunc k)) ^ j := by\n"
            f"  refine exp_poly_antiderivative k {gp} _ _ _ ?_\n"
            f"  intro j hj\n"
            f"  simp only [{'Finset.mem_insert, ' if len(js) > 1 else ''}Finset.mem_singleton] at hj\n"
            f"  rcases hj with {pat}\n" + "\n".join(cases) + "\n"
        )
    pos, j0 = next((p, j) for p, j in enumerate(js) if inst.certs[j].kind != "solution")
    c = inst.certs[j0]
    m = max(0, -min(js))
    return (
        f"{doc}no elementary primitive ({c.kind.replace('_', ' ')} obstruction at `j = {j0}`). -/\n"
        f"theorem {inst.name} :\n{head}"
        f"    ∀ {{K : Type v}} [Field K] [Differential K] [Algebra (RatFunc (RatFunc k)) K],\n"
        f"      IsElementaryExtension (RatFunc (RatFunc k)) K →\n"
        f"      ¬ ∃ w : K, w′ = algebraMap (RatFunc (RatFunc k)) K\n"
        f"        (∑ j ∈ {J}, RatFunc.C ({alpha} j) *\n"
        f"          (RatFunc.X : RatFunc (RatFunc k)) ^ j) := by\n"
        f"  refine exp_poly_no_elementary k {gp} {_ne_zero(inst.gprime)} _ _ {m}\n"
        f"    (by decide) (j₀ := {j0}) (by decide) (by decide) ?_\n"
        f"  rw [{_ite_rw(pos)}]\n"
        f"  rw [rde_scale k ({j0}) {gp} {lean_poly(c.S)} (by poly_id)]\n"
        f"  exact {_obstruction(c)}\n"
    )


LEAN_HEADER = """import CasAudit.Liouville.ExpPoly
import CasAudit.Liouville.CertTactics

/-! # Generated certificates: {title}

Written by `repros/risch_family.py`; do not edit. Each theorem is the kernel-checked
verdict of the decision procedure in `src/casaudit/risch_exp.py` for one integrand. -/

noncomputable section
namespace CasAudit.Liouville.Generated
open Differential Polynomial CasAudit.Liouville
attribute [local instance 2000] Ring.toIntAlgebra
universe u v
variable (k : Type u) [Field k] [CharZero k]
local instance {inst} : Differential (RatFunc k) := ordinary k
local notation "ι" => algebraMap k[X] (RatFunc k)

"""


def emit_file(title: str, modname: str, instances: list[Instance]) -> str:
    body = "\n".join(emit_instance(i) for i in instances)
    return (LEAN_HEADER.format(title=title, inst=f"ordinary{modname}") + body
            + "\nend CasAudit.Liouville.Generated\n")
