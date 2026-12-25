#!/usr/bin/env python3
"""The bindings of the catalogue (ADR 0095): an untrusted script that
writes the section of the certificate the catalogue's check reads.

What the catalogue checks. The required set of four clauses of the hash
relation (Bits, Chain, Zero_Tail and Length of src/mdoc_relation-hash.ads)
is computed from the relation's layout of the inputs and from upstream's
gadget code at 0d92f80c, in the order of scripts/values-check.py, the
required set of register row V15, with the item's two SHA-256 blocks
added to the chain's 40 in the same loops (ADR 0099), as
Catalogue_Hash.Run makes them. Each template is run over polynomials
in the circuit's variables. At each binding point the certificate gives
a declared variable or none:

- a binding point is after each product the template writes, and before
  each operand of a product that is not a short linear form (at most
  MAX_FORM variables, each of degree 1); a product by a constant is a
  scaling, not a product, and has no binding point;
- in the plucker's powers of an element x (powers_of_x), only x, x^2
  and x^4 are binding points: the other powers are never bound, so they
  are no points, neither after their product nor as an operand (the
  registered circuit holds no variable for them; a point that is none
  and no point carry the same expression, so the claims are the same);
- with a variable w, the step's claim is that w equals the template's
  value; the value is then w;
- with none, the value stays the template's expression, carried into the
  steps that read it.

For each required assertion P, the certificate names the circuit's
assertion term A that realises it: P = c A for a constant c other than
zero, which the check computes (below).

The check of a claim (Catalogue_Unfolding). The difference is unfolded:
while it is not zero, its highest declared variable is replaced by that
variable's form (its slots, as the walk computes them), every occurrence,
by passes of one occurrence per term; that is one substitution. It holds
when the difference becomes zero within the limits: MAX_CLAIM_TERMS
terms with a coefficient not zero after each substitution, MAX_TERMS
terms during a pass, MAX_DEGREE variables in a monomial,
MAX_SUBSTITUTIONS substitutions.

The constant c of an assertion. P and A are unfolded together by the
same rule, the highest declared variable of either first, until the
highest monomial of A (its variables compared from the highest down) is
a monomial of P; c is the ratio of the two coefficients. Then P - c A is
checked as a claim.

What this script does:
- reads the circuit, computes the declared variables and their slots as
  scripts/census.py does (the walk's rule, ADR 0093);
- evaluates every variable at the two points of scripts/values-check.py;
- runs the templates; binds each point by value (a declared variable
  with the same values at both points) and checks the claim exactly,
  falling back to none when it does not hold;
- names, for each required assertion, the first circuit assertion
  proportional to it by value for which the exact check holds;
- writes the certificate: census.py's walk part, then the section.

Nothing here is trusted. The values only choose; the verdict of every
claim is the exact unfolding, which the proved check repeats. A wrong
binding makes the check refuse; it cannot make it accept.

Run from the repository root:
  python3 -I scripts/bindings.py CIRCUIT.lfc2 --certificate OUT [--json STATS]
  python3 -I scripts/bindings.py CIRCUIT.lfc2 --compare CERT
With --compare, the certificate is computed and compared byte for byte
with CERT; the exit status is 0 when they are equal.
"""

import argparse
import hashlib
import importlib.util
import json
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "tests" / "vectors"))
import gen_circuit_vectors as cv  # noqa: E402


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


VC = _load("values_check", HERE / "values-check.py")
CENSUS = _load("census", HERE / "census.py")
FLD = cv.FIELDS["gf2_128"]
mul = VC.mul
inv = VC.inv

# The limits of the check (ADR 0095, the table of limits; the instances
# Catalogue_Polynomials_GF2_128 and Catalogue_Unfolding_GF2_128), and the
# form bound of the walk (ADR 0093).
MAX_FORM = 3
MAX_CLAIM_TERMS = 15_300
MAX_TERMS = 2 ** 15
MAX_DEGREE = 18
MAX_SUBSTITUTIONS = 20
MAX_BINDINGS = 2 ** 23        # ADR 0099
MAX_REQUIRED = 2 ** 19

# The item and its two block traces in the private inputs
# (src/mdoc_relation-hash.ads W_Item, W_Item_Blocks).
W_ITEM, W_ITEM_BLOCKS = 80_040, 81_064


class Refused(Exception):
    """A claim the check refuses, with the status it would give."""


# ------------------------------------------------------------- polynomials
# A polynomial is a dict from a monomial, a sorted tuple of variables
# (repetitions for powers, () the constant), to a coefficient not zero.

def padd(p, q):
    r = dict(p)
    for m, c in q.items():
        v = r.get(m, 0) ^ c
        if v:
            r[m] = v
        else:
            r.pop(m, None)
    return r


def pscale(k, p):
    if k == 0:
        return {}
    if k == 1:
        return p
    return {m: mul(k, c) for m, c in p.items()}


def pmul(p, q):
    r = {}
    for ma, ca in p.items():
        for mb, cb in q.items():
            m = tuple(sorted(ma + mb))
            v = r.get(m, 0) ^ mul(ca, cb)
            if v:
                r[m] = v
            else:
                r.pop(m, None)
    return r


def mkey(m):
    """The order of monomials: their variables from the highest down,
    compared in turn; a monomial that is a prefix of another is lower."""
    return tuple(sorted(m, reverse=True))


# ------------------------------------------------------------- the circuit

class Circuit:
    """The declared variables and their slots, and the assertion terms,
    as the walk computes them (scripts/census.py, ADR 0093)."""

    def __init__(self, data):
        st, circ, _, ident = cv.read_lfc2(FLD, data)
        if st != "ok":
            raise SystemExit("bindings: the reader refuses the file: %s" % st)
        self.data = data
        self.ident = ident
        self.ninput = n = circ["ninput"]
        layers = circ["layers"]
        prev = [{(): 1}] + [{(i,): 1} for i in range(1, n)]
        self.forms = []          # slots ((a, b), c) of variable n + i, zeros kept
        self.asserts = {}        # term number -> its product of meanings
        term = 0
        for j in range(len(layers) - 1, -1, -1):
            _, _, terms = layers[j]
            nv = circ["noutput"] if j == 0 else layers[j - 1][1]
            slots = [dict() for _ in range(nv)]
            for g, h0, h1, k in terms:
                term += 1
                a, b = prev[h1], prev[h0]
                if k == 0:
                    self.asserts[term] = pmul(a, b)
                    continue
                s = slots[g]
                for ma, ca in a.items():
                    kca = mul(k, ca)
                    for mb, cb in b.items():
                        key = tuple(sorted(ma + mb))
                        key = (0,) * (2 - len(key)) + key
                        s[key] = s.get(key, 0) ^ mul(kca, cb)
            cur = []
            for g in range(nv):
                q = slots[g]
                linear = all(a == 0 for a, _ in q)
                nvars = len([1 for a, b in q if b != 0])
                if linear and nvars <= MAX_FORM:
                    # The meaning keeps its zero coefficients, as the
                    # walk's does, so that the slots are the walk's.
                    cur.append({(() if b == 0 else (b,)): c
                                for (a, b), c in q.items()})
                else:
                    self.forms.append(list(q.items()))
                    cur.append({(n + len(self.forms) - 1,): 1})
            prev = cur
        self.nvar = n + len(self.forms)

    def form_poly(self, u):
        """Variable u's slots as a list of (monomial, coefficient), zero
        coefficients kept, as the table of forms holds them."""
        out = []
        for (a, b), c in self.forms[u - self.ninput]:
            out.append((tuple(z for z in (a, b) if z), c))
        return out


# --------------------------------------------------------- the unfolding

class Stats:
    def __init__(self):
        self.max_terms = 0       # nonzero terms after a substitution
        self.max_transient = 0   # terms during a pass
        self.max_degree = 0
        self.max_subs = 0
        self.subs = 0
        self.claims = Counter()
        self.worst = {}

    def note(self, what, value, label):
        if value > getattr(self, what):
            setattr(self, what, value)
            self.worst[what] = (value, label)


def substitute(C, p, u, st, label):
    """Every occurrence of u in p replaced by u's form, by passes of one
    occurrence per term (Catalogue_Unfolding.Substitute_All)."""
    f = C.form_poly(u)
    for _ in range(MAX_DEGREE):
        if not any(u in m for m in p):
            return p
        out = {}
        for m, c in p.items():
            if u not in m:
                out[m] = out.get(m, 0) ^ c
            else:
                i = m.index(u)
                rest = m[:i] + m[i + 1:]
                for fm, fc in f:
                    if len(rest) + len(fm) > MAX_DEGREE:
                        raise Refused("claim_too_deep")
                    mm = tuple(sorted(rest + fm))
                    out[mm] = out.get(mm, 0) ^ mul(c, fc)
            # The capacity counts every term of the pass, a carried one
            # and one whose coefficient cancelled included, as
            # Catalogue_Polynomials.Add_Term does.
            if len(out) > MAX_TERMS:
                raise Refused("claim_too_large")
        st.note("max_transient", len(out), label)
        p = {m: c for m, c in out.items() if c}
    return p


def unfold(C, d, st, label):
    """The verdict of Catalogue_Unfolding.Unfold on the difference d: the
    number of substitutions, or Refused with the status."""
    if len(d) > MAX_CLAIM_TERMS:
        raise Refused("claim_too_large")
    for k in range(MAX_SUBSTITUTIONS + 1):
        if not d:
            return k
        if k == MAX_SUBSTITUTIONS:
            raise Refused("too_many_substitutions")
        # A difference that is only a constant has no variable at all.
        h = max((z for m in d for z in m), default=-1)
        if h < C.ninput or h >= C.nvar:
            raise Refused("claim_mismatch")
        d = substitute(C, d, h, st, label)
        if len(d) > MAX_CLAIM_TERMS:
            raise Refused("claim_too_large")
        st.note("max_terms", len(d), label)
        if d:
            st.note("max_degree", max(len(m) for m in d), label)
    return MAX_SUBSTITUTIONS


def assertion_constant(C, p, a, st, label):
    """c with P = c A, from one coefficient after P and A are unfolded
    together (the docstring); Refused when no monomial of A meets P."""
    k = 0
    while True:
        if not a:
            raise Refused("claim_mismatch")
        m = max(a, key=mkey)
        if m in p:
            return mul(p[m], inv(a[m]))
        us = [z for mm in list(p) + list(a) for z in mm if z >= C.ninput]
        if not us or k == MAX_SUBSTITUTIONS:
            raise Refused("claim_mismatch")
        u = max(us)
        p = substitute(C, p, u, st, label)
        a = substitute(C, a, u, st, label)
        k += 1


# -------------------------------------------------- the engine of values
# A value is (polynomial, v0, v1): the template's polynomial over the
# circuit's variables and its values at the two points.

class Engine:
    def __init__(self, C):
        self.C = C
        self.st = Stats()
        self.bindings = []       # the section: a variable or None per point
        self.asserts = []        # the section: a term per required assertion
        n = C.ninput
        pts = VC.points(C.data, n)
        self.val = [list(p) for p in pts]
        for v in range(n, C.nvar):
            for val in self.val:
                s = 0
                for (a, b), c in C.forms[v - n]:
                    x = c
                    if a:
                        x = mul(x, val[a])
                    if b:
                        x = mul(x, val[b])
                    s ^= x
                val.append(s)
        self.byval = {}
        for v in range(n, C.nvar):
            self.byval.setdefault((self.val[0][v], self.val[1][v]), v)
        self.aindex = {}
        for t, a in C.asserts.items():
            a0, a1 = self.peval(a)
            if a0:
                self.aindex.setdefault(mul(a1, inv(a0)), []).append(t)
        self.where = ""
        self.fallbacks = Counter()

    def peval(self, p):
        out = []
        for val in self.val:
            s = 0
            for m, c in p.items():
                x = c
                for z in m:
                    x = mul(x, val[z])
                s ^= x
            out.append(s)
        return out

    # values
    def const(self, c):
        return ({(): c} if c else {}, c, c)

    def var(self, v):
        if v == 0:
            return self.const(1)
        return ({(v,): 1}, self.val[0][v], self.val[1][v])

    def add(self, x, y):
        return (padd(x[0], y[0]), x[1] ^ y[1], x[2] ^ y[2])

    def scale(self, k, x):
        return (pscale(k, x[0]), mul(k, x[1]), mul(k, x[2]))

    @staticmethod
    def is_const(x):
        return all(m == () for m in x[0])

    @staticmethod
    def short(p):
        return (all(len(m) <= 1 for m in p)
                and sum(1 for m in p if m) <= MAX_FORM)

    # the binding points
    def point(self, x, label):
        """One binding point: a declared variable with the same values,
        whose claim holds, or none."""
        if len(self.bindings) == MAX_BINDINGS:
            raise SystemExit("bindings: more than MAX_BINDINGS points")
        w = self.byval.get((x[1], x[2]))
        if w is None or x[0] == {(w,): 1}:
            self.bindings.append(None)
            return x
        d = padd({(w,): 1}, x[0])
        lab = self.where + " | " + label
        try:
            k = unfold(self.C, d, self.st, lab)
        except Refused as r:
            self.fallbacks[r.args[0]] += 1
            self.bindings.append(None)
            return x
        self.st.note("max_subs", k, lab)
        self.st.subs += k
        self.st.claims["step"] += 1
        self.bindings.append(w)
        return self.var(w)

    def times(self, x, y, label, points=(True, True, True)):
        """A product the template writes: a scaling when one side is a
        constant; otherwise the operands' points, then the product's.
        points says which of the three (operand x, operand y, product)
        the template makes binding points; a step that is never bound
        has none."""
        if self.is_const(x):
            return self.scale(x[0].get((), 0), y)
        if self.is_const(y):
            return self.scale(y[0].get((), 0), x)
        if points[0] and not self.short(x[0]):
            x = self.point(x, label + " (operand)")
        if points[1] and not self.short(y[0]):
            y = self.point(y, label + " (operand)")
        r = (pmul(x[0], y[0]), mul(x[1], y[1]), mul(x[2], y[2]))
        return self.point(r, label) if points[2] else r

    def assert0(self, x, label):
        """A required assertion: the circuit's term that realises it."""
        p = x[0]
        if not p:
            self.st.claims["trivial"] += 1
            return
        if self.is_const(x):
            raise SystemExit("bindings: a required assertion is a constant "
                             "other than zero: %s" % label)
        if len(self.asserts) == MAX_REQUIRED:
            raise SystemExit("bindings: more than MAX_REQUIRED assertions")
        lab = self.where + " | " + label
        cands = self.aindex.get(mul(x[2], inv(x[1]))) if x[1] else None
        for t in cands or ():
            a = self.C.asserts[t]
            try:
                c = assertion_constant(self.C, p, a, self.st, lab)
                k = unfold(self.C, padd(p, pscale(c, a)), self.st, lab)
            except Refused:
                continue
            self.st.note("max_subs", k, lab)
            self.st.subs += k
            self.st.claims["assertion"] += 1
            self.asserts.append(t)
            return
        raise SystemExit("bindings: no assertion of the circuit realises "
                         "%s" % lab)


# ------------------------------------------------------------ the templates
# Upstream's functions at 0d92f80c, as the code writes them, over the
# engine's values in the standard basis (logic.h 112 to 128: a BitW is
# c0 + c1 x, here its value). The line numbers are those of the files
# at that commit.

class Logic:
    """lib/circuits/logic/logic.h."""

    def __init__(self, E):
        self.E = E

    def bit(self, b):                       # bit, 225 to 227
        return self.E.const(1 if b else 0)

    def vbit(self, n, x):                   # vbit, 778 to 784
        return [self.bit((x >> i) & 1) for i in range(n)]

    def lnot(self, x):                      # lnot, 236 to 242: 1 - x
        return self.E.add(self.E.const(1), x)

    def land(self, a, b, label="land"):     # land, 244 to 247: a b
        return self.E.times(a, b, label)

    def lxor(self, a, b):                   # lxor, 258 to 263; lxor_aux 1083
        return self.E.add(a, b)

    def lor(self, a, b):                    # lor, 265 to 269
        na = self.lnot(a)
        nab = self.land(na, self.lnot(b), "lor")
        return self.lnot(nab)

    def lor_exclusive(self, a, b):          # lor_exclusive, 278
        return self.E.add(a, b)

    def lCh(self, x, y, z):                 # lCh, 286 to 290
        xy = self.land(x, y, "lCh")
        nx = self.lnot(x)
        return self.lor_exclusive(xy, self.land(nx, z, "lCh"))

    def lMaj(self, x, y, z):                # lMaj, 293 to 299
        p = self.lxor(x, y)
        g = self.land(x, y, "lMaj")
        return self.lor_exclusive(g, self.land(p, z, "lMaj"))

    def mul_range(self, i0, i1, f, label):  # mul over a range, 385 to 396
        if i1 <= i0:
            return self.E.const(1)
        if i1 == i0 + 1:
            return f(i0)
        im = i0 + (i1 - i0) // 2
        lh = self.mul_range(i0, im, f, label)
        rh = self.mul_range(im, i1, f, label)
        return self.E.times(lh, rh, label)

    def eq_reduce(self, i0, i1, a, b):      # eq_reduce, 1226 to 1237
        if i1 <= i0:
            return self.bit(1)
        if i1 == i0 + 1:
            return self.lnot(self.lxor(a[i0], b[i0]))
        im = i0 + (i1 - i0) // 2
        le = self.eq_reduce(i0, im, a, b)
        re = self.eq_reduce(im, i1, a, b)
        return self.land(le, re, "eq_reduce")

    def lt_reduce(self, i0, i1, a, b):      # lt_reduce, 1182 to 1197
        if i1 - i0 > 1:
            im = i0 + (i1 - i0) // 2
            eq0, lt0 = self.lt_reduce(i0, im, a, b)
            eq1, lt1 = self.lt_reduce(im, i1, a, b)
            xeq = self.land(eq1, eq0, "lt_reduce")
            lt0_and_eq1 = self.land(eq1, lt0, "lt_reduce")
            return xeq, self.lor_exclusive(lt1, lt0_and_eq1)
        axb = self.lxor(a[i0], b[i0])
        na = self.lnot(a[i0])
        return self.lnot(axb), self.land(na, b[i0], "lt_reduce")

    def veq(self, a, val):                  # veq, 925 to 932; eq 693
        return self.eq_reduce(0, len(a), a, self.vbit(len(a), val))

    def vlt(self, a, b):                    # vlt, 934 to 937; lt 699 to 708
        if not a:
            return self.bit(0)
        return self.lt_reduce(0, len(a), a, b)[1]

    def vleq(self, a, val):                 # vleq, 952 to 956; leq 710 to 713
        return self.lnot(self.vlt(self.vbit(len(a), val), a))

    def assert0(self, x, label):            # assert0, 187 to 190
        self.E.assert0(x, label)

    def assert1(self, x, label):            # assert1, 192 to 195
        self.assert0(self.lnot(x), label)

    def assert_eq(self, a, b, label):       # assert_eq, 201 to 203
        self.assert0(self.lxor(a, b), label)

    def assert_implies(self, a, b, label):  # assert_implies, 204 to 206
        na = self.lnot(a)                   # limplies, 272 to 275
        self.assert1(self.lor(na, b), label)

    def assert_is_bit(self, v, label):      # assert_is_bit, 218 to 221
        vv = self.E.times(v, v, label)
        self.assert0(self.E.add(v, vv), label)


class BitAdder:
    """BitAdderAux<Logic, 32> over a field of characteristic two,
    lib/circuits/logic/bit_adder.h 93 to 140."""

    def __init__(self, L):
        self.L = L
        self.a2i = []
        a = 2                               # F.x(), 97
        for _ in range(32):                 # 99 to 102
            self.a2i.append(a)
            a = mul(a, a)
        self.a2N = a                        # 103

    def as_field_element(self, v):          # 107 to 113
        E = self.L.E

        def f(i):
            # mux (v[i], alpha^(2^i), 1), logic.h 310 to 315:
            # v alpha^(2^i) + (1 - v) 1
            cif = E.scale(self.a2i[i], v[i])
            ciff = E.add(E.const(1), v[i])
            return E.add(cif, ciff)
        return self.L.mul_range(0, 32, f, "as_field_element")

    def add2(self, a, b):                   # add (EltW, EltW), 115
        return self.L.E.times(a, b, "BitAdder::add")

    def add_words(self, a, b):              # add (BV, BV), 116 to 120
        af = self.as_field_element(a)
        bf = self.as_field_element(b)
        return self.add2(af, bf)

    def add_list(self, words):              # add (vector), 121 to 124
        return self.L.mul_range(0, len(words),
                                lambda i: self.as_field_element(words[i]),
                                "BitAdder::add")

    def assert_eqmod(self, a, b, k, label): # assert_eqmod, 127 to 140
        E = self.L.E
        p = [1]
        for _ in range(1, k):
            p.append(mul(self.a2N, p[-1]))
        aa = self.as_field_element(a)

        def f(i):
            # b - p_i aa: p_i a constant, the product a scaling
            return E.add(b, E.scale(p[i], aa))
        prod = self.L.mul_range(0, k, f, "assert_eqmod")
        self.L.assert0(prod, label)


class Plucker:
    """BitPlucker<Logic, 4>, lib/circuits/logic/bit_plucker.h 104 to 170,
    with Polynomial::eval, lib/algebra/polynomial.h 36 to 67."""

    def __init__(self, L):
        self.L = L
        # The four polynomials, 125 to 138: Lagrange at the points
        # of_scalar (2 i) - of_scalar (15), as scripts/values-check.py.
        polys = VC.plucker_polynomials()
        self.coef = [[0] * 16 for _ in range(4)]
        for k, p in enumerate(polys):
            for d, c in p:
                self.coef[k][d] = c

    BOUND_POWERS = (1, 2, 4)

    def powers_of_x(self, x):               # polynomial.h 36 to 51
        """x^k = x^(k - k/2) x^(k/2) for k = 2 to 15. Only x, x^2 and
        x^4 are binding points; the other powers are never bound."""
        E = self.L.E
        B = self.BOUND_POWERS
        xi = [E.const(1), x]
        for k in range(2, 16):
            a, b = k - k // 2, k // 2
            xi.append(E.times(xi[a], xi[b], "powers_of_x",
                              (a in B, b in B, k in B)))
        return xi

    def bits(self, e):
        """The four bits of pluck (e), 140 to 151, without their
        assertions: P.eval (plucker_[k], e) for k < 4. Polynomial::eval
        computes powers_of_x (16) for each of the four; the four
        computations are products of the same element, and are made
        once."""
        E = self.L.E
        xi = self.powers_of_x(e)
        out = []
        for k in range(4):
            r = E.const(0)                  # polynomial.h 61 to 65
            for i in range(16):
                r = E.add(r, E.scale(self.coef[k][i], xi[i]))
            out.append(r)
        return out

    def pluck(self, e, label):
        """pluck (e), 140 to 151: each bit asserted a bit."""
        out = self.bits(e)
        for v in out:
            self.L.assert_is_bit(v, label)
        return out


def rotr(x, n):                             # vrotr, logic.h 896 to 903
    return [x[(i + n) % 32] for i in range(32)]


class Sha:
    """FlatSHA256Circuit, lib/circuits/sha/flatsha256_circuit.h."""

    K256 = VC.K256
    H_INIT = VC.H_INIT                      # initial_context, 297 to 304

    def __init__(self, L):
        self.L = L
        self.BA = BitAdder(L)

    def shr(self, x, n):                    # vshr, logic.h 870 to 878
        return [x[i + n] if i + n < 32 else self.L.bit(0) for i in range(32)]

    def xor3(self, a, b, c):                # vxor3, logic.h 860 to 866
        L = self.L
        return [L.lxor(L.lxor(a[i], b[i]), c[i]) for i in range(32)]

    def Sigma0(self, x):                    # 306 to 310
        return self.xor3(rotr(x, 2), rotr(x, 13), rotr(x, 22))

    def Sigma1(self, x):                    # 312 to 316
        return self.xor3(rotr(x, 6), rotr(x, 11), rotr(x, 25))

    def sigma0(self, x):                    # 318 to 322
        return self.xor3(rotr(x, 7), rotr(x, 18), self.shr(x, 3))

    def sigma1(self, x):                    # 324 to 328
        return self.xor3(rotr(x, 17), rotr(x, 19), self.shr(x, 10))

    def transform(self, win, H0, outw, oute, outa, H1):
        """assert_transform_block, 91 to 150."""
        L, BA = self.L, self.BA
        w = list(win) + [None] * 48
        for i in range(16, 64):             # 101 to 107
            sw2 = self.sigma1(w[i - 2])
            sw15 = self.sigma0(w[i - 15])
            terms = [sw2, w[i - 7], sw15, w[i - 16]]
            w[i] = outw[i - 16]
            BA.assert_eqmod(w[i], BA.add_list(terms), 4,
                            "schedule %d" % i)
        a, b, c, d, e, f, g, h = H0         # 109 to 116
        for t in range(64):                 # 118 to 138
            s1e = self.Sigma1(e)
            ch = [L.lCh(e[i], f[i], g[i]) for i in range(32)]
            rt = L.vbit(32, self.K256[t])
            t1 = BA.add_list([h, s1e, ch, rt, w[t]])
            sigma0 = BA.as_field_element(self.Sigma0(a))
            vmaj = BA.as_field_element(
                [L.lMaj(a[i], b[i], c[i]) for i in range(32)])
            t2 = BA.add2(sigma0, vmaj)
            h, g, f = g, f, e
            e = oute[t]
            ed = BA.as_field_element(d)
            BA.assert_eqmod(e, BA.add2(t1, ed), 6, "round %d e" % t)
            d, c, b = c, b, a
            a = outa[t]
            BA.assert_eqmod(a, BA.add2(t1, t2), 7, "round %d a" % t)
        fin = [a, b, c, d, e, f, g, h]
        for i in range(8):                  # 142 to 149
            BA.assert_eqmod(H1[i], BA.add_words(H0[i], fin[i]), 2,
                            "H1 %d" % i)


# ---------------------------------------------------------- the required set
# The layout of the inputs is that of src/mdoc_relation-hash.ads, as
# scripts/values-check.py states it (NX, W_*, TRACE). The order of the
# required set is values-check.py's (its function required):
#   Bits; G1, every element of the 40 traces plucked in order; Chain, the
#   40 blocks then assert_hash; Zero_Tail; Length.
# Each element is plucked once, and its bits are the roles the later
# unpacks read (ADR 0095: a port is a fixed position or a role of an
# earlier required instance).

def required(E):
    L = Logic(E)
    P = Plucker(L)
    S = Sha(L)
    NX = VC.NX
    bits_of = {}

    def x(i):
        return E.var(i)

    # Bits (X, W): Logic::input asserts each bit input, logic.h 976 to 980.
    E.where = "Bits"
    for i in VC.bit_positions():
        L.assert_is_bit(x(i), "input")

    # The blocks: the 40 of the signed message's chain, then the item's
    # two, numbered 40 and 41 (ADR 0099), whose traces are attr_sha_
    # (mdoc_hash.h 461 to 466). Run takes all 42 in the same loops.
    all_blocks = VC.MAX_BLOCKS + 2

    def base_of(b):
        if b < VC.MAX_BLOCKS:
            return NX + VC.W_BLOCKS + VC.TRACE * b
        return NX + W_ITEM_BLOCKS + VC.TRACE * (b - VC.MAX_BLOCKS)

    def trace(b):
        # BlockWitness::input, flatsha256_circuit.h 69 to 87.
        base = base_of(b)
        outw = [[base + 8 * k + i for i in range(8)] for k in range(48)]
        oute = [[base + 384 + 16 * k + i for i in range(8)] for k in range(64)]
        outa = [[base + 392 + 16 * k + i for i in range(8)] for k in range(64)]
        h1 = [[base + 1408 + 8 * k + i for i in range(8)] for k in range(8)]
        return outw, oute, outa, h1

    # G1: every element of the blocks' traces plucked, each bit asserted
    # (bit_plucker.h 140 to 151).
    for b in range(all_blocks):
        E.where = "G1 block %d" % b
        base = base_of(b)
        for el in range(base, base + VC.TRACE):
            bits_of[el] = P.pluck(x(el), "pluck")

    def word_of(elems):
        # BitPlucker::unpack, bit_plucker.h 157 to 170: bit 4 i + j of the
        # word is bit j of element i.
        r = []
        for el in elems:
            r += bits_of[el]
        return r[:32]

    def byte(p):
        # The preimage, mdoc_hash.h 287 to 297: the prefix, then in_.
        if p < len(VC.PREFIX):
            return L.vbit(8, VC.PREFIX[p])
        return [x(NX + VC.W_MESSAGE + 8 * (p - len(VC.PREFIX)) + t)
                for t in range(8)]

    def block_byte(b, p):
        # Byte p of block b: the preimage's for the chain; for the item's
        # blocks, attrb_ (mdoc_hash.h 461 to 466).
        if b < VC.MAX_BLOCKS:
            return byte(64 * b + p)
        return [x(NX + W_ITEM + 8 * (64 * (b - VC.MAX_BLOCKS) + p) + t)
                for t in range(8)]

    # Chain: assert_message, flatsha256_circuit.h 192 to 221, the words
    # big-endian (204 and 205), the transform of each block (177 to 187,
    # then 91 to 150). Block 40 starts from the initial state, as block 0.
    for b in range(all_blocks):
        E.where = "Chain block %d" % b
        win = [block_byte(b, 4 * i + 3) + block_byte(b, 4 * i + 2)
               + block_byte(b, 4 * i + 1) + block_byte(b, 4 * i)
               for i in range(16)]
        outw, oute, outa, h1 = trace(b)
        h0 = ([L.vbit(32, v) for v in Sha.H_INIT]
              if b in (0, VC.MAX_BLOCKS)
              else [word_of(w) for w in trace(b - 1)[3]])
        S.transform(win, h0, [word_of(w) for w in outw],
                    [word_of(w) for w in oute], [word_of(w) for w in outa],
                    [word_of(w) for w in h1])

    # Chain: assert_hash, flatsha256_circuit.h 236 to 262. The bits of
    # the selected state are those of pluck, without the assertions that
    # each is a bit, which Chain does not need (as values-check.py).
    E.where = "Chain assert_hash"
    nb = [x(NX + VC.W_COUNT + t) for t in range(8)]
    sel = [[None] * 8 for _ in range(8)]
    for b in range(VC.MAX_BLOCKS):
        bt = L.veq(nb, b + 1)
        h1 = trace(b)[3]
        for i in range(8):
            for k in range(8):
                m = E.times(bt, x(h1[i][k]), "assert_hash mux")
                sel[i][k] = m if b == 0 else E.add(sel[i][k], m)
    for j in range(8):
        hj = []
        for k in range(8):
            hj += P.bits(sel[j][k])
        for k in range(32):
            L.assert_eq(hj[k], x(NX + VC.W_E + (7 - j) * 32 + k),
                        "e is the selected state")

    # Zero_Tail: assert_zero_padding, flatsha256_circuit.h 267 to 278.
    E.where = "Zero_Tail"
    for i in range(VC.MAX_BLOCKS):
        wantzero = L.vleq(nb, i)
        for j in range(64):
            zero = L.veq(byte(64 * i + j), 0)
            L.assert_implies(wantzero, zero, "nb <= i implies a zero byte")

    # Length: find_len, flatsha256_circuit.h 282 to 296, then the checks
    # of extract_vind, mdoc_hash.h 299 to 312.
    E.where = "Length"
    ln = L.vbit(64, 0)
    for i in range(VC.MAX_BLOCKS):
        isblk = L.veq(nb, i + 1)
        ind = 64 * i + 63
        for j in range(64):
            ln[j] = L.lor_exclusive(
                ln[j], L.land(isblk, byte(ind - j // 8)[j % 8], "find_len"))
    for j in range(64):
        L.assert_is_bit(ln[j], "find_len vassert_is_bit")
    for j in list(range(3)) + list(range(15, 64)):
        L.assert0(ln[j], "extract_vind vassert0")


# --------------------------------------------------------------- the output

def zigzag(d):
    return 2 * d if d >= 0 else -2 * d - 1


def section_bytes(bindings, asserts):
    """The section of version 4 (src/circuit_certificates.ads)."""
    out = bytearray(cv.uleb(len(bindings)))
    prev = 0
    for v in bindings:
        if v is None:
            out += cv.uleb(0)
        else:
            out += cv.uleb(1 + zigzag(v - prev))
            prev = v
    out += cv.uleb(len(asserts))
    prev = 0
    for t in asserts:
        out += cv.uleb(zigzag(t - prev))
        prev = t
    return bytes(out)


def certificate(circuit_path, data, bindings, asserts):
    """census.py's certificate with its empty section replaced."""
    st, res = CENSUS.census(data, "gf2_128")
    if st != "ok":
        raise SystemExit("bindings: census.py refuses the circuit: %s" % st)
    walk = res["certificate"]
    if walk[-2:] != b"\x00\x00":
        raise SystemExit("bindings: census.py's certificate does not end "
                         "with an empty section")
    return walk[:-2] + section_bytes(bindings, asserts)


def run(circuit_path):
    t0 = time.time()
    data = Path(circuit_path).read_bytes()
    C = Circuit(data)
    E = Engine(C)
    t1 = time.time()
    required(E)
    t2 = time.time()
    st = E.st
    stats = {
        "circuit_sha256": hashlib.sha256(data).hexdigest(),
        "binding_points": len(E.bindings),
        "bound": sum(1 for v in E.bindings if v is not None),
        "none": sum(1 for v in E.bindings if v is None),
        "required_assertions": len(E.asserts),
        "trivial_assertions": st.claims["trivial"],
        "claims": dict(st.claims),
        "substitutions": st.subs,
        "max_claim_terms": st.max_terms,
        "max_pass_terms": st.max_transient,
        "max_claim_degree": st.max_degree,
        "max_substitutions": st.max_subs,
        "worst": {k: list(v) for k, v in st.worst.items()},
        "fallbacks_to_none": dict(E.fallbacks),
        "seconds": {"index_and_values": round(t1 - t0, 1),
                    "templates_and_claims": round(t2 - t1, 1)},
    }
    return data, E, stats


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("circuit")
    ap.add_argument("--certificate")
    ap.add_argument("--compare")
    ap.add_argument("--json")
    args = ap.parse_args(argv)
    data, E, stats = run(args.circuit)
    cert = certificate(args.circuit, data, E.bindings, E.asserts)
    stats["certificate_bytes"] = len(cert)
    stats["certificate_sha256"] = hashlib.sha256(cert).hexdigest()
    print(json.dumps(stats, indent=1))
    if args.json:
        Path(args.json).write_text(json.dumps(stats, indent=1) + "\n")
    if args.certificate:
        Path(args.certificate).write_bytes(cert)
    if args.compare:
        same = Path(args.compare).read_bytes() == cert
        print("bindings: %s %s the certificate written"
              % (args.compare, "is" if same else "is not"))
        return 0 if same else 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
