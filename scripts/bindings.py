#!/usr/bin/env python3
"""The bindings of the catalogue (ADR 0095): an untrusted script that
writes the section of the certificate the catalogue's check reads.

What the catalogue checks. The required set of four clauses of the hash
relation (Bits, Chain, Zero_Tail and Length of src/mdoc_relation-hash.ads)
is computed from the relation's layout of the inputs and from upstream's
gadget code at 0d92f80c, in the order of scripts/values-check.py, the
required set of register row V15, with the item's two SHA-256 blocks
added to the chain's 40 in the same loops (ADR 0099), as
Catalogue_Hash.Run makes them. The rest of the relation, the MSO part
(G5 to G8 and the MAC), follows in a second run, as Catalogue_Mso.Run
makes it, reading the length's bits 3 to 14 the first run recorded
(Lb, ADR 0099). Each template is run over polynomials in the circuit's
variables. At each binding point the certificate gives a declared
variable or none:

- a binding point is after each product the template writes, and before
  each operand of a product that is not a short linear form (at most
  MAX_FORM variables, each of degree 1); a product by a constant is a
  scaling, not a product, and has no binding point;
- a template may also name a place, a binding point of the third kind
  (ADR 0099, point 6); the MSO part's are listed where it starts;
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
zero, which the check computes (below). A may also be an output of the
circuit, numbered after the terms, whose meaning is the output wire's
times the constant one (ADR 0099, point 7).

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
- names, for each required assertion, the first circuit assertion or
  output proportional to it by value for which the exact check holds;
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

# The rest of the layout the MSO part reads (src/mdoc_relation-hash.ads
# 110 to 148): public inputs, then private ones.
X_VALUE, X_ID_LEN, X_VALUE_LEN, X_NOW, X_AV = 257, 769, 777, 785, 951
W_DPK_X, W_DPK_Y = 256, 512
W_VALID_UNTIL, W_DEVICE_KEY, W_VALUE_DIGESTS = 80_004, 80_016, 80_028
W_SLOTS, W_SLOT_LENGTHS, W_PERM = 84_068, 84_104, 84_152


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
        # The outputs as entries of the table of assertions (ADR 0099,
        # point 7): output G is numbered after the terms, term + 1 + G;
        # its meaning is that of output wire G times the constant one.
        self.outputs = {term + 1 + g: pmul(prev[g], {(): 1})
                        for g in range(circ["noutput"])}

    def entry(self, t):
        """The product of the meanings of entry t: a term or an output."""
        return self.asserts[t] if t in self.asserts else self.outputs[t]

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
        # The terms first, then the outputs: a candidate list keeps the
        # order of the numbers.
        for t, a in list(C.asserts.items()) + list(C.outputs.items()):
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

    def place(self, x, label):
        """A place a template names (ADR 0099, the third kind): a
        binding point when the value is not a short linear form."""
        return x if self.short(x[0]) else self.point(x, label)

    def declared(self, x):
        """The value reads a declared variable."""
        return any(z >= self.C.ninput for m in x[0] for z in m)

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
            a = self.C.entry(t)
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

    def lor(self, a, b, place=None):        # lor, 265 to 269
        """place, when given, names the output a place (ADR 0099)."""
        na = self.lnot(a)
        nab = self.land(na, self.lnot(b), "lor")
        r = self.lnot(nab)
        return self.E.place(r, place) if place else r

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

    def lt_reduce(self, i0, i1, a, b, leaf=None):  # lt_reduce, 1182 to 1197
        """leaf, when given, names the leaf a[i] + b[i] a place, where
        b[i] reads a declared variable (ADR 0099, the third kind)."""
        if i1 - i0 > 1:
            im = i0 + (i1 - i0) // 2
            eq0, lt0 = self.lt_reduce(i0, im, a, b, leaf)
            eq1, lt1 = self.lt_reduce(im, i1, a, b, leaf)
            xeq = self.land(eq1, eq0, "lt_reduce")
            lt0_and_eq1 = self.land(eq1, lt0, "lt_reduce")
            return xeq, self.lor_exclusive(lt1, lt0_and_eq1)
        axb = self.lxor(a[i0], b[i0])
        if leaf and self.E.declared(b[i0]):
            axb = self.E.point(axb, leaf)
        na = self.lnot(a[i0])
        return self.lnot(axb), self.land(na, b[i0], "lt_reduce")

    def veq(self, a, val):                  # veq, 925 to 932; eq 693
        return self.eq_reduce(0, len(a), a, self.vbit(len(a), val))

    def vlt(self, a, b, leaf=None):         # vlt, 934 to 937; lt 699 to 708
        if not a:
            return self.bit(0)
        return self.lt_reduce(0, len(a), a, b, leaf)[1]

    def vlt_const(self, val, b):            # vlt (val, b), 942 to 946
        return self.vlt(self.vbit(len(b), val), b)

    def eq0(self, i0, i1, a):               # eq0, 1213 to 1224
        if i1 <= i0:
            return self.bit(1)
        if i1 == i0 + 1:
            return self.lnot(a[i0])
        im = i0 + (i1 - i0) // 2
        le = self.eq0(i0, im, a)
        re = self.eq0(im, i1, a)
        return self.land(le, re, "eq0")

    def veqmask(self, a, mask, val):        # veqmask, 957 to 969; pack 1087
        r = [self.lxor(a[i], self.bit((val >> i) & 1)) for i in range(len(a))]
        r = [r[i] for i in range(len(a)) if (mask >> i) & 1]
        return self.eq0(0, len(r), r)

    def mux(self, c, t, f):                 # mux, 302 to 307
        """The output is a place (ADR 0099): a routed value."""
        cif = self.land(c, t, "mux")
        nc = self.lnot(c)
        ciff = self.land(nc, f, "mux")
        return self.E.place(self.lor_exclusive(cif, ciff), "mux output")

    def vmux(self, sel, v1, v0):            # vmux, 1027 to 1033
        return [self.mux(sel, v1[i], v0[i]) for i in range(len(v1))]

    def vadd(self, a, b):                   # vadd, 913 to 918
        """parallel_prefix_add, 440 to 443: generic_gp_add, 1136 to 1157,
        with sklansky_scan, 1120 to 1130, and gp_reduce, 1105 to 1109.
        Each bit of the sum is a place (ADR 0099)."""
        w = len(a)
        g, p = [None] * w, [None] * w
        for i in range(w):
            g[i] = self.land(a[i], b[i], "vadd")
            p[i] = self.lxor(a[i], b[i])
        c = list(p)

        def scan(i0, i1):
            if i1 - i0 > 1:
                im = i0 + (i1 - i0) // 2
                scan(i0, im)
                scan(im, i1)
                for i in range(im, i1):
                    g0p1 = self.land(g[im - 1], p[i], "gp_reduce")
                    g[i] = self.lor_exclusive(g[i], g0p1)
                    p[i] = self.land(p[im - 1], p[i], "gp_reduce")
        scan(0, w)
        for i in range(1, w):
            c[i] = self.lxor(c[i], g[i - 1])
        return [self.E.place(v, "vadd output") for v in c]

    def assert_sum(self, c, a, b, label):   # assert_sum, 399 to 425
        w = len(c)
        g, p = [None] * w, [None] * w
        for i in range(w):
            g[i] = self.land(a[i], b[i], "assert_sum")
            p[i] = self.lxor(a[i], b[i])
        self.assert_eq(c[0], p[0], label)
        cy = [None] * w
        for i in range(1, w):
            cy[i - 1] = self.lxor(c[i], p[i])
        self.assert_eq(cy[0], g[0], label)
        for i in range(1, w - 1):
            cyp = self.land(cy[i - 1], p[i], "assert_sum")
            self.assert_eq(cy[i], self.lor_exclusive(g[i], cyp), label)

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
    # Lb: bits 3 to 14 of the length, as this run recorded them, for the
    # MSO part (ADR 0099, point 3).
    return ln[3:15]


# ------------------------------------------------------- the MSO part
# The rest of the hash relation (ADR 0099): the gadgets G5 to G8 of
# assert_valid_hash_mdoc, mdoc_hash.h 202 to 276, and the MAC,
# mdoc_generate_circuit.cc 166 to 169, as Catalogue_Mso.Run makes them,
# after required. The item's two SHA-256 blocks are in required; the
# plucked bits of assert_hash are left out, as there.
#
# The places of the third kind (ADR 0099, point 6), each named where
# the template makes it:
# - check_index: the leaf of the comparison, and the twelve length bits
#   it reads (MdocHash.check_index);
# - the output of the comparison j < len (MdocHash.assert_attribute);
# - the bits of the CBOR head and of the byte after it, and the field's
#   length (MdocHash.check_cbor_length);
# - the output of a multiplexer (Logic.mux), of lor in the CBOR decoder
#   (Cbor.decode_one_v8, MdocHash.check_cbor_length) and each bit of a
#   sum (Logic.vadd), when not a short linear form.

def ceildiv(a, b):
    return -(-a // b)


class Routing:
    """Routing::shift with unroll 3, lib/circuits/logic/routing.h 217 to
    257, shift_step 304 to 318, really_shift 403 to 421."""

    def __init__(self, L):
        self.L = L

    def shift(self, amount, k, a, default, unroll=3):
        """B[i] = A[i + amount] for i < k, default past the end of A."""
        L, E = self.L, self.L.E
        n = len(a)
        tmp = [list(v) for v in a]
        l = len(amount)
        nrounds = ceildiv(l, unroll)
        while nrounds > 0:                  # 238 to 246
            consumed = ceildiv(l, nrounds)
            nrounds -= 1
            l -= consumed
            sh = 1 << l
            c = 1 << consumed
            am = amount[l:l + consumed]
            amount_is = [L.eq_reduce(0, consumed, L.vbit(consumed, i), am)
                         for i in range(c)]          # 310 to 315
            for i in range(min(n, k + sh)):          # 408 to 420
                for w in range(len(default)):
                    r = L.bit(0)
                    for j in range(c):
                        src = (tmp[i + j * sh][w] if i + j * sh < n
                               else default[w])
                        r = L.lor_exclusive(
                            r, E.times(amount_is[j], src, "shift"))
                    tmp[i][w] = r
        return [tmp[i] if i < n else list(default) for i in range(k)]


class Memcmp:
    """Memcmp, lib/circuits/logic/memcmp.h."""

    def __init__(self, L):
        self.L = L

    @staticmethod
    def arrange(byts):                      # 57 to 64
        r = []
        for i in range(len(byts) - 1, -1, -1):
            r += byts[i]
        return r

    def leq(self, a, b):                    # 48 to 54; leq, logic.h 710
        return self.L.lnot(self.L.vlt(self.arrange(b), self.arrange(a)))


class Cbor:
    """CborByteDecoder, lib/circuits/cbor_parser/cbor_byte_decoder.h."""

    def __init__(self, L):
        self.L = L

    def decode_one_v8(self, v):
        """67 to 113: the fields check_cbor_length reads. arrayp, mapp,
        count_is_next_v8 and the counters are read by nothing here; they
        make no assertion and are not run."""
        L = self.L
        for t in range(8):                  # 71
            L.assert_is_bit(v[t], "decode_one_v8 vassert_is_bit")
        count, typ = v[0:5], v[5:8]
        s = {}
        s["atomp"] = L.veqmask(typ, 0b110, 0b000)
        s["stringp"] = L.veqmask(typ, 0b110, 0b010)
        s["itemsp"] = L.veqmask(typ, 0b110, 0b100)
        s["specialp"] = L.veq(typ, 7)
        s["tagp"] = L.veq(typ, 6)
        s["count0_23"] = L.lnot(L.veqmask(count, 0b11000, 0b11000))
        s["count24_27"] = L.veqmask(count, 0b11100, 0b11000)
        for n in (24, 25, 26, 27):
            s["count%d" % n] = L.veq(count, n)
        count20_23 = L.veqmask(count, 0b11100, 0b10100)
        s["simple_specialp"] = L.land(s["specialp"], count20_23, "decode")
        s["length_plus_next_v8"] = L.veqmask(v, 0b11011111, 0b01011000)
        count0_24 = L.lor_exclusive(s["count24"], s["count0_23"])
        atom_or_tag = L.lor_exclusive(s["atomp"], s["tagp"])
        good_count = L.lor(count0_24,
                           L.land(atom_or_tag, s["count24_27"], "decode"),
                           "decode lor")
        invalid_special = L.land(s["specialp"],
                                 L.lnot(s["simple_specialp"]), "decode")
        s["invalid"] = L.lor(invalid_special, L.lnot(good_count),
                             "decode lor")
        return s


class Mac:
    """MACGF2, lib/circuits/mac/mac_circuit.h."""

    def __init__(self, L):
        self.L = L
        self.pw = [1]                       # pack, 178 to 186: f_.x ()
        for _ in range(127):
            self.pw.append(mul(self.pw[-1], 2))

    def verify_mac(self, mac, av, msg, aa):  # 164 to 174
        L, E = self.L, self.L.E
        for i in range(2):
            mm = E.const(0)
            for k in range(128):
                mm = E.add(mm, E.scale(self.pw[k], msg[128 * i + k]))
            key = E.add(av, aa[i])
            got = E.times(key, mm, "verify_mac")
            L.assert_eq(mac[i], got, "tag = (av + pad) half")


class MdocHash:
    """MdocHash, lib/circuits/mdoc/mdoc_hash.h, with Lb for the length."""

    ZZ = 0                                  # zz, 194: a zero byte

    def __init__(self, E, lb):
        self.E = E
        self.L = L = Logic(E)
        self.P = Plucker(L)
        self.R = Routing(L)
        self.M = Memcmp(L)
        self.Cb = Cbor(L)
        self.lb = lb

    def x(self, i):
        return self.E.var(i)

    def bits(self, pos, n):
        return [self.x(pos + t) for t in range(n)]

    def check_index(self, index):
        """check_index, 316 to 320, with extract_vind, 299 to 312, of
        Lb: its vassert0 of bits 0 to 2 and 15 to 63 are those of
        required's Length, which this part does not repeat."""
        L, E = self.L, self.E
        for t in range(12):
            L.assert_is_bit(index[t], "check_index vassert_is_bit")
        # A place: each of the twelve length bits, where it is read.
        mid = [E.place(v, "length bit") for v in self.lb]
        # A place: the comparison's leaf a[i] + b[i].
        L.assert1(L.vlt(index, mid, "index < length leaf"),
                  "index < length")

    def assert_bytes_at(self, buf, want, label):   # 322 to 328
        L = self.L
        for i, wv in enumerate(want):
            for t in range(8):
                L.assert_eq(buf[i][t], L.bit((wv >> t) & 1), label)

    def assert_key(self, key, buf_be):      # 492 to 498
        for i in range(256):
            self.L.assert_eq(buf_be[31 - i // 8][i % 8], key[i], "assert_key")

    def check_cbor_length(self, buf, expected_len, h, atom, label):
        """351 to 388."""
        L, E = self.L, self.E
        # A place: the bits of the head and of the byte after it, and the
        # field's length, where the function takes them.
        buf = list(buf)
        for q in (h, h + 1):
            buf[q] = [E.place(v, "cbor byte") for v in buf[q]]
        expected_len = [E.place(v, "cbor length") for v in expected_len]
        cb = self.Cb.decode_one_v8(buf[h])
        L.assert0(cb["invalid"], label + " invalid")
        l1 = L.vbit(12, 0)
        l2 = L.vbit(12, 0)
        if not atom:
            lpn = cb["length_plus_next_v8"]
            for j in range(8):
                l1[j] = L.mux(lpn, buf[h + 1][j],
                              buf[h][j] if j < 5 else L.bit(0))
            l2 = L.vmux(lpn, L.vbit(12, 2), L.vbit(12, 1))
        else:
            L.assert0(cb["count27"], label + " count27")
            l2[2] = cb["count26"]
            l2[1] = L.lor(cb["count24"], cb["count25"], "cbor lor")
            l2[0] = L.lnot(cb["count24"])
        k_len = L.vbit(12, h)
        v_len = L.vadd(l1, l2)
        L.assert_sum(expected_len, k_len, v_len, label + " assert_sum")

    def mux_offset(self, slot, i1, i2, i3, ll, perm):   # 478 to 489
        L = self.L
        five = L.vbit(12, 5)
        hi, lo = perm[2 * slot + 1], perm[2 * slot]
        t0 = L.vmux(hi, i2, five)
        t1 = L.vmux(hi, i3, i1)
        sh = L.vmux(lo, t1, t0)
        t0 = L.vmux(hi, ll[2], ll[0])
        t1 = L.vmux(hi, ll[3], ll[1])
        return sh, L.vmux(lo, t1, t0)

    def item_digest(self, mm):
        """assert_message_hash (2, two, attrb, mm, attr_sha), 273 to 275:
        its assert_hash, flatsha256_circuit.h 236 to 262, with nb the
        constant two. The blocks' G1 and transforms are in required; the
        zero padding (267 to 278) has every selector the constant zero
        and asserts nothing."""
        L, E, P = self.L, self.E, self.P
        nb = L.vbit(8, 2)
        sel = [[None] * 8 for _ in range(8)]
        for b in range(2):
            bt = L.veq(nb, b + 1)
            base = VC.NX + W_ITEM_BLOCKS + VC.TRACE * b + 1408
            for i in range(8):
                for k in range(8):
                    m = E.times(bt, self.x(base + 8 * i + k),
                                "assert_hash mux")
                    sel[i][k] = m if b == 0 else E.add(sel[i][k], m)
        for j in range(8):
            hj = []
            for k in range(8):
                hj += P.bits(sel[j][k])
            for k in range(32):
                L.assert_eq(hj[k], mm[(7 - j) * 32 + k],
                            "item digest is the MSO's 32 bytes")

    def item_len(self):
        """find_len (2, attrb, two), 278; flatsha256_circuit.h 282 to
        296: with nb the constant two, the length is block 1's last
        eight bytes."""
        L = self.L
        nb = L.vbit(8, 2)

        def byte(p):
            return self.bits(VC.NX + W_ITEM + 8 * p, 8)
        ln = L.vbit(64, 0)
        for i in range(2):
            isblk = L.veq(nb, i + 1)
            for j in range(64):
                ln[j] = L.lor_exclusive(
                    ln[j],
                    L.land(isblk, byte(64 * i + 63 - j // 8)[j % 8],
                           "find_len"))
        for j in range(64):
            L.assert_is_bit(ln[j], "find_len vassert_is_bit")
        return ln

    def assert_attribute(self, salted_len):
        """assert_attribute (128, attrb, salted_hashes, oa, salted_len),
        392 to 476."""
        L, E = self.L, self.E
        buf = [self.bits(VC.NX + W_ITEM + 8 * p, 8) for p in range(128)]
        self.assert_bytes_at(buf, [0xD8, 0x18, 0x58], "D8 18 58")
        self.assert_bytes_at(buf[4:], [0xA4], "A4")
        five = L.vbit(12, 5)
        # extract_vind (salted_len), 299 to 312.
        for j in list(range(3)) + list(range(15, 64)):
            L.assert0(salted_len[j], "extract_vind vassert0")
        tot = salted_len[3:15]
        i1, i2, i3 = [self.bits(VC.NX + W_SLOTS + 12 * s, 12) for s in range(3)]
        ll = [self.bits(VC.NX + W_SLOT_LENGTHS + 12 * s, 12) for s in range(4)]
        perm = self.bits(VC.NX + W_PERM, 8)
        for c, a, b in ((i1, five, ll[0]), (i2, i1, ll[1]), (i3, i2, ll[2]),
                        (tot, i3, ll[3])):
            L.assert_sum(c, a, b, "the slots contiguous")
        zz = L.vbit(8, self.ZZ)
        # digestID, 427 to 431.
        sh, ln = self.mux_offset(0, i1, i2, i3, ll, perm)
        got = self.R.shift(sh, 119, buf, zz)
        self.assert_bytes_at(got, [0x68] + list(b"digestID"), "digestID")
        self.check_cbor_length(got, ln, 9, True, "digestID")
        # random, 433 to 437.
        sh, ln = self.mux_offset(1, i1, i2, i3, ll, perm)
        got = self.R.shift(sh, 119, buf, zz)
        self.assert_bytes_at(got, [0x66] + list(b"random"), "random")
        self.check_cbor_length(got, ln, 7, False, "random")
        # format_element, 330 to 342, then the two public fields, 439 to
        # 476.
        attr = [self.bits(VC.X_ID + 8 * j, 8) for j in range(32)]
        v1 = [self.bits(X_VALUE + 8 * j, 8) for j in range(64)]

        def fmt(mx, prefix, s):
            b = [L.vbit(8, 0) for _ in range(mx)]
            for i, c in enumerate(prefix):
                b[i] = L.vbit(8, c)
            for i in range(len(s)):
                if len(prefix) + i < mx:
                    b[len(prefix) + i] = s[i]
            return b
        want_ei = fmt(1 + 17 + 32, [0x60 + 17] + list(b"elementIdentifier"),
                      attr)
        want_ev = fmt(1 + 12 + 64, [0x60 + 12] + list(b"elementValue"), v1)
        for slot, want, plen, name in (
                (2, want_ei, self.bits(X_ID_LEN, 8), "elementIdentifier"),
                (3, want_ev, self.bits(X_VALUE_LEN, 8), "elementValue")):
            sh, ln = self.mux_offset(slot, i1, i2, i3, ll, perm)
            got = self.R.shift(sh, 119, buf, zz)
            for j in range(len(want)):
                # A place: the comparison j < len, whatever its length.
                lj = E.point(L.vlt_const(j, plen), "j < len")
                for i in range(8):
                    same = L.eq_reduce(0, 1, [got[j][i]], [want[j][i]])
                    L.assert_implies(lj, same, name + " byte")
            for t in range(8):
                L.assert_eq(ln[t], plen[t], name + " length")


def required_mso(E, lb):
    """The MSO part, in the order of assert_valid_hash_mdoc, mdoc_hash.h
    202 to 276, then the MAC; lb is required's Lb."""
    H = MdocHash(E, lb)
    L, R, M = H.L, H.R, H.M
    nx = VC.NX
    # in_ + 5 + 2, kMaxMsoLen bytes (196 to 200; mdoc_constants.h 39).
    nmso = 64 * VC.MAX_BLOCKS - 9 - len(VC.PREFIX)
    mso = [H.bits(nx + VC.W_MESSAGE + 8 * (7 + p), 8) for p in range(nmso)]
    zz = L.vbit(8, H.ZZ)
    now = [H.bits(X_NOW + 8 * i, 8) for i in range(20)]

    def ind(pos):
        return H.bits(nx + pos, 12)

    E.where = "Valid_From"                  # 202 to 208
    H.check_index(ind(VC.W_VALID_FROM))
    cb = R.shift(ind(VC.W_VALID_FROM), 12 + 20, mso, zz)
    H.assert_bytes_at(cb, [0x69, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x46, 0x72,
                           0x6F, 0x6D, 0xC0, 0x74], "validFrom key")
    L.assert1(M.leq(cb[12:32], now), "validFrom <= now")

    E.where = "Valid_Until"                 # 210 to 216
    H.check_index(ind(W_VALID_UNTIL))
    cb = R.shift(ind(W_VALID_UNTIL), 13 + 20, mso, zz)
    H.assert_bytes_at(cb, [0x6A, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x55, 0x6E,
                           0x74, 0x69, 0x6C, 0xC0, 0x74], "validUntil key")
    L.assert1(M.leq(now, cb[13:33]), "now <= validUntil")

    E.where = "Device_Key"                  # 218 to 227
    H.check_index(ind(W_DEVICE_KEY))
    cb = R.shift(ind(W_DEVICE_KEY), 33 + 3 + 32 + 32, mso, zz)
    H.assert_bytes_at(cb, [0x6D, 0x64, 0x65, 0x76, 0x69, 0x63, 0x65, 0x4B,
                           0x65, 0x79, 0x49, 0x6E, 0x66, 0x6F, 0xA1, 0x69,
                           0x64, 0x65, 0x76, 0x69, 0x63, 0x65, 0x4B, 0x65,
                           0x79, 0xA4, 0x01, 0x02, 0x20, 0x01, 0x21, 0x58,
                           0x20], "deviceKeyInfo")
    H.assert_bytes_at(cb[65:], [0x22, 0x58, 0x20], "22 58 20")
    H.assert_key(H.bits(nx + W_DPK_X, 256), cb[33:])
    H.assert_key(H.bits(nx + W_DPK_Y, 256), cb[68:])

    E.where = "Value_Digests"               # 229 to 234
    H.check_index(ind(W_VALUE_DIGESTS))
    cb = R.shift(ind(W_VALUE_DIGESTS), 13, mso, zz)
    H.assert_bytes_at(cb, [0x6C, 0x76, 0x61, 0x6C, 0x75, 0x65, 0x44, 0x69,
                           0x67, 0x65, 0x73, 0x74, 0x73], "valueDigests")

    E.where = "Value_Digest"                # 258 to 276
    H.check_index(ind(VC.W_DIGEST_INDEX))
    cb = R.shift(ind(VC.W_DIGEST_INDEX), 2 + 32, mso, zz)
    H.assert_bytes_at(cb, [0x58, 0x20], "58 20")
    mm = [cb[2 + (255 - j) // 8][j % 8] for j in range(256)]
    for j in range(256):
        L.assert_is_bit(mm[j], "mm vassert_is_bit")
    H.item_digest(mm)
    salted_len = H.item_len()

    E.where = "Item"
    H.assert_attribute(salted_len)

    # The MAC, mdoc_generate_circuit.cc 166 to 169: the tags of e, dpkx
    # and dpky, each with its two pads.
    E.where = "Tags"
    mac = Mac(L)
    av = H.x(X_AV)
    for i, base in enumerate((VC.W_E, W_DPK_X, W_DPK_Y)):
        mac.verify_mac([H.x(VC.X_TAGS + 2 * i + h) for h in range(2)], av,
                       H.bits(nx + base, 256),
                       [H.x(nx + VC.W_PADS + 2 * i + h) for h in range(2)])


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
    lb = required(E)
    nb, na = len(E.bindings), len(E.asserts)
    required_mso(E, lb)
    t2 = time.time()
    st = E.st

    def part(bs, ts):
        return {"binding_points": len(bs),
                "bound": sum(1 for v in bs if v is not None),
                "none": sum(1 for v in bs if v is None),
                "required_assertions": len(ts),
                "outputs_named": sum(1 for t in ts if t in C.outputs)}
    stats = {
        "circuit_sha256": hashlib.sha256(data).hexdigest(),
        "binding_points": len(E.bindings),
        "bound": sum(1 for v in E.bindings if v is not None),
        "none": sum(1 for v in E.bindings if v is None),
        "required_assertions": len(E.asserts),
        "hash_part": part(E.bindings[:nb], E.asserts[:na]),
        "mso_part": part(E.bindings[nb:], E.asserts[na:]),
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
