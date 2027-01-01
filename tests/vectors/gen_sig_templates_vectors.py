#!/usr/bin/env python3
"""The vectors of the harness of the templates over P-256 (#304): a small
circuit over P-256, its honest certificate, and the sections of bindings
that the harness sig_templates_kat runs the templates of
Catalogue_Sig.Templates with.

The templates (chapter 10 Section 4.5) run over the engine of the
catalogue: at each binding point the certificate names a declared
variable of the circuit or none, and at each required assertion a term
of the circuit. To run them, the harness needs a circuit that holds
those variables and terms. This script builds it.

How. The script follows each scenario of the harness (below), operation
by operation, in the order of Catalogue_Sig.Templates, over polynomials
in the circuit's variables, with the engine's rules for binding points
(Catalogue_Engine.Times, Point, Assert0):
- a product of two values that are not constants has a point before each
  operand that is not short (degree at most 1 and at most Max_Form = 2
  variables) and one after it, among those the template asks for;
- in the mode "bind", each point gets a new declared variable of the
  circuit whose form is the value at that point, and the value becomes
  the variable; in the mode "none", each point gets none and the value
  stays;
- each required assertion X that is not zero gets a new wire whose
  meaning is X and, in the next layer, an assertion term that reads it
  with the constant one: its product is X, so the check's constant is 1.

The circuit is then laid out in layers from the inputs: a wire that
reads variables of several layers reads copies of them (linear wires of
one variable, which declare nothing) carried up to the layer below it.
Declared variables are numbered in the walk's order, from the layer
that reads the inputs, in wire order (ADR 0093). The honest certificate
is census.py's, with the section of each case added to it.

Nothing here is trusted. The engine checks every binding and every
assertion by unfolding; the harness checks every result by its value at
every input it tries, from the forms the proved walk computes. A wrong
binding or term here can only make a case fail.

Output: sig_templates.txt in this directory (or the directory given):
  field p256
  circuit s1 <lfc2 hex>
  cert s1 <lfck hex>                 census.py's, with an empty section
  case <name> <scenario> <mode> <status> <read> <n> <b1> ... <m> <t1> ...
  raw <name> <status> <lfck hex>     a whole certificate for the reader
      scenario: the harness's name of the sequence of template calls;
      mode: bind or none (what the section was made for);
      status: the engine's status expected at the end, in lower case;
      read: read when the run must end with every entry read, left when
        entries must be left, - when the run is refused;
      n bindings, each a variable or - for none; m assertion terms.

Run from the repository root:
  python3 -I tests/vectors/gen_sig_templates_vectors.py [OUT_DIR]
"""

import importlib.util
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE))
import gen_circuit_vectors as cv  # noqa: E402

_spec = importlib.util.spec_from_file_location(
    "census", ROOT / "scripts" / "census.py")
census = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(census)

FIELD = "p256"
FLD = cv.FIELDS[FIELD]
P = FLD["mod"]

MAX_FORM = 2      # Circuit_Checker_P256, Catalogue_Values_P256
NARROW = 27       # Catalogue_Values_P256_Narrow
WIDE = 1027       # Catalogue_Values_P256
NINPUT = 29       # wire 0 (one), then x1 .. x28


def fail(msg):
    sys.exit(f"gen_sig_templates_vectors: {msg}")


def inv(a):
    return pow(a % P, P - 2, P)


def fe(n, d=1):
    """n / d in the field."""
    return n * inv(d) % P


HALF = fe(1, 2)
M_TWO = P - 2
M_HALF = P - HALF

# The plucker's coefficients over P-256 (bit_plucker.h, points -3, -1,
# 1, 3): P0 = 1/2 - 7/12 x + 1/12 x^3, P1 = 1/2 + 13/24 x - 1/24 x^3.
PLUCK = [[fe(1, 2), fe(-7, 12), 0, fe(1, 12)],
         [fe(1, 2), fe(13, 24), 0, fe(-1, 24)]]


class Refused(Exception):
    """The engine's status, when a run stops."""

    def __init__(self, status):
        super().__init__(status)
        self.status = status


# ---------------------------------------------------------- polynomials
#
# A value: {monomial: coefficient}, a monomial a sorted tuple of
# variables (repeated for a power), () for the constant. A variable is
# an int: 1 .. 28 the inputs, or a Var object for a declared variable
# not yet numbered.

class Var:
    """A declared variable: its layer, its value over lower variables."""
    count = 0

    def __init__(self, layer, form):
        Var.count += 1
        self.serial = Var.count
        self.layer = layer
        self.form = form
        self.number = None

    def __repr__(self):
        return f"v{self.serial}"


def key(v):
    return (0, v, 0) if isinstance(v, int) else (1, v.layer, v.serial)


def mono(*vs):
    return tuple(sorted(vs, key=key))


def const(c):
    c %= P
    return {(): c} if c else {}


def var(v):
    return {mono(v): 1}


def add(x, y):
    r = dict(x)
    for m, c in y.items():
        s = (r.get(m, 0) + c) % P
        if s:
            r[m] = s
        else:
            r.pop(m, None)
    return r


def scale(c, x):
    c %= P
    return {m: k * c % P for m, k in x.items()} if c else {}


def mul(x, y):
    r = {}
    for mx, cx in x.items():
        for my, cy in y.items():
            m = mono(*mx, *my)
            s = (r.get(m, 0) + cx * cy) % P
            if s:
                r[m] = s
            else:
                r.pop(m, None)
    return r


def is_const(x):
    return all(len(m) == 0 for m in x)


def const_of(x):
    return x.get((), 0)


def is_short(x):
    return (all(len(m) <= 1 for m in x)
            and sum(1 for m in x if len(m) == 1) <= MAX_FORM)


def layer_of(x):
    """The layer a wire needs to read x: one above its highest
    variable's."""
    lv = 0
    for m in x:
        for v in m:
            lv = max(lv, 0 if isinstance(v, int) else v.layer)
    return lv


# -------------------------------------------------------------- the run

class Run:
    """One scenario's run: the engine's rules, the section it makes."""

    def __init__(self, circuit, mode):
        self.c = circuit
        self.mode = mode
        self.bindings = []   # Var or None
        self.asserts = []    # assertion ids of the circuit

    def check(self, x, bound):
        if len(x) > bound:
            raise Refused("claim_too_large")

    def point(self, x):
        if self.mode == "none":
            self.bindings.append(None)
            return x
        v = self.c.declare(x)
        self.bindings.append(v)
        return var(v)

    # The engine's operations
    def add(self, x, y):
        r = add(x, y)
        self.check(r, WIDE)
        return r

    def scale(self, c, x):
        r = scale(c, x)
        self.check(r, WIDE)
        return r

    def times(self, x, y, pts=(True, True, True)):
        if is_const(x):
            return self.scale(const_of(x), y)
        if is_const(y):
            return self.scale(const_of(y), x)
        if pts[0] and not is_short(x):
            x = self.point(x)
        if pts[1] and not is_short(y):
            y = self.point(y)
        r = mul(x, y)
        self.check(r, WIDE)
        if pts[2]:
            r = self.point(r)
        return r

    def assert0(self, x):
        if not x:
            return
        if is_const(x):
            raise Refused("claim_mismatch")
        self.asserts.append(self.c.assertion(x))

    # The templates (Catalogue_Sig.Templates), in their order
    def sub(self, x, y):
        return self.add(x, self.scale(P - 1, y))

    def lnot(self, x):
        return self.sub(const(1), x)

    def land(self, a, b):
        return self.times(a, b)

    def lxor(self, a, b):
        a1 = self.add(const(1), self.scale(M_TWO, a))
        b1 = self.add(const(1), self.scale(M_TWO, b))
        p = self.times(a1, b1)
        return self.add(const(HALF), self.scale(M_HALF, p))

    def assert_eq_bit(self, a, b):
        self.assert0(self.lxor(a, b))

    def narrow(self, x):
        if len(x) > NARROW:
            raise Refused("claim_too_large")
        return x

    def lor_exclusive(self, a, b):
        return self.add(a, b)

    def assert1(self, x):
        self.assert0(self.lnot(x))

    def assert_eq(self, a, b):
        self.assert0(self.sub(a, b))

    def assert_is_bit(self, x):
        vv = self.times(x, x)
        self.assert0(self.sub(x, vv))

    def lt_leaf(self, x, y):
        axb = self.lxor(x, y)
        qeq = self.lnot(axb)
        na = self.lnot(x)
        qlt = self.land(na, y)
        return self.narrow(qeq), self.narrow(qlt)

    def lt_node(self, eq0, lt0, eq1, lt1):
        qeq = self.land(eq1, eq0)
        t = self.land(eq1, lt0)
        qlt = self.lor_exclusive(lt1, t)
        return self.narrow(qeq), self.narrow(qlt)

    def lt_reduce(self, i0, i1, a, b):
        if i1 - i0 > 1:
            im = i0 + (i1 - i0) // 2
            eq0, lt0 = self.lt_reduce(i0, im, a, b)
            eq1, lt1 = self.lt_reduce(im, i1, a, b)
            return self.lt_node(eq0, lt0, eq1, lt1)
        return self.lt_leaf(a[i0], b[i0])

    def vlt(self, a, b):
        return self.lt_reduce(0, len(a), a, b)[1]

    def par_node(self, r0, r1):
        return self.narrow(self.lxor(r0, r1))

    def par_reduce(self, i0, i1, a):
        if i1 - i0 > 1:
            im = i0 + (i1 - i0) // 2
            r0 = self.par_reduce(i0, im, a)
            r1 = self.par_reduce(im, i1, a)
            return self.par_node(r0, r1)
        return a[i0]

    def parity(self, a):
        return {} if not a else self.par_reduce(0, len(a), a)

    def pluck_powers(self, x):
        y2 = self.times(x, x, (True, True, True))
        y3 = self.times(y2, x, (True, True, False))
        return y2, y3

    def pluck_row(self, co, x, y2, y3):
        a = self.add({}, self.scale(co[0], const(1)))
        a = self.add(a, self.scale(co[1], x))
        a = self.add(a, self.scale(co[2], y2))
        a = self.add(a, self.scale(co[3], y3))
        self.assert_is_bit(a)
        return self.narrow(a)

    def pluck(self, co, x):
        y2, y3 = self.pluck_powers(x)
        return (self.pluck_row(co[0], x, y2, y3),
                self.pluck_row(co[1], x, y2, y3))


# ----------------------------------------------------------- scenarios
#
# The same sequences as the harness's procedure Scenario, by name. The
# inputs x1 .. x28 are variables 1 .. 28.

def x(i):
    return var(i)


def scenario(run, name):
    if name == "logic":
        run.lxor(x(1), x(2))
        run.land(x(1), x(2))
        run.lnot(x(1))
        run.lor_exclusive(x(1), x(2))
    elif name == "asserts":
        run.assert_eq_bit(x(1), x(2))
        run.assert1(x(3))
        run.assert_eq(x(4), x(5))
        run.assert_is_bit(x(6))
    elif name.startswith("vlt"):
        n = int(name[3:])
        run.vlt([x(i) for i in range(1, n + 1)],
                [x(i) for i in range(n + 1, 2 * n + 1)])
    elif name.startswith("parity"):
        n = int(name[6:])
        run.parity([x(i) for i in range(1, n + 1)])
    elif name == "pluck":
        run.pluck(PLUCK, x(1))
    elif name.startswith("narrow"):
        n = int(name[6:])
        s = {}
        for i in range(1, n + 1):
            s = run.add(s, x(i))
        run.narrow(s)
    else:
        fail(f"unknown scenario {name}")


# ------------------------------------------------------------- circuit

class Circuit:
    """The wires the runs ask for, then their layout."""

    def __init__(self):
        self.declared = []     # Var, in the order made
        self.assertions = []   # (id, value, layer of the wire read)

    def declare(self, x):
        v = Var(layer_of(x) + 1, x)
        self.declared.append(v)
        return v

    def assertion(self, x):
        self.assertions.append(x)
        return len(self.assertions) - 1

    def layout(self):
        """The layers from the inputs (layer 0) up: each wire a list of
        terms (h0 var, h1 var, k) over the variables of the layer below,
        0 standing for one. Then numbers the declared variables and the
        assertion terms."""
        top = max([v.layer for v in self.declared] + [0])
        # The assertion wires: a wire with meaning X at the layer X
        # needs, and the assertion term one layer above it.
        aw = [(layer_of(xv) + 1, xv) for xv in self.assertions]
        top = max([top] + [lw + 1 for lw, _ in aw]) + 1
        # Wires by layer: ("decl", Var), ("lin", value), ("carry", v),
        # ("assert", index of the wire read), ("out",).
        wires = [[] for _ in range(top + 1)]
        for v in self.declared:
            wires[v.layer].append(("decl", v))
        amap = {}
        for i, (lw, xv) in enumerate(aw):
            if is_short(xv):
                wires[lw].append(("lin", xv))
            else:
                w = Var(lw, xv)
                wires[lw].append(("decl", w))
            amap[i] = (lw, len(wires[lw]) - 1)
        # What each layer reads: the variables of its wires' values.
        need = [set() for _ in range(top + 2)]

        def vars_of(xv):
            return {v for m in xv for v in m}

        for lw in range(1, top + 1):
            for kind, *rest in wires[lw]:
                if kind == "decl":
                    need[lw - 1] |= vars_of(rest[0].form)
                elif kind == "lin":
                    need[lw - 1] |= vars_of(rest[0])
        # The assertion terms read their wire, one layer above.
        aterm = {}
        for i, (lw, idx) in amap.items():
            aterm[i] = (lw + 1, idx)
        # Carry each needed variable up from its own layer.
        for lw in range(top, 0, -1):
            for v in list(need[lw]):
                own = 0 if isinstance(v, int) else v.layer
                if own < lw:
                    need[lw - 1].add(v)
        # Layer 0 is the inputs. Wire index of each variable at each layer.
        at = [dict() for _ in range(top + 1)]
        at[0] = {i: i for i in range(1, NINPUT)}
        one = [0] * (top + 1)
        for lw in range(1, top + 1):
            for i, (kind, *rest) in enumerate(wires[lw]):
                if kind == "decl":
                    at[lw][rest[0]] = i
            carried = sorted((v for v in need[lw]
                              if v not in at[lw]), key=key)
            for v in carried:
                wires[lw].append(("carry", v))
                at[lw][v] = len(wires[lw]) - 1
            wires[lw].append(("carry", 0))
            one[lw] = len(wires[lw]) - 1
        # Assertion terms: on fresh wires of their layer.
        aref = {}
        for i, (lw, idx) in aterm.items():
            wires[lw].append(("assert", idx))
            aref[i] = (lw, len(wires[lw]) - 1)
        # Number the declared variables: layer by layer from the inputs,
        # in wire order.
        nvar = NINPUT
        for lw in range(1, top + 1):
            for kind, *rest in wires[lw]:
                if kind == "decl":
                    rest[0].number = nvar
                    nvar += 1
        # The terms of each layer.
        layers = []
        for lw in range(1, top + 1):
            ts = []

            def rd(v, lw=lw):
                return one[lw - 1] if v == 0 and lw > 1 else (
                    0 if v == 0 else at[lw - 1][v])

            def terms_of(xv, g, lw=lw, ts=ts):
                for m, c in sorted(xv.items(),
                                   key=lambda mc: [key(v) for v in mc[0]]):
                    if len(m) == 0:
                        h0 = h1 = rd(0)
                    elif len(m) == 1:
                        h0, h1 = rd(0), rd(m[0])
                    elif len(m) == 2:
                        h0, h1 = rd(m[0]), rd(m[1])
                    else:
                        fail("a form of degree above 2")
                    ts.append((g, h0, h1, c))

            for g, (kind, *rest) in enumerate(wires[lw]):
                if kind == "decl":
                    terms_of(rest[0].form, g)
                elif kind == "lin":
                    terms_of(rest[0], g)
                elif kind == "carry":
                    terms_of(const(1) if rest[0] == 0 else var(rest[0]), g)
                elif kind == "assert":
                    ts.append((g, rd(0), rest[0], 0))
            layers.append((len(wires[lw]), ts))
        # The term numbers: from 1 over the layers in the walk's order
        # (from the inputs up), in each layer in the file's order.
        base = 0
        tnum = {}
        for lw in range(1, top + 1):
            ts = layers[lw - 1][1]
            for t_i, (g, h0, h1, k) in enumerate(ts):
                if k == 0:
                    tnum[(lw, g)] = base + t_i + 1
            base += len(ts)
        self.terms = {i: tnum[aref[i]] for i in aref}
        self.nterms = base
        # The circuit, layer 0 (the outputs) first: each layer's number
        # of wires read, and its terms.
        circ_layers = []
        for lw in range(top, 0, -1):
            nread = NINPUT if lw == 1 else len(wires[lw - 1])
            circ_layers.append((nread, layers[lw - 1][1]))
        return cv_circuit(NINPUT, len(wires[top]), circ_layers)


def cv_circuit(ninput, noutput, layers):
    out = []
    for nw, terms in layers:
        logw = max(1, (nw - 1).bit_length())
        out.append((logw, nw, terms))
    return {"noutput": noutput, "ninput": ninput, "npublic": 0,
            "layers": out}


# ------------------------------------------------------------ the cases

SCENARIOS = [
    ("logic", "none"), ("logic", "bind"),
    ("asserts", "none"), ("asserts", "bind"),
    ("vlt1", "none"), ("vlt2", "none"),
    ("vlt1", "bind"), ("vlt2", "bind"), ("vlt3", "bind"),
    ("vlt4", "bind"), ("vlt5", "bind"), ("vlt8", "bind"),
    ("parity0", "none"), ("parity1", "none"), ("parity4", "none"),
    ("parity2", "bind"), ("parity5", "bind"), ("parity8", "bind"),
    ("pluck", "bind"),
    ("narrow27", "none"),
]

# Refused by the templates themselves, with no section to make.
REFUSED = [
    ("parity5", "none", "claim_too_large"),
    ("vlt3", "none", "claim_too_large"),
    ("vlt4", "none", "claim_too_large"),
    ("narrow28", "none", "claim_too_large"),
]


def section_bytes(bindings, asserts):
    """The section of version 4 (Circuit_Certificates): each binding 0 for
    none or 1 + the zigzag of its delta from the previous bound variable;
    each term the zigzag of its delta from the previous term."""
    out = bytearray(cv.uleb(len(bindings)))
    prev = 0
    for v in bindings:
        if v is None:
            out += cv.uleb(0)
        else:
            out += cv.uleb(1 + cv.zigzag_enc(v - prev))
            prev = v
    out += cv.uleb(len(asserts))
    prev = 0
    for t in asserts:
        out += cv.uleb(cv.zigzag_enc(t - prev))
        prev = t
    return bytes(out)


def section_line(name, scen, mode, status, read, bindings, terms):
    bs = " ".join("-" if b is None else str(b) for b in bindings)
    ts = " ".join(str(t) for t in terms)
    return (f"case {name} {scen} {mode} {status} {read} "
            f"{len(bindings)} {bs} {len(terms)} {ts}").replace("  ", " ")


def main():
    out_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE
    circuit = Circuit()
    runs = []
    for scen, mode in SCENARIOS:
        r = Run(circuit, mode)
        scenario(r, scen)
        runs.append((scen, mode, r))
    for scen, mode, status in REFUSED:
        r = Run(circuit, mode)
        try:
            scenario(r, scen)
        except Refused as e:
            if e.status != status:
                fail(f"{scen}: refused with {e.status}, not {status}")
            runs.append((scen, mode, r, status))
            continue
        fail(f"{scen} {mode}: not refused")
    # A decoy assertion, read by no honest section: 2 - x3. It has the
    # highest monomial of assert1's value 1 - x3, with the same
    # coefficient, so the check's constant is 1 and only the claim,
    # (1 - x3) - (2 - x3) = -1, refuses it.
    decoy = circuit.assertion(add(const(2), scale(P - 1, x(3))))
    circ = circuit.layout()
    data = cv.write_lfc2(FLD, circ)
    st, _, _, _ = cv.read_lfc2(FLD, data)
    if st != "ok":
        fail(f"the circuit is refused: {st}")
    st, res = census.census(data, FIELD)
    if st != "ok":
        fail(f"census: {st}")
    cert = res["certificate"]

    def nums(r):
        return ([None if b is None else b.number for b in r.bindings],
                [circuit.terms[a] for a in r.asserts])

    lines = [
        "# The harness of the templates over P-256 (#304): a small circuit,",
        "# its honest certificate (census.py's), and the sections of the",
        "# cases. Generated by gen_sig_templates_vectors.py (this directory);",
        "# do not edit.",
        f"field {FIELD}",
        f"circuit s1 {data.hex()}",
        f"cert s1 {cert.hex()}",
    ]
    emit = lines.append
    first_decl = None
    for item in runs:
        scen, mode, r = item[:3]
        b, t = nums(r)
        if len(item) == 4:
            emit(section_line(f"{scen}_{mode}", scen, mode, item[3], "-",
                              b, t))
            continue
        emit(section_line(f"{scen}_{mode}", scen, mode, "running", "read",
                          b, t))
        if scen == "vlt4" and mode == "bind":
            first_decl = b
            vb, vt = b, t
        if scen == "asserts" and mode == "bind":
            ab, at_ = b, t
    # Hostile sections, each one change from an honest one.
    emit(section_line("vlt4_short", "vlt4", "bind", "bindings_short", "-",
                      vb[:-1], vt))
    emit(section_line("vlt4_left", "vlt4", "bind", "running", "left",
                      vb + [None], vt))
    emit(section_line("vlt4_input", "vlt4", "bind", "bad_binding", "-",
                      [1] + vb[1:], vt))
    emit(section_line("vlt4_beyond", "vlt4", "bind", "bad_binding", "-",
                      [res["limits"]["variables"]] + vb[1:], vt))
    other = next(v for v in vb if v != vb[0])
    emit(section_line("vlt4_other", "vlt4", "bind", "claim_mismatch", "-",
                      [other] + vb[1:], vt))
    emit(section_line("asserts_short", "asserts", "bind", "bindings_short",
                      "-", ab, at_[:-1]))
    emit(section_line("asserts_left", "asserts", "bind", "running", "left",
                      ab, at_ + [at_[-1]]))
    emit(section_line("asserts_not_term", "asserts", "bind",
                      "not_an_assertion", "-", ab, [1] + at_[1:]))
    emit(section_line("asserts_other", "asserts", "bind", "claim_mismatch",
                      "-", ab, [at_[1]] + at_[1:]))
    emit(section_line("asserts_decoy", "asserts", "bind", "claim_mismatch",
                      "-", ab, at_[:1] + [circuit.terms[decoy]] + at_[2:]))
    if first_decl is None:
        fail("no vlt4 case")
    # The section as bytes, for the certificate's reader: whole, then
    # cut short by one byte, inside the bindings and inside the terms.
    if not cert.endswith(b"\x00\x00"):
        fail("census.py's certificate: a section that is not empty")
    walk = cert[:-2]
    whole = walk + section_bytes(vb, vt)
    emit(f"raw vlt4_whole ok {whole.hex()}")
    emit(f"raw vlt4_cut truncated {whole[:-2].hex()}")
    whole = walk + section_bytes(ab, at_)
    emit(f"raw asserts_whole ok {whole.hex()}")
    emit(f"raw asserts_cut truncated {whole[:-1].hex()}")
    (out_dir / "sig_templates.txt").write_text("\n".join(lines) + "\n")
    print(f"gen_sig_templates_vectors: {len(data)} bytes of circuit, "
          f"{len(circ['layers'])} layers, {res['limits']['variables']} "
          f"variables, {sum(1 for ln in lines if ln.startswith('case'))} "
          f"cases")


if __name__ == "__main__":
    main()
