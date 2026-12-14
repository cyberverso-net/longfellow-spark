#!/usr/bin/env python3
"""Tests of bindings.py: small circuits over GF(2^128) whose bindings
and section are written out here by hand, as the docstring of
bindings.py states them. Each test names the rule it holds the script
to: the binding points, the claims and their unfolding, the constant of
an assertion, the limits, and the bytes of the section.

The circuit c1 (layers from the inputs x1, x2, x3; x0 is one):
  layer 1: wire 0 = x1 x2 (declared, variable 4); wire 1 = x3 (linear);
           an assertion x1 x3 on wire 2 (term 3);
  layer 0: wire 0 = w0 w1 = v4 x3 (declared, variable 5);
           an assertion w0 w1 = v4 x3 on wire 1 (term 5).
The terms are numbered from 1 in the order of the walk: layer 1's
three terms are 1 to 3, layer 0's two are 4 and 5.

Run: python3 -I scripts/bindings-test.py
"""

import importlib.util
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "tests" / "vectors"))
import gen_circuit_vectors as cv  # noqa: E402

_spec = importlib.util.spec_from_file_location("bindings", HERE / "bindings.py")
B = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(B)

FLD = cv.FIELDS["gf2_128"]
failed = 0
passed = 0


def check(ok, what):
    global failed, passed
    if ok:
        passed += 1
    else:
        failed += 1
        print(f"FAIL: {what}")


def circuit(layers, ninput, noutput):
    """The file of the circuit whose layers, from layer 0, are (number of
    wires read, terms (g, h0, h1, k))."""
    circ = {"noutput": noutput, "ninput": ninput, "npublic": 0,
            "layers": [(max(1, (nw - 1).bit_length()), nw, t)
                       for nw, t in layers]}
    return cv.write_lfc2(FLD, circ)


C1 = circuit([
    # layer 0, reading layer 1's three wires: o0 = w0 w1; the assertion
    # w0 w1 alone on o1 (an assertion has a wire of its own)
    (3, [(0, 1, 0, 1), (1, 1, 0, 0)]),
    # layer 1, reading the inputs: w0 = x1 x2; w1 = x3 (x3 times x0);
    # the assertion x1 x3 alone on w2, which layer 0 does not read
    (4, [(0, 2, 1, 1), (1, 0, 3, 1), (2, 3, 1, 0)]),
], 4, 2)


def fresh(data=C1):
    C = B.Circuit(data)
    return C, B.Engine(C)


# 1. The circuit as the walk computes it: variables 4 and 5 declared,
#    their slots, the two assertion terms with their numbers.
C, E = fresh()
check(C.ninput == 4 and C.nvar == 6, f"variables: {C.ninput}, {C.nvar}")
check(C.forms == [[((1, 2), 1)], [((3, 4), 1)]], f"slots: {C.forms}")
check(sorted(C.asserts) == [3, 5], f"assertion terms: {sorted(C.asserts)}")
check(C.asserts[3] == {(1, 3): 1} and C.asserts[5] == {(3, 4): 1},
      f"assertions: {C.asserts}")

# 2. A product the circuit has a variable for: one binding point after
#    the product, bound to variable 4; the claim v4 - x1 x2 holds by one
#    substitution.
C, E = fresh()
v = E.times(E.var(1), E.var(2), "x1 x2")
check(E.bindings == [4], f"x1 x2 bound: {E.bindings}")
check(v[0] == {(4,): 1}, "the value is the variable")
check(E.st.claims["step"] == 1 and E.st.subs == 1, "one claim, one substitution")

# 3. A product of a bound value and an input: bound to variable 5.
v2 = E.times(v, E.var(3), "v4 x3")
check(E.bindings == [4, 5], f"v4 x3 bound: {E.bindings}")

# 4. A product with no variable: none, and the expression is carried.
C, E = fresh()
v = E.times(E.var(1), E.var(3), "x1 x3")
check(E.bindings == [None], f"x1 x3 absorbed: {E.bindings}")
check(v[0] == {(1, 3): 1}, "the expression carried")

# 5. A product by a constant is a scaling: no binding point.
C, E = fresh()
v = E.times(E.const(7), E.var(1), "7 x1")
check(E.bindings == [] and v[0] == {(1,): 7}, f"scaling: {E.bindings}")

# 6. An operand that is not a short linear form gets a point before the
#    product: x1 x2 + x3 + x1 + x2 is of degree 2; times x3, its operand
#    point comes first (none: no variable has its values), then the
#    product's (none).
C, E = fresh()
o = E.add(E.add((B.pmul({(1,): 1}, {(2,): 1}), *[0, 0]), E.var(3)),
          E.add(E.var(1), E.var(2)))
o = (o[0], *E.peval(o[0]))
E.times(o, E.var(3), "long")
check(E.bindings == [None, None], f"operand then product: {E.bindings}")

# 7. A value that is already the variable is not bound again.
C, E = fresh()
check(E.point(E.var(4), "already") is not None and E.bindings == [None],
      f"already the variable: {E.bindings}")

# 8. A required assertion: P = v5 is c A for A the assertion of term 5,
#    v4 x3, with c = 1; then 7 v5 with c = 7. Both name term 5; the
#    constant is computed by unfolding P and A together until A's highest
#    monomial, (4, 3), is in P: one substitution of variable 5.
C, E = fresh()
E.assert0(E.var(5), "P = v5")
check(E.asserts == [5], f"term named: {E.asserts}")
c = B.assertion_constant(C, {(5,): 1}, C.asserts[5], E.st, "c")
check(c == 1, f"c of v5: {c}")
c7 = B.assertion_constant(C, {(5,): 7}, C.asserts[5], E.st, "c")
check(c7 == 7, f"c of 7 v5: {c7}")
E.assert0(E.scale(7, E.var(5)), "P = 7 v5")
check(E.asserts == [5, 5], f"7 v5 names term 5: {E.asserts}")

# 9. A required assertion that is zero by construction needs no term.
C, E = fresh()
E.assert0(E.const(0), "zero")
check(E.asserts == [] and E.st.claims["trivial"] == 1, "a trivial assertion")

# 10. The unfolding's refusals: a difference with no declared variable
#     (Claim_Mismatch); a monomial beyond MAX_DEGREE after a substitution
#     (Claim_Too_Deep); more substitutions than allowed.
C, E = fresh()


def refused(d, status):
    try:
        B.unfold(C, d, E.st, "t")
    except B.Refused as r:
        return r.args[0] == status
    return False


check(refused({(1,): 1, (2,): 1}, "claim_mismatch"), "no declared variable")
check(refused({(): 1}, "claim_mismatch"), "a constant difference")
check(refused({(1,) * 17 + (4,): 1}, "claim_too_deep"),
      "degree 19 after substituting v4")
saved = B.MAX_SUBSTITUTIONS
B.MAX_SUBSTITUTIONS = 1
check(refused({(5,): 1, (1, 2, 3): 1}, "too_many_substitutions"),
      "v5 - x1 x2 x3 needs two substitutions")
B.MAX_SUBSTITUTIONS = saved
check(B.unfold(C, {(5,): 1, (1, 2, 3): 1}, E.st, "t") == 2,
      "v5 - x1 x2 x3 holds by two substitutions")
# Every occurrence is one substitution: v4 v4 - x1 x1 x2 x2.
check(B.unfold(C, {(4, 4): 1, (1, 1, 2, 2): 1}, E.st, "t") == 1,
      "a square is one substitution")

# 10a. The capacity of a pass counts the terms carried unchanged and the
#      terms that cancel. v4 + x1 x2 + x3, v4 substituted first: x1 x2
#      cancels and x3 is carried, two terms in the pass, so a capacity
#      of 1 refuses it and a capacity of 2 gives x3.
C, E = fresh()
saved = B.MAX_TERMS
B.MAX_TERMS = 1
try:
    B.substitute(C, {(4,): 1, (1, 2): 1, (3,): 1}, 4, E.st, "t")
    ok = False
except B.Refused as r:
    ok = r.args[0] == "claim_too_large"
check(ok, "a carried term over the capacity")
B.MAX_TERMS = 2
got = B.substitute(C, {(4,): 1, (1, 2): 1, (3,): 1}, 4, E.st, "t")
check(got == {(3,): 1}, f"within the capacity: {got}")
B.MAX_TERMS = saved

# 11. A binding whose claim the check would refuse falls back to none.
C, E = fresh()
saved = B.MAX_SUBSTITUTIONS
B.MAX_SUBSTITUTIONS = 0
E.times(E.var(1), E.var(2), "x1 x2")
B.MAX_SUBSTITUTIONS = saved
check(E.bindings == [None] and E.fallbacks["too_many_substitutions"] == 1,
      f"fallback: {E.bindings}, {dict(E.fallbacks)}")

# 11a. A step the template never binds is no binding point: the product
#     and its operands carried as expressions, with no entry.
C, E = fresh()
o = E.add(E.add((B.pmul({(1,): 1}, {(2,): 1}), *[0, 0]), E.var(3)),
          E.add(E.var(1), E.var(2)))
o = (o[0], *E.peval(o[0]))
v = E.times(o, E.var(3), "never", (False, False, False))
check(E.bindings == [] and v[0] == B.pmul(o[0], {(3,): 1}),
      f"never bound: {E.bindings}")

# 11b. The plucker's powers of an element: only x, x^2 and x^4 are
#      points, after their product and as an operand that is not short.
#      On x1 the circuit has no variable for x1^2 or x1^4, so each stays
#      an expression and is a point (none) wherever it is an operand:
#      x^2 (k = 2); x^2 in x^3; x^2 twice and x^4 (k = 4); x^2 in x^5;
#      x^4 in x^7; x^4 twice in x^8; x^4 in x^9. Ten entries; x^3, x^5,
#      x^6, x^7 and the rest are none of them.
C, E = fresh()
P = B.Plucker(B.Logic(E))
xi = P.powers_of_x(E.var(1))
check(E.bindings == [None] * 10, f"powers of x1: {E.bindings}")
check(xi[15][0] == {(1,) * 15: 1}, "x^15 carried as x1^15")

# 12. The bytes of the section, written out by hand: bindings none, 4, 5,
#     none, 4; assertions 5 and 2. Each binding 0 for none or 1 + the
#     zigzag of the delta from the previous bound one (4 - 0, 5 - 4,
#     4 - 5: zigzag 8, 2, 1); each assertion the zigzag of its delta
#     (5 - 0, 2 - 5: zigzag 10, 5).
got = B.section_bytes([None, 4, 5, None, 4], [5, 2])
check(got == bytes([5, 0, 9, 3, 0, 2, 2, 10, 5]), f"section: {got.hex()}")

# 13. The certificate: census.py's walk part, its empty section replaced.
cert = B.certificate("c1", C1, [None, 4], [5])
st, res = B.CENSUS.census(C1, "gf2_128")
check(cert == res["certificate"][:-2] + bytes([2, 0, 9, 1, 10]),
      f"certificate: {cert.hex()}")

print(f"bindings-test: {passed} passed, {failed} failed")
sys.exit(1 if failed or not passed else 0)
