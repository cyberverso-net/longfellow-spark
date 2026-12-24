#!/usr/bin/env python3
"""The hostile cases of the catalogue's check on the registered hash circuit.

Writes, from the registered circuit and its pinned certificate, pairs
that the walk accepts and the catalogue's check must refuse (ADR 0095,
ADR 0099), and one certificate the reader must refuse:

- a binding changed: in the certificate's section of bindings, one
  binding point from the middle of the required set bound to the next
  variable, every other binding as it was (two entries of the section
  change, since each is the difference from the previous one);
- the plucker changed: in the circuit, the constant of the plucker's
  polynomial p_0 at x (the coefficient of x^1, bit_plucker.h 125 to 138)
  with its lowest bit flipped, and the identifier recomputed; the
  certificate is the pinned one with that identifier. The counts of the
  walk do not depend on any coefficient, so the walk accepts; every
  element the plucker unpacks then differs from the template's;
- a round constant changed: the circuit adds K_t to a round's words as
  the constant x^(K_t) of the sum as a product (G3); the constant of
  round 0, x^(K_0), replaced with x^(K_0 xor 1), K_0 with its lowest bit
  flipped, and the identifier recomputed as above. The round's template
  builds x^(K_0) from the bits of K_0, so the claim differs;
- the public inputs changed: in the circuit's header, npublic set to 0,
  every term as it was, and the identifier recomputed as above. The walk
  and the templates do not read npublic, but the protocol does: with no
  public input, input 0 is not fixed to one. The catalogue must not run
  on a header that is not the relation's layout;
- an output named: in the certificate's section of assertions, the last
  required assertion's term replaced with the number of the circuit's
  first output, the count of its terms plus one. The table of
  assertions holds the outputs after the terms (ADR 0099), so the
  number is read; the output's product is not the required one, so the
  claim does not close;
- version 3: the pinned certificate with its version made 3, every
  other byte as it was. Version 4 has the layout of version 3, but a
  version 3 certificate does not hold the required set as it now
  stands, so the reader refuses it (Old_Version).

Usage: catalogue-hostile.py CIRCUIT CERTIFICATE OUT_DIR. Writes
OUT_DIR/binding.lfck, OUT_DIR/plucker.lfc2 and OUT_DIR/plucker.lfck,
OUT_DIR/round.lfc2 and OUT_DIR/round.lfck, OUT_DIR/npublic.lfc2 and
OUT_DIR/npublic.lfck, OUT_DIR/output.lfck and OUT_DIR/version3.lfck,
and prints what it changed. Exit status 0, or 1 when the inputs are not
the registered pair as expected.
"""

import importlib.util
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests" / "vectors"))
import gen_circuit_vectors as cv  # noqa: E402

_spec = importlib.util.spec_from_file_location(
    "values_check", ROOT / "scripts" / "values-check.py")
vc = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(vc)


def uleb(n):
    return cv.uleb(n)


def zigzag(d):
    return 2 * d if d >= 0 else -2 * d - 1


def unzigzag(z):
    return z // 2 if z % 2 == 0 else -(z + 1) // 2


class Reader:
    def __init__(self, b, pos):
        self.b, self.pos = b, pos

    def nat(self):
        v, s = 0, 0
        while True:
            x = self.b[self.pos]
            self.pos += 1
            v |= (x & 0x7F) << s
            s += 7
            if x < 0x80:
                return v


def changed_binding(cert):
    """The certificate with one binding point rebound to the next
    variable, and a line saying which."""
    if cert[:4] != b"LFCK" or cert[4] != 4:
        sys.exit("catalogue-hostile: the certificate is not version 4")
    r = Reader(cert, 5 + 32)
    for _ in range(r.nat()):
        for _ in range(r.nat()):
            r.nat()
    nb_at = r.pos
    nb = r.nat()
    entries = []
    for _ in range(nb):
        start = r.pos
        entries.append((start, r.nat()))
    end = r.pos
    #  The bound variables, as the reader decodes them.
    prev, bound = 0, []
    for _, e in entries:
        if e == 0:
            bound.append(None)
        else:
            prev += unzigzag(e - 1)
            bound.append(prev)
    k = next(i for i in range(nb // 2, nb) if bound[i] is not None)
    m = next(i for i in range(k + 1, nb) if bound[i] is not None)
    new = list(bound)
    new[k] = bound[k] + 1
    #  Re-encode the two entries that change: k and the next bound one.
    out = bytearray(cert[:nb_at]) + uleb(nb)
    prev = 0
    for i, (start, e) in enumerate(entries):
        if new[i] is None:
            out += uleb(0)
        else:
            out += uleb(1 + zigzag(new[i] - prev))
            prev = new[i]
    out += cert[end:]
    return bytes(out), (f"binding point {k} of {nb}: variable {bound[k]}"
                        f" rebound to {new[k]}")


FLD = cv.FIELDS["gf2_128"]


def replaced_term(circuit, cert):
    """The certificate with its last required assertion's term replaced
    by the number of the circuit's first output, the count of its terms
    plus one (ADR 0099), and a line saying which."""
    st, circ, _, _ = cv.read_lfc2(FLD, circuit)
    if st != "ok":
        sys.exit("catalogue-hostile: the circuit does not parse")
    nterms = sum(len(terms) for _, _, terms in circ["layers"])
    r = Reader(cert, 5 + 32)
    for _ in range(r.nat()):
        for _ in range(r.nat()):
            r.nat()
    for _ in range(r.nat()):
        r.nat()
    na_at = r.pos
    na = r.nat()
    terms, prev = [], 0
    for _ in range(na):
        prev += unzigzag(r.nat())
        terms.append(prev)
    if r.pos != len(cert) or na == 0:
        sys.exit("catalogue-hostile: the section of assertions is not as "
                 "expected")
    new = terms[:-1] + [nterms + 1]
    out = bytearray(cert[:na_at]) + uleb(na)
    prev = 0
    for t in new:
        out += uleb(zigzag(t - prev))
        prev = t
    return bytes(out), (f"required assertion {na - 1} of {na}: term"
                        f" {terms[-1]} replaced with {nterms + 1}, the"
                        f" circuit's first output")


def old_version(cert):
    """The certificate with its version made 3, the bytes after it as
    they were: the layout of version 4, which the reader refuses."""
    return cert[:4] + uleb(3) + cert[5:], "version 4 made 3"



def constants(circuit):
    """The circuit's table of constants and the offset of its first."""
    c = cv.Cursor(circuit)
    c.take(4)
    for _ in range(7):
        c.nat()
    nconst = c.nat()
    first = c.pos
    return [cv.read_element(FLD, c) for _ in range(nconst)], first


def with_constant(circuit, cert, i, value):
    """The circuit with constant i set to value and its identifier
    recomputed, and the certificate with that identifier."""
    _, first = constants(circuit)
    at = first + FLD["size"] * i
    b = bytearray(circuit)
    b[at:at + FLD["size"]] = value.to_bytes(FLD["size"], "little")
    mutated = cv.with_id(FLD, bytes(b))
    ident = mutated[-32:]
    if ident == circuit[-32:]:
        sys.exit("catalogue-hostile: the changed circuit does not parse")
    return mutated, cert[:5] + ident + cert[5 + 32:], ident


def the_one(consts, value, what):
    hits = [i for i, v in enumerate(consts) if v == value]
    if len(hits) != 1:
        sys.exit(f"catalogue-hostile: {what} not found once")
    return hits[0]


def changed_plucker(circuit, cert):
    """The plucker's coefficient of x in p_0 with its lowest bit flipped."""
    consts, _ = constants(circuit)
    target = dict(vc.plucker_polynomials()[0])[1]
    i = the_one(consts, target, "the plucker's constant")
    mc, mk, ident = with_constant(circuit, cert, i, target ^ 1)
    return mc, mk, (f"constant {i} of {len(consts)} (p_0's coefficient of"
                    f" x) changed, identifier {ident.hex()}")


def x_power(n):
    """x^n in GF(2^128), x the element 2."""
    mul = FLD["F"].mul
    r, b = 1, 2
    while n:
        if n & 1:
            r = mul(r, b)
        b = mul(b, b)
        n >>= 1
    return r


def changed_round(circuit, cert):
    """x^(K_0) replaced with x^(K_0 xor 1)."""
    consts, _ = constants(circuit)
    k0 = vc.K256[0]
    i = the_one(consts, x_power(k0), "x^(K_0)")
    mc, mk, ident = with_constant(circuit, cert, i, x_power(k0 ^ 1))
    return mc, mk, (f"constant {i} of {len(consts)} (x^(K_0), K_0 ="
                    f" {k0:08x}) made x^({k0 ^ 1:08x}), identifier"
                    f" {ident.hex()}")


def changed_npublic(circuit, cert):
    """The header's npublic set to 0, the rest of the bytes as they were."""
    c = cv.Cursor(circuit)
    c.take(4)
    for _ in range(3):
        c.nat()
    at = c.pos
    npublic = c.nat()
    if npublic == 0:
        sys.exit("catalogue-hostile: npublic is already 0")
    b = circuit[:at] + uleb(0) + circuit[c.pos:]
    mutated = cv.with_id(FLD, b)
    ident = mutated[-32:]
    if ident == b[-32:]:
        sys.exit("catalogue-hostile: the changed circuit does not parse")
    return mutated, cert[:5] + ident + cert[5 + 32:], (
        f"npublic {npublic} made 0, identifier {ident.hex()}")


def main():
    if len(sys.argv) != 4:
        sys.exit("usage: catalogue-hostile.py CIRCUIT CERTIFICATE OUT_DIR")
    circuit = Path(sys.argv[1]).read_bytes()
    cert = Path(sys.argv[2]).read_bytes()
    out = Path(sys.argv[3])
    kb, what = changed_binding(cert)
    (out / "binding.lfck").write_bytes(kb)
    print("catalogue-hostile: " + what)
    gc, gk, what = changed_plucker(circuit, cert)
    (out / "plucker.lfc2").write_bytes(gc)
    (out / "plucker.lfck").write_bytes(gk)
    print("catalogue-hostile: " + what)
    rc, rk, what = changed_round(circuit, cert)
    (out / "round.lfc2").write_bytes(rc)
    (out / "round.lfck").write_bytes(rk)
    print("catalogue-hostile: " + what)
    nc, nk, what = changed_npublic(circuit, cert)
    (out / "npublic.lfc2").write_bytes(nc)
    (out / "npublic.lfck").write_bytes(nk)
    print("catalogue-hostile: " + what)
    ok, what = replaced_term(circuit, cert)
    (out / "output.lfck").write_bytes(ok)
    print("catalogue-hostile: " + what)
    vk, what = old_version(cert)
    (out / "version3.lfck").write_bytes(vk)
    print("catalogue-hostile: " + what)


if __name__ == "__main__":
    main()
