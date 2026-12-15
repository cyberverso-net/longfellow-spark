#!/usr/bin/env python3
"""A session whose device authentication digest e2 is p or above (#231).

e2 is SHA-256 of the device's COSE Sig_structure over the session
transcript and the document type (src/device_auth.ads gives the bytes).
About one session in 2^32 has e2 >= p, p the prime of P-256. This
project, upstream's C++ and, since its pull request 232 (fde2947a),
upstream's Rust take e2 modulo p as the public input of the signature
circuit (ADR 0098). A test of that needs such a session, and a session
needs the device's signature on its e2: the device's private key, which
no test document of upstream carries. So this script makes a credential
of its own from upstream's Mustermann document
(tests/vectors/upstream/mdoc/testcases/FAMILYNAME_MUSTERMANN_MDOC_3),
with three changes of the same lengths, and nothing else:

  - the device key in the MSO (deviceKeyInfo.deviceKey, -2 and -3) is the
    public key of a test key pair;
  - the issuer's signature (issuerAuth, the fourth element) is made with
    another test key pair, whose public key is the request's pkx and pky;
  - the device's signature (deviceAuth.deviceSignature, the fourth
    element) is made with the device's key over e2 of the new session.

The session transcript is the Mustermann case's, with the last eight
bytes of its last byte string (the hash of the handover's data, public
to both parties) replaced by a counter. The search for a counter that
gives e2 >= p takes about 2^32 SHA-256 compressions, minutes on a laptop
with several cores (--search); the counter found is recorded below, and
the default run rebuilds the files from it and checks them.

The test keys are derived from fixed labels: they are public, and the
credential is a test fixture, not a credential of anyone. ECDSA follows
FIPS 186-5 with SHA-256 over P-256, the nonce k derived from the key and
the message (a test fixture needs reproducible signatures, not secret
ones). Each signature is checked before it is written, and so is the
condition of the circuits that x(R) is below n (chapter 9 Section 6).

Writes tests/vectors/e2_session/: mdoc.bin, transcript.bin, request.txt
(pkx, pky, now, doc_type, e2 as the case files of upstream's documents
have them). Run: python3 -I tests/vectors/gen_e2_session.py [--search]
                         [--out DIR]
Exit status: 0 when the files are written and checked; 1 otherwise.
"""

import hashlib
import multiprocessing
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CASE = os.path.join(HERE, "upstream", "mdoc", "testcases",
                    "FAMILYNAME_MUSTERMANN_MDOC_3")
OUT = os.path.join(HERE, "e2_session")

#  The counter found by --search, in the last eight bytes of the
#  transcript's last byte string.
COUNTER = 1573821839

#  P-256 (FIPS 186-5, SEC 2 v2.0 Section 2.4.2).
P = 2**256 - 2**224 + 2**192 + 2**96 - 1
N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
A = P - 3
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
G = (0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
     0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5)


def fail(message):
    print("gen_e2_session: " + message, file=sys.stderr)
    sys.exit(1)


def on_curve(Q):
    x, y = Q
    return (y * y - (x * x * x + A * x + B)) % P == 0


def add(Q, R):
    if Q is None:
        return R
    if R is None:
        return Q
    if Q[0] == R[0] and (Q[1] + R[1]) % P == 0:
        return None
    if Q == R:
        lam = (3 * Q[0] * Q[0] + A) * pow(2 * Q[1], -1, P) % P
    else:
        lam = (R[1] - Q[1]) * pow(R[0] - Q[0], -1, P) % P
    x = (lam * lam - Q[0] - R[0]) % P
    return (x, (lam * (Q[0] - x) - Q[1]) % P)


def mul(k, Q):
    R = None
    while k:
        if k & 1:
            R = add(R, Q)
        Q = add(Q, Q)
        k >>= 1
    return R


def test_key(label):
    d = int.from_bytes(hashlib.sha256(b"longfellow-spark test key " + label).digest(), "big") % N
    return d, mul(d, G)


def sign(d, e, label):
    """ECDSA on the digest e (an integer below 2^256, taken modulo n);
    k from the key, the digest and a counter; x(R) below n required."""
    for i in range(1000):
        k = int.from_bytes(hashlib.sha256(
            b"longfellow-spark test nonce " + label + d.to_bytes(32, "big")
            + e.to_bytes(32, "big") + bytes([i])).digest(), "big") % N
        if k == 0:
            continue
        R = mul(k, G)
        if R[0] >= N:
            continue
        r = R[0]
        s = pow(k, -1, N) * (e % N + r * d) % N
        if r and s:
            return r, s
    fail("no nonce gave a signature")


def verify(Q, e, r, s):
    w = pow(s, -1, N)
    R = add(mul(e % N * w % N, G), mul(r * w % N, Q))
    return R is not None and R[0] % N == r


def head(major, n):
    if n < 24:
        return bytes([major << 5 | n])
    for ai, size in ((24, 1), (25, 2), (26, 4), (27, 8)):
        if n < 1 << (8 * size):
            return bytes([major << 5 | ai]) + n.to_bytes(size, "big")
    fail("length too large")


def item(b, i):
    """(major type, argument, offset of the content) of the item at i."""
    mt, ai = b[i] >> 5, b[i] & 31
    i += 1
    if ai < 24:
        return mt, ai, i
    size = {24: 1, 25: 2, 26: 4, 27: 8}[ai]
    return mt, int.from_bytes(b[i:i + size], "big"), i + size


def skip(b, i):
    mt, v, j = item(b, i)
    if mt in (0, 1, 7):
        return j
    if mt in (2, 3):
        return j + v
    if mt == 6:
        return skip(b, j)
    for _ in range(v * (2 if mt == 5 else 1)):
        j = skip(b, j)
    return j


def map_get(b, i, key):
    """The offset of the value of the map at i under the key (text or
    integer)."""
    mt, v, j = item(b, i)
    if mt != 5:
        fail("not a map at %d" % i)
    for _ in range(v):
        kmt, kv, kj = item(b, j)
        k = b[kj:kj + kv].decode() if kmt == 3 else (kv if kmt == 0 else -1 - kv)
        vj = skip(b, j)
        if k == key:
            return vj
        j = skip(b, vj)
    fail("no key %r" % (key,))


def array_get(b, i, n):
    mt, v, j = item(b, i)
    if mt != 4 or n >= v:
        fail("not an array of more than %d at %d" % (n, i))
    for _ in range(n):
        j = skip(b, j)
    return j


def bstr(b, i):
    """(start, end) of the content of the byte string at i."""
    mt, v, j = item(b, i)
    if mt != 2:
        fail("not a byte string at %d" % i)
    return j, j + v


def sig_structure(protected, payload):
    return (bytes([0x84, 0x6A]) + b"Signature1" + head(2, len(protected)) + protected
            + b"\x40" + head(2, len(payload)) + payload)


def device_prefix_suffix(transcript, doc_type):
    """The bytes of e2's input before and after the transcript."""
    dt = doc_type.encode()
    inner_len = 1 + 1 + 20 + len(transcript) + len(head(3, len(dt))) + len(dt) + 4
    payload_len = 2 + len(head(2, inner_len)) + inner_len
    prefix = (bytes([0x84, 0x6A]) + b"Signature1" + bytes([0x43, 0xA1, 0x01, 0x26, 0x40])
              + head(2, payload_len) + b"\xD8\x18" + head(2, inner_len)
              + bytes([0x84, 0x74]) + b"DeviceAuthentication")
    suffix = head(3, len(dt)) + dt + bytes([0xD8, 0x18, 0x41, 0xA0])
    return prefix, suffix


def e2_of(transcript, doc_type):
    prefix, suffix = device_prefix_suffix(transcript, doc_type)
    return int.from_bytes(hashlib.sha256(prefix + transcript + suffix).digest(), "big")


def with_counter(transcript, counter):
    return transcript[:-8] + counter.to_bytes(8, "big")


def search_slice(args):
    start, step, head_bytes, tail = args
    h = hashlib.sha256(head_bytes)
    c = start
    while True:
        x = h.copy()
        x.update(c.to_bytes(8, "big") + tail)
        d = x.digest()
        if d[:4] == b"\xff\xff\xff\xff" and int.from_bytes(d, "big") >= P:
            return c
        c += step


def search(transcript, doc_type):
    prefix, suffix = device_prefix_suffix(transcript, doc_type)
    head_bytes = prefix + transcript[:-8]
    workers = os.cpu_count() or 1
    with multiprocessing.Pool(workers) as pool:
        for c in pool.imap_unordered(search_slice,
                                     [(w, workers, head_bytes, suffix) for w in range(workers)]):
            pool.terminate()
            return c


def main(argv):
    out = OUT
    do_search = False
    while argv:
        a = argv.pop(0)
        if a == "--search":
            do_search = True
        elif a == "--out" and argv:
            out = argv.pop(0)
        else:
            fail("usage: gen_e2_session.py [--search] [--out DIR]")
    mdoc = bytearray(open(os.path.join(CASE, "mdoc.bin"), "rb").read())
    transcript = open(os.path.join(CASE, "transcript.bin"), "rb").read()
    request = dict(line.split(" ", 1) for line in
                   open(os.path.join(CASE, "request.txt")).read().splitlines())
    doc_type = request["doc_type"]
    #  The last byte string of the transcript ends the transcript, so its
    #  last eight bytes are the transcript's last eight bytes.
    last = array_get(transcript, array_get(transcript, 0, 2), 3)
    s, e = bstr(transcript, last)
    if e != len(transcript) or e - s < 8:
        fail("the transcript does not end with a byte string of eight bytes or more")

    counter = COUNTER
    if do_search or counter is None:
        counter = search(transcript, doc_type)
        print("gen_e2_session: counter %d (record it as COUNTER)" % counter)
    transcript = with_counter(transcript, counter)
    e2 = e2_of(transcript, doc_type)
    if e2 < P:
        fail("e2 of counter %d is below p" % counter)

    d_issuer, Q_issuer = test_key(b"issuer")
    d_device, Q_device = test_key(b"device")
    for Q in (Q_issuer, Q_device):
        if not on_curve(Q):
            fail("a test key is not on the curve")

    docs = map_get(mdoc, 0, "documents")
    doc = array_get(mdoc, docs, 0)
    if mdoc[map_get(mdoc, doc, "docType"):].find(doc_type.encode()) < 0:
        fail("the document type differs from the request's")
    issuer_auth = map_get(mdoc, map_get(mdoc, doc, "issuerSigned"), "issuerAuth")
    prot_s, prot_e = bstr(mdoc, array_get(mdoc, issuer_auth, 0))
    pay_s, pay_e = bstr(mdoc, array_get(mdoc, issuer_auth, 2))
    sig_s, sig_e = bstr(mdoc, array_get(mdoc, issuer_auth, 3))
    #  The payload is tag 24 over the MSO's byte string.
    payload = mdoc[pay_s:pay_e]
    if payload[:2] != b"\xD8\x18":
        fail("the MSO is not under tag 24")
    mso_s, mso_e = bstr(payload, 2)
    mso = payload[mso_s:mso_e]
    key = map_get(mso, map_get(mso, 0, "deviceKeyInfo"), "deviceKey")
    x_s, x_e = bstr(mso, map_get(mso, key, -2))
    y_s, y_e = bstr(mso, map_get(mso, key, -3))
    if x_e - x_s != 32 or y_e - y_s != 32:
        fail("the device key's coordinates are not 32 bytes each")
    base = pay_s + mso_s
    mdoc[base + x_s:base + x_e] = Q_device[0].to_bytes(32, "big")
    mdoc[base + y_s:base + y_e] = Q_device[1].to_bytes(32, "big")

    e1 = int.from_bytes(hashlib.sha256(
        sig_structure(bytes(mdoc[prot_s:prot_e]), bytes(mdoc[pay_s:pay_e]))).digest(), "big")
    r, s1 = sign(d_issuer, e1, b"issuer")
    if not verify(Q_issuer, e1, r, s1) or sig_e - sig_s != 64:
        fail("the issuer's signature")
    mdoc[sig_s:sig_e] = r.to_bytes(32, "big") + s1.to_bytes(32, "big")

    dev_sig = array_get(mdoc, map_get(mdoc, map_get(mdoc, map_get(mdoc, doc, "deviceSigned"),
                                                    "deviceAuth"), "deviceSignature"), 3)
    ds_s, ds_e = bstr(mdoc, dev_sig)
    r, s2 = sign(d_device, e2, b"device")
    if not verify(Q_device, e2, r, s2) or ds_e - ds_s != 64:
        fail("the device's signature")
    mdoc[ds_s:ds_e] = r.to_bytes(32, "big") + s2.to_bytes(32, "big")
    if skip(mdoc, 0) != len(mdoc):
        fail("the document no longer parses to its end")

    os.makedirs(out, exist_ok=True)
    open(os.path.join(out, "mdoc.bin"), "wb").write(bytes(mdoc))
    open(os.path.join(out, "transcript.bin"), "wb").write(transcript)
    with open(os.path.join(out, "request.txt"), "w") as f:
        f.write("pkx 0x%064x\n" % Q_issuer[0])
        f.write("pky 0x%064x\n" % Q_issuer[1])
        f.write("now %s\n" % request["now"])
        f.write("doc_type %s\n" % doc_type)
        f.write("e2 0x%064x\n" % e2)
        f.write("e2_mod_p 0x%064x\n" % (e2 - P))
    print("gen_e2_session: counter %d, e2 = p + 0x%x, written to %s" % (counter, e2 - P, out))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
