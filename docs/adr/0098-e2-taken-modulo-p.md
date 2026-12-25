# 0098 The device authentication digest is taken modulo p

## Status

Accepted (2026-12-15, with #231; decided by the maintainer on 14 December 2026, aligned with upstream). Amended on 2026-12-25, with #289: point 3 names the difference p only; a signature on a digest that differs from e2 by p - n also verifies for the session, and by n as in any ECDSA verifier. The issuer's digest is bound to its signature modulo p in the same way, though it is not a public input. Chapter 9 Section 6 lists both conditions.

## Date

2026-12-15

## Context

**What e2 is.**
- e2 is the SHA-256 digest of the structure the holder's device signs in a session: the session transcript, the document type and the device's namespaces, inside a COSE Sig_structure (`Device_Auth`, chapter 9 Section 3.1).
- It is a public input of the signature circuit, one element of the base field of P-256, whose prime is p.
- A digest is an integer below 2^256, and p is about 2^256 - 2^224. So a digest is p or above in about one session in 2^32. A party that chooses the session transcript can find such a digest with about 2^32 hashes. The test of this record found one in 92 seconds on a laptop.

**What the code did before.** Since the mDoc layer was written (pull request of 8 November 2026, ADR 0058), `Mdoc_Prover.Prove` and `Mdoc_Verifier.Verify` refused such a session with the status `E2_Not_In_Field`.
- The refusal followed the conversion of upstream's Rust at d5e6be7, which unwraps a conversion that fails at or above p, so it panics.
- Its reason was not recorded in a record. ADR 0058 does not mention it. Chapter 9 Section 6 listed it as a completeness condition, "e2 below p", on the relying party.

**What upstream does.**
- **Its C++ reduces e2 modulo p** when it builds the public inputs, at d5e6be7 and since: `lib/circuits/mdoc/mdoc_zk.cc` 200 to 201 and `lib/algebra/fp_generic.h` 278 to 282.
- **Its Rust does too since pull request 232** (fc7354c8, in fde2947a, the interoperability pin since ADR 0097): `push_nat_elt` in `rust/src/mdoc/runtime/v1/inputs/builder.rs`.
- **The witness is the same either way.** The ECDSA witness of the device's signature carries the 256 bits of the digest itself, not of its reduction.

**What the circuit checks.** The signature circuit verifies the device's ECDSA signature on the scalar whose 256 bits the witness gives, and checks that those bits, read as an integer E, equal the public input modulo p: `verify_circuit.h` at 0d92f80c accumulates E from the bits (line 181) and asserts it equal to the input e in the field (line 221). So the circuit binds E to the public input only modulo p:
- for a public input e, E is e, or e + p when e + p is below 2^256, that is when e is below 2^256 - p;
- the circuit accepts the honest witness of a session with e2 ≥ p, whose public input is e2 - p and whose bits are e2's.

## Decision

1. **e2 is taken modulo p**, as upstream's C++ and Rust take it. `Mdoc_Prover.Prove` and `Mdoc_Verifier.Verify` compute the public input with `Digest_Element`, which reads the digest big-endian as an integer below 2^256 and gives the field element of that integer modulo p (`P256_Field.From_Canonical`, Gold for every four limbs). Its postcondition states the reduction, at the level `Proof_Only`. The session is proved and verified.
2. **The status `E2_Not_In_Field` is removed.** No contract, no other unit, no command-line exit code and no vector names it: the command line prints the status by its name and exits 1 on every status but `Ok`.
3. **The soundness argument, in full.**
   - **Why the reduction cannot help a cheating prover.** The circuit has always tied the witness's digest bits to the public input only modulo p, with or without the refusal. So the reduction gives a cheating prover nothing it did not already have.
   - **What a cheating prover could do.** Make the circuit check a signature on E = e + p in place of e, where e is the digest of the session.
   - **What it would need.** A valid signature of the device on an integer that is not the digest of the session it is proving. A device signs only digests of structures it was shown. So the prover would need a second structure whose SHA-256 digest is the first digest plus or minus p, and a signature the device made on it.
   - **Why that is out of reach.** Finding such a pair of messages is a problem about SHA-256 no easier than a second preimage up to a fixed difference. Nothing is known to make it feasible. It is an assumption on SHA-256 of the kind of register row S5, here for the device's digest.
   - **The digest p.** Its public input is 0, the same as for the digest 0, so the circuit accepts a witness whose scalar is 0, for which the signature equation holds without the device's key. Before, this project refused it with the other digests at or above p. The soundness row "e2 not 0 modulo n" of chapter 9 Section 6 assumes that no one finds a structure whose digest is 0 or n; it now names p too. Finding one is a preimage of one of three fixed values, infeasible on the same assumption on SHA-256. The scalar is 0 modulo n only for the digests 0, n and p: the bits give the public input e or e + p, n is below p, and 2n is above 2^256.
   - **The issuer's signature** is untouched. Its digest is computed inside the hash circuit, not given as a public input.
4. **The completeness condition "e2 below p" goes** from chapter 9 Section 6. In its place, a soundness row, "e2 bound modulo p", on SHA-256, states the assumption of point 3. The soundness condition "e2 not 0 modulo n" stays, and names the digest p beside 0 and n (point 3).
5. **The test is a session with e2 ≥ p, both ways, at both versions.** No test document of upstream has such a session, and a session needs the device's signature on its e2. So `tests/vectors/gen_e2_session.py` makes a credential of its own:
   - upstream's Mustermann document;
   - test keys for the issuer and the device;
   - the device key in the MSO, and both signatures, replaced in place;
   - a transcript whose last eight bytes are a counter, found by search and recorded.

   The `cli` step proves and verifies the session here. The cross-check at every gate does two things on the proving machine:
   - it has upstream's verifier at fde2947a accept this project's proofs of the session;
   - it has this project's verifier accept upstream's proofs of the session, made by upstream's prover at fde2947a from the same credential.

## Alternatives considered

- **Keep the refusal.** It costs one session in 2^32 for an honest relying party, which retries with a fresh nonce. But a party that chooses the transcript can make a session fail on purpose, and upstream's two implementations accept what this project refused. It was a divergence without a reason recorded.
- **Refuse in the verifier only.** That would break the agreement both ways with upstream, for no gain in soundness (point 3).
- **Reduce in the witness too.** That gives bits of e2 - p, a signature the device did not make, so it would not verify. Upstream does not do it either.

## Consequences

- **The code.** `Mdoc_Prover` and `Mdoc_Verifier` (partition `mdoc`) lose one branch each and gain `Digest_Element` as a function with its postcondition. `Mdoc_Status` has 17 statuses.
- **The guide.** Chapter 9 Section 3.1 lists 17 statuses. In Section 6, the row "e2 below p" becomes the soundness row "e2 bound modulo p", the row "e2 not 0 modulo n" names the digest p, and chapter 10 Section 1 follows.
- **The tests.**
  - The `cli` step proves and verifies the session at both versions (`scripts/measure-mdoc.sh`).
  - The vectors step rebuilds the session from its counter and compares it byte for byte.
  - The cross-check runs the session both ways (`tests/vectors/upstream/prove_mdoc.rs`, new, and `verify_mdoc.rs`, which now reads a case from a directory).
- **The proof inputs change, under `src/`.** The gate proves from scratch.

## Verification impact

- The partition `mdoc` is proved again. `Digest_Element`'s postcondition rests on `From_Canonical`'s, Gold, and its loop invariant states the byte reversal.
- No contract of `Prove` or `Verify` changes: neither names the status.
- The reduction against upstream is tested, not proved, by the session both ways (register row V6 for the completeness this shows).

## References

- Upstream, longfellow-zk/longfellow-zk:
  - at d5e6be7: `lib/circuits/mdoc/mdoc_zk.cc` 200 to 201, `lib/circuits/mdoc/mdoc_witness.h` 652 to 662, `lib/algebra/fp_generic.h` 278 to 282, `rust/applications/mdoc_zk/runtime/src/concrete/builder.rs` 224 to 229;
  - at fde2947a: `rust/src/mdoc/runtime/v1/inputs/builder.rs` (`push_nat_elt`), upstream's pull request 232;
  - at 0d92f80c: `lib/circuits/ecdsa/verify_circuit.h` 181 and 221.
- [ADR 0058](0058-mdoc-layer.md), [ADR 0097](0097-the-interop-pin-at-fde2947a.md); [chapter 9](../guide/09-mdoc.md), Sections 3.1 and 6; [the trusted base](../guide/trusted-base.md), rows S5 and V6.
