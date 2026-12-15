# A session whose device authentication digest is p or above

The files here are a test fixture for #231 ([ADR 0098](../../../docs/adr/0098-e2-taken-modulo-p.md)): a credential and a session whose digest e2, the SHA-256 digest the holder's device signs, is at or above p, the prime of P-256. It is made by `tests/vectors/gen_e2_session.py` and checked by the vectors step of `make check`, which rebuilds it and compares it byte for byte.

- **`mdoc.bin`** is upstream's Mustermann document (`../upstream/mdoc/testcases/FAMILYNAME_MUSTERMANN_MDOC_3/mdoc.bin`), with three changes made in place, each of the same length:
  - the device key in the MSO is the public key of a test key pair;
  - the issuer's signature is made with another test key pair;
  - the device's signature is made over e2 of the session below.
- **`transcript.bin`** is that case's session transcript, its last eight bytes replaced by a counter. The counter, 1573821839, was found by search (`gen_e2_session.py --search`, about 2^32 hashes, 92 seconds on a laptop with ten cores) and is recorded in the script.
- **`request.txt`** holds the issuer's test public key (`pkx`, `pky`), the case's date and document type, e2 and e2 modulo p.

The test keys are derived from fixed labels in the script. They are public: this credential is a fixture, not anyone's credential.

The `cli` step proves and verifies the session at both versions (`scripts/measure-mdoc.sh`). On the proving machine, the cross-check (`scripts/cross-check-upstream.sh`) runs it both ways against upstream's prover and verifier at the interoperability pin fde2947a.
