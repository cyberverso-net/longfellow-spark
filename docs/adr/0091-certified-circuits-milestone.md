# 0091 Certified circuits: a proved checker for the registered circuits, with two proof backends

## Status

Accepted (2026-11-19, at the merge of pull request #204, the close of the guide milestone; proposed 2026-11-12, with #89, from the feasibility study of #88). Amends [ADR 0082](0082-order-after-the-memory-milestone.md): the milestone comes after the guide for the evaluator and before the certification block.

Note of 20 November 2026, block 1 (#168), on Decision point 1 and the Consequences on the conditions table. The checker's theorem has no hypothesis: an evaluation of the circuit that accepts implies the relation. The conditions are not hypotheses of that theorem. A condition of kind soundness is a named hypothesis of the relation's meaning (`H_` for the issuer, the relying party or SHA-256, `Fact_` for a fact about the circuit, `Limit_` for a known limit), stated outside the relation in `Mdoc_Relation.Hash.Conditions`; a condition of kind completeness is a constraint inside a clause, written as the circuit checks it. The hypotheses are predicates over the outputs of this project's parse, named as the model (register row R12); whether a second theorem proves the meaning against a model of the MSO is decided at block 5. Writing the relation added four conditions, accepted at the author's review of 24 November 2026: `H_Sha256` and `H_Digest_Preimage` (register rows S5 and S6), SHA-256 for the value digests, and identifiers below 24 characters at version 7. Chapter 10 Section 1.

Note of 25 November 2026, block 2 (#169), on the Lean backend. The order of x in GF(2^128) is proved in Lean by computation in the kernel (`decide +kernel`, no `native_decide`), so the fallback of the trusted vector is not taken. Five declarations of upstream's `formal/lfzk-v2/LfzkV2/Current/GeneratorChecks.lean` (`orderFactors`, `orderFactors_product`, `orderFactors_prime` with `prime_large_factor`, `primitive_order_of_check`) and the helpers of `formal/circuits/ECDSA/PowMod.lean` they use are ported into `lean/Upstream/`, statements unchanged, from upstream's commit 6ef3c750 on its main branch at 1424f50e. That is a deliberate departure from the Lean pin 7bf8a6b, because the declarations do not exist at the pin; the rest of the correspondence keeps the pin. The Lean theorems the SPARK proof cites enter through bridges, a ghost procedure whose contract states the theorem with a null body outside SPARK; the units proved with them are "Gold over Lean lemmas". The step `lean` runs on the proving machine; whether `verify` on GitHub Actions also runs it is recorded here when measured. The units of the gadgets are `Gadgets`, `Gadgets.Bits`, `Gadgets.Words` and `Sha256.Trace.Netlist.Gadget`, and the netlist is `Sha256.Trace.Netlist`: children of `Sha256.Trace` rather than of `Sha256`, so that they see its private round functions and the trace's.

Note of 25 November 2026, block 2 (#169), on Mathlib's cache and the gate, as measured. The step `lean` replays every declaration of the environment in the kernel with `leanchecker --fresh` at every gate, Mathlib's cached files included (4 min 50 s on the proving machine), after a negative test: a theorem `False` compiled with the kernel's check skipped, accepted by the build and the axiom check, is refused; at each release the imported Mathlib modules are also built from source, without the cache, beside the proof from scratch (`make lean-source`, 7 min 32 s for the build). On GitHub Actions the step runs in a job `lean` of its own, 2 minutes from an empty cache before the checker, and the job is a third required check of the gate (`docs/process.md`); `verify` does not run it. Register row L2 says what each of the three ways checks.

Note of 26 November 2026, block 3 (#170), on the meaning of a wire and the second limit of the checker. The shape of a meaning given above (a product node as two linear forms with a map from the pairs of their expansion to the wire's terms) is replaced by the model of [ADR 0093](0093-the-checker-model.md): a census of every wire of the registered pair found that 40 % of the hash circuit's wires, the mux of `assert_hash` among them, are neither a short linear form nor a product of two forms. This record names the second limit "absorbed factors", 12 on the hash circuit and 512 on the signature circuit, the count the feasibility study made inside the generator. The checker cannot see that count: it sees a wire's terms, and the expansion of those terms with the meanings of the wires they read. The limit is therefore stated for what the checker sees, as two constants of the checker's contract for each field: the number of terms of a wire, and the number of monomials (slots) of its expansion. Their values were measured on the registered pair by the census of #170: 128 terms and 128 monomials on the hash circuit, 769 and 769 on the signature circuit. A wire beyond either bound is refused with a status of its own. The certificate carries no count that the checker cannot verify. The first limit, the length of a form, is unchanged: 3 and 2.

Note of 28 November 2026, block 4 (#171), on the estimate. The figure of two to three weeks for block 4 predates [ADR 0093](0093-the-checker-model.md), and assumed an emitter writing forms and maps for `Local_Check` to check. A prototype of the catalogue, on the hash circuit, found every assertion that the clauses `Bits`, `Chain`, `Zero_Tail` and `Length` of the relation require. It also found that the generator's grouping of the gadgets' arithmetic makes the catalogue's match work through the definitions of the declared variables, not step by step. The estimate is 6.5 to 8 weeks. The block is split in two: #171, the walk on the registered hash circuit, with the certificate of [ADR 0094](0094-the-certificate-without-hints.md) and a values check of the four clauses; and #222, the catalogue and the proof of the four clauses.

Note of 29 November 2026, block 4b (#222), on piece 3. The certificate is no longer emitted by the instrumented generator. [ADR 0095](0095-the-catalogue.md) supersedes piece 3: the gadget instances are bindings written by an untrusted script, `scripts/bindings.py`, from the relation's side, and checked by the catalogue's proved matcher. No port of a gadget other than a fixed position or a role of an earlier required instance was found, by reading. The generator is not instrumented, and no copy of it is built. Piece 4's "the lemma of the gadget type the certificate names" becomes the template of upstream's function that the required set names.

## Date

2026-11-12

## Context

**The row that stays trusted.** The trust model lists the circuit files as trusted: this project proves that it evaluates a circuit as the specification says (`Eval_Circuit`, chapter 3), not what the registered circuit itself accepts. Upstream's Lean development says the same from the other side. `formal/AUDIT.md` (7bf8a6b) states that "the individual registered application's circuit semantics must also be related to the modeled trusted circuit". So an evaluator who accepts every proof of this project and every theorem of upstream still has to take on trust that the hash circuit checks a SHA-256 of a signed MSO, and the signature circuit an ECDSA signature.

**Why the circuit cannot simply be reread.** The registered files are the output of an optimising generator:

- common subexpressions are shared;
- constants are folded and factors absorbed;
- copies are inserted and the wires renumbered by the scheduler.

The boundaries of the gadgets do not survive in the terms. A check that reads ranges of terms as gadgets would be fragile; a check of what each wire means is not.

**What the feasibility study found (#88).**

- **The generator.** The version 7 pair was produced by upstream's C++ `circuit_maker` at 0d92f80c (12 January 2026, `lib/circuits/mdoc/`), not by the Rust compiler. It regenerates byte for byte at 0d92f80c and at d5e6be7, on arm64 and on x86-64.
- **The map of the wires.** An instrumented copy of the generator still writes the registered files byte for byte and maps every one of the 3,366,957 wires of the hash circuit to its gadget and call: 57.8 % one gadget node, 21.0 % shared, 6.0 % copies, 15.2 % rewritten, none without a source. The certificate can be extracted from the generator; a matcher that reconstructs the map from the terms is not needed.
- **The meanings.** A wire's meaning is a linear form with constant coefficients over declared wires. On the hash circuit the forms name at most 3 declared wires, and only on SHA-256. On the signature circuit they name at most 2, apart from the reconstruction of the two scalars from their 256 bits. The compiler absorbs at most 12 factors into one node of the hash circuit, and 512 in the signature circuit.
- **The local check.** Its lemma is proved in SPARK: if a certificate's map from the pairs of a product of two forms to a wire's terms passes an executable check, then the terms' sum is the product of the forms, for every assignment of the wires. Normalising a product of forms of length k costs k × k pairs.
- **The algebra of the gadgets.** What the gadgets compute are theorems of algebra over finite fields: words encoded in the multiplicative group, orders of elements, a Karatsuba product, the formulas of the curve. The SMT solvers behind GNATprove do not reach them. Lean 4 with Mathlib does: the lemma of `BitAdderAux` took 84 lines of code, with no `sorry` and no `native_decide`.
- **The signature circuit.** It needs gadget semantics beyond local identities. Upstream's `formal/circuits/ECDSA` models `verify_circuit.h` at the level of its gadgets, with a soundness theorem. At 7bf8a6b that theorem is vacuous (upstream issue 224); upstream's pull requests 225 and 215 fix it, and #122 tracks them.
- **The specification.** Chapter 9 Section 6, "Conditions for certifying the circuit", reads both circuits' assertions from the generator line by line. It states the conditions on the issuer, on the relying party and on the circuit under which the pair's guarantee holds.

## Decision

**A milestone, "Certified circuits": a proved checker that takes the registered circuit files as they are, with an untrusted certificate, and establishes what each circuit accepts.**

**The target.** The version 7 one-attribute pair `8d079211…`, the pair upstream's Lean certificates cover. The perimeter is the EU age-verification profile: one namespace, one attribute.

**The theorem.** If the checker accepts the circuit C with the certificate K, then for every public input x and witness w, `Eval_Circuit (C, x, w) = Ok` implies `Relation (x, w)`, the relation of the specification. A wrong or hostile certificate makes the checker refuse; it never accepts by mistake, because the implication is proved for every C and K. The theorem proves one direction: a circuit that accepts its inputs implies the stated relation on them. Completeness, that every valid credential is accepted, stays tested (register row V6).

**The pieces.**

1. **The relation specification**, ghost SPARK, one per circuit, at the level of bytes, words and field elements, with the list of public inputs and their meaning. The table "Conditions for certifying the circuit" of chapter 9 Section 6 is part of it. Each condition on the issuer or on the relying party is a hypothesis of the theorem, stated as such. Each condition on the circuit is either established by the checker or stated as a hypothesis.
2. **The reference netlist**, SPARK, Gold: the relation in straight-line form at word and bit level, proved equal to the specification.
3. **The certificate**, data, untrusted, emitted by the instrumented generator.
4. **The checker**, SPARK: Silver on any bytes and any certificate, Gold on the theorem. It walks the circuit in layer order and checks one local identity per wire. Each identity uses the lemma of the gadget type the certificate names for that wire.
5. **The evidence**: a command-line tool that prints the verdict with the circuit's identifier, its run in the gate, the chapters for the evaluator, the trust model and the register.

**Two proof backends, with one rule.** SPARK proves the structure, and Lean proves the algebra:

- Lean proves algebra only, never structure.
- The SPARK checker is the only code that reads the registered bytes.
- Every Lean lemma is cited by name in the SPARK contract that relies on it, with a correspondence table that gives the one statement in its two syntaxes. The trusted base register lists each one as "proved in Lean, bridged by reading".
- No `native_decide` counts as evidence.
- Lean and Mathlib join the trusted base. They are there already through upstream's proofs.

**Lean in the repository and in the gate.** It is decided here because it fixes the trusted base and what a green gate means:

- A folder `lean/` in the repository holds a Lake project.
- The toolchain 4.31.0 and Mathlib v4.31.0 are pinned in `lean-toolchain` and `lake-manifest.json`, the versions of upstream's `formal/`.
- Mathlib's compiled cache is fetched with `lake exe cache get` and never compiled in the gate. On the proving machine it lives in the home directory, where it is already installed.
- A step `lean` of `make check` builds the lemmas, and fails if a theorem does not close. It checks `#print axioms` on every lemma a SPARK contract cites: the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), so no `native_decide` and no `sorry`, as upstream's audit does for its own proofs.
- The digest of the Lean inputs (the Lake project, the pinned versions and the sources under `lean/`) joins the fingerprint of the proof inputs of [ADR 0088](0088-proof-inputs-and-the-reuse-of-a-proof.md), so that a changed lemma forces the run.
- Whether the `verify` workflow on GitHub Actions runs the step from the cache, or leaves it to the proving machine, is measured in block 2 and recorded there.

**The certificate's format.** For every wire:

- its class: gadget node, shared, copy or rewritten;
- its meaning, a linear form with constant coefficients over declared wires (wire 0 is the constant one), as a list of entries (coefficient, wire);
- for a bit the gadgets fold, the triple (c0, c1, wire): the bit is c0 + c1 · wire;
- for a product node, its two forms and the map from the pairs of their expansion to the wire's terms;
- the gadget instance it belongs to, and the type of the catalogue that gives the instance its meaning.

A form over other forms is expanded by the emitter, never by the checker.

**Two limits in the checker's contract**, distinct, so that a later generator that exceeds either is refused with a status of its own:

| Circuit | Form length (declared wires a meaning names) | Absorbed factors (in the construction of one node) |
|---|---:|---:|
| hash, over GF(2^128) | 3 | 12 |
| signature, over the base field of P-256 | 2 | 512 |

The reconstruction of a scalar from its 256 bits (`verify_circuit.h` 181 to 182 at 0d92f80c) is not a form: it is a declared gadget with its own lemma.

**The catalogue of gadget semantics**: one Gold lemma per gadget type across the two circuits, distinct from the word-level netlist. The netlist says what a circuit should compute; the catalogue says what each gadget's wires mean; the checker joins the two. The gadget functions of the two circuits reduce to twelve types:

| | Type | Gadgets (circuit) | Backend |
|---|---|---|---|
| G1 | Bit unpacking | `BitPlucker` (both) | Lean (the outputs are bits) and SPARK (the bit as a linear form) |
| G2 | Powers | `Polynomial::powers_of_x` (both) | SPARK, the local check |
| G3 | Words in the multiplicative group | `BitAdderAux` (hash) | Lean |
| G4 | SHA-256 compression | `FlatSHA256Circuit` (hash) | SPARK, against `Sha256` |
| G5 | Byte comparison | `Memcmp::leq` (hash) | SPARK |
| G6 | CBOR head | `CborByteDecoder` (hash) | SPARK |
| G7 | Routing in the MSO | the shifts, muxes and checks of `MdocHash` (hash) | SPARK |
| G8 | MAC over GF(2^128) | `MACGF2` (hash) | SPARK, the local check |
| G9 | GF(2^128) product over P-256 | `MAC::assert_mac`, `unpack_msg` (signature) | Lean |
| G10 | Element selection | `EltMuxer` (signature) | SPARK |
| G11 | Curve arithmetic and ECDSA | `VerifyCircuit` (signature) | Lean, upstream's ECDSA model |
| G12 | Scalar reconstruction | in `verify_signature3` (signature) | SPARK |

G3 rests on the order of α in the circuit's field. The milestone proves it in Lean by `decide`: the factorisation of 2^128 − 1 into nine primes and one test per prime, on a computable model of the field. If `decide` does not close in time, the stated fallback is a declared vector in the trusted base: the nine values, checked by the test harness.

**G11 reuses upstream's ECDSA model, on two conditions.**

- **Correctness.** The reuse is conditional on the merge of upstream's pull requests 225 and 215. #122 is a prerequisite of block 6. If they are not merged when block 6 opens, the fix is applied locally in a declared copy, and the evidence says so.
- **Ownership.** The bridge from the certificate's wires to the model's witness is this project's work and evidence, not a reading.

**Seven blocks.** The figures are an estimate from the costs the feasibility study measured, not a commitment:

| Block | Content | Estimate, weeks of work |
|---|---|---:|
| 1 | The relation specification of the hash circuit and its public interface, from chapter 9 Section 6 | 1 |
| 2 | The SHA-256 netlist and G4, with G1 and G3 in Lean | 2 |
| 3 | The checker core: the walk, its invariant, the local check, the two limits | 2 |
| 4 | The certificate's emitter and the hash circuit end to end | 2 to 3 |
| 5 | The rest of the hash relation: G5 to G8, the lint for issuers, the count of second occurrences | 2 to 3 |
| 6 | The signature circuit: G9 to G12 and the bridge to upstream's ECDSA model | 3 to 4 |
| 7 | The evidence, and the author's final review of the specification with the conditions table | 1 to 2 |
| | Total | 13 to 17 |

- **Block 6 starts after block 3**, in parallel with blocks 4 and 5. The checker core of block 3 is their common interface, and block 6 does not change it without a review.
- **Block 5** replaces upstream's "at least 96 bits of static security" (`mdoc_hash.h` 500 to 506 at 0d92f80c) with this project's own count of second occurrences, and provides the lint for issuers the conditions table announces.

**The risks.**

- The order of α (G3) may not close by `decide` in time: the fallback is stated above.
- The reuse of upstream's ECDSA model (G11) depends on upstream's fix: the condition is stated above.
- The Lean lemmas are a new kind of work for the project. How far it reaches on the algebra of the gadgets is not known in advance: the first block that writes them, block 2, measures it, and the estimate of the blocks is revised from that measurement.

**The place in the order.** After the guide for the evaluator, whose primer the checker's chapters build on, and before the certification block (ADR 0082, amended).

**The exit criterion.** Both circuits of the version 7 one-attribute pair are accepted by the checker, in `verify` and on the proving machine. The theorems are Gold, and the chapters are written for the audience of [ADR 0081](0081-audience-certification-evaluators.md). The trust model row on the circuits' semantics then reads: proved, under the specification of the relation and its conditions.

## Alternatives considered

- **A verified compiler in SPARK.** Rejected: it would not reproduce the bytes of upstream's optimising generator, so it would certify other circuits, not the registered ones.
- **Gadget templates over ranges of terms.** Rejected: the generator shares wires, folds constants and absorbs factors across gadget boundaries (15.2 % of the hash circuit's wires are rewritten), so a template breaks with every pass.
- **Equivalence checking without a certificate.** Rejected: it searches what the generator already knows. The certificate keeps the checker's work linear in the terms and its proof independent of the circuit's size.
- **A matcher that reconstructs the map from the terms.** Not needed: the instrumented generator maps every wire.
- **Everything in SPARK.** Rejected: the solvers do not reach the algebra of the gadgets (orders of elements, Karatsuba, the curve formulas); the lemmas would be trusted, not proved.
- **Everything in Lean.** Rejected: the registered bytes would be read by code outside the SPARK evidence of this project, and the checker would not be the executable this project ships and proves free of run-time errors.
- **The existing frameworks for the formal verification of arithmetic circuits** (the ACL2 libraries for R1CS and PFCS, Clean and the other Lean frameworks, Garden in Rocq). Rejected: they verify circuits written in their own language, or systems of equations a reader can follow, and their public examples stop at one component such as a hash function; none treats layered circuits of the sumcheck kind. The object here is a compiled and optimised file of 7.76 million terms in which the gadgets are no longer visible. Reference: Y. Hirai, "Comparison of formal verification frameworks for arithmetic circuits", ZK/SEC Quarterly, 19 November 2025.
- **Leaving the row trusted.** Rejected: it is the one row an evaluator cannot otherwise get past, and the feasibility study shows it can be closed in a measured time.

## Consequences

- The milestone "Certified circuits" opens after the guide for the evaluator. Its seven blocks become issues of the form Block, written from this record.
- `Local_Check`, the lemma of the feasibility study, enters a pull request of block 3 with its review. Until then it stays on the task branch of #88.
- The Lean development becomes part of the evidence an evaluator re-runs, in `lean/`, with its step in `make check`. Block 2 brings its first lemmas and the step, and records the measurement for `verify`.
- The guide gains chapter 10, the certified circuits, with one section per block. It opens with the table "Conditions for certifying the circuit": what must be true for the circuit to be certifiable comes first, then how it is proved.
- At the milestone's close, the trust model, the register and the Lean correspondence page change their rows on the circuits' semantics. The conditions table of chapter 9 Section 6 becomes the hypotheses of a theorem rather than a reading.

## Verification impact

None from this record: no code and no contract change. The milestone adds partitions, the step `lean` and the digest of the Lean inputs to the gate; each block records its own.

## References

- [ADR 0066](0066-lagrange-tables-by-prefix-and-suffix.md), [ADR 0070](0070-sumcheck-and-ligero-kernels-as-upstream.md): the associativity of the product with the logical equality `Same`, and the ring laws behind opaque wrappers, which the local check uses.
- [ADR 0081](0081-audience-certification-evaluators.md), [ADR 0082](0082-order-after-the-memory-milestone.md), [ADR 0089](0089-the-supported-mdoc-profile.md).
- Chapter 3 (`Eval_Circuit`), chapter 9 Section 6 ("Conditions for certifying the circuit"), the trust model, the Lean correspondence page.
- Upstream: `lib/circuits/mdoc/`, `lib/circuits/logic/bit_adder.h`, `lib/circuits/ecdsa/verify_circuit.h` at 0d92f80c; `formal/AUDIT.md` and `formal/circuits/ECDSA` at 7bf8a6b; upstream issue 224 and pull requests 225 and 215.
- #88 (the feasibility study), #89 (this record), #122.
