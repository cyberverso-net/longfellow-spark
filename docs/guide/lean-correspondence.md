# Correspondence with upstream's Lean proofs

Upstream proves the security of the Longfellow protocol in Lean. This project proves, in SPARK, that its own code has no run-time error and that its kernels compute the specification's formulas. This page shows how the two fit together, piece by piece, and what still connects them only by reading.

It is written for an evaluator who has to judge a chain of evidence from a formal model of the protocol down to the code that runs. The reference is longfellow-zk/longfellow-zk at fde2947a (28 November 2026), directory `formal/`: in particular `formal/README.md`, `formal/AUDIT.md` and `formal/lfzk-v1/README.md`. The citations of upstream's code stay at d5e6be7, and the interoperability pin is fde2947a too ([ADR 0097](../adr/0097-the-interop-pin-at-fde2947a.md); the table of upstream's commits is in [the trust model](trust-model.md)): the Lean development is a model of the protocol, and the protocol of version 1 is the same at both commits (the reading of #209 to 80ed72e3; upstream's pull request 232 changes how the Rust runtime handles its inputs, not the protocol). Until 14 December 2026 this page cited the commit 7bf8a6b (26 October 2026); what was said of it, and why it changed, is in [The earlier reference](#the-earlier-reference-7bf8a6b).

**Before reading:** the primer's account of how strong the guarantee is ([A11.4](00-primer-cryptography.md#a114-how-strong-is-the-guarantee)) and the register's rows S1 and S2 ([the trusted base register](trusted-base.md)).

## What upstream proves

Upstream's Lean development (Lean 4.31.0 with Mathlib) models the v7 mDoc protocol: the hash circuit over GF(2^128) and the signature circuit over the P-256 base field, on one Fiat-Shamir transcript, linked by a two-field MAC. Each circuit is a padded, layered sumcheck followed by Ligero V1 at rate 1/7 with 132 opened columns. This is the configuration this project implements, Longfellow V1. Upstream's V2 (projective sumcheck and Polygero) is a different protocol, not in any draft, and not implemented here.

The notions of the table, in the primer:

- **soundness and extraction**, and what a bound such as (N + tA) / 2^125 means as bits of security: [A11.4](00-primer-cryptography.md#a114-how-strong-is-the-guarantee), with the cheating prover of [A12.1](00-primer-cryptography.md#a121-the-cheating-prover);
- **zero knowledge** and the zero pattern of the six message blocks: [A11.4](00-primer-cryptography.md#a114-how-strong-is-the-guarantee) and [A12.2](00-primer-cryptography.md#a122-the-curious-verifier);
- **what a Lean theorem is**, what makes it trustworthy, and how its chain of evidence meets this project's SPARK proofs: [B8.1, B8.2 and B8.5](00-primer-spark.md#b8-lean-and-spark-two-kinds-of-proof), with the rule on `native_decide` in [B8.6](00-primer-spark.md#b86-the-rule-on-native_decide-and-upstreams-own-evidence).

| Property | Result in Lean | Theorem |
|----------|----------------|---------|
| Knowledge soundness of the pair of circuits, 1 to 4 attributes | 125-bit security in an ideal model of the transcript (below): the probability that both verifiers accept, with the MAC key the transcript gives, and that no witness pair can be extracted from the proof is at most (N + tA) / 2^125, for N queries to the transcript and tA to the Merkle hash; 33,628,000 / 2^256 with no query | `LfzkV1.V7Soundness125.annotated_fs_knowledge_soundness_125` (`formal/lfzk-v1/LfzkV1/V7Soundness125.lean`) |
| Zero knowledge, 256-bit nonces | the advantage of any observer that makes Q queries to the Merkle hash after the proof is at most Q / 2^256 + 2^-360, at the four v7 Ligero geometries; the simulator receives the zero pattern of the six common message blocks, and nothing else when no block is zero (`v7mac_twofield_zk_nonzero`); below 2^-128 for Q below 2^128 (`v7_bound_lt_128`) | `LfzkV1.V7ZkProfile.v7mac_twofield_zk_deployed_padding` (`formal/lfzk-v1/LfzkV1/V7ZkProfile.lean`) |
| Non-vacuity of the two | every hypothesis of each theorem holds in an explicit toy instance, at the four hash profiles: the hypotheses can hold together | `LfzkV1.V7Soundness125Instance.v7_soundness_125_inhabited`, `LfzkV1.V7ZkProfileInstance.v7_zk_deployed_padding_inhabited` (upstream's pull request 232) |
| The ECDSA circuit | stated: soundness and completeness of the signature circuit's verification; at fde2947a the two theorems still hold only vacuously on real keys (the note below) | `ecdsa_circuit_soundness`, `ecdsa_circuit_completeness` (`formal/circuits/ECDSA/`) |

**Not vacuous, and not shown for the deployed system.** A theorem whose hypotheses can never hold together is true and says nothing: that happened to the 116-bit endpoints of the earlier reference. The two toy instances exclude it for the two results above. They do not show that the hypotheses hold for the registered circuits or for any implementation. The circuits of the toy have no gates (only the right number of layers), the field is the abstract field of 2^128 elements, the public inputs carry no data, the soundness toy makes no query and the zero-knowledge toy has no witness rows. What they establish is the consistency of the hypotheses; whether the deployed system meets them is the subject of [Where the Lean proofs stop](#where-the-lean-proofs-stop).

**The ideal model of the transcript.** The soundness theorem samples a uniform table of answers at every prefix of the transcript (the "ideal prefix oracle"), into an abstract alphabet of coins, and a uniform tape of Merkle answers. The prover's output carries, besides the proof, the opening sets and the MAC multiplier as annotations, which upstream's Rust derives by replaying the transcript. Upstream also proves, in `LfzkV1.V7SamplerAudit125`, that the deployed sampler cannot realise this model literally: each hash profile has at least 2^396 sets of 132 opened columns (`opening_sets_lower_bound`), and a deterministic expansion of a 256-bit digest reaches at most 2^256 of them (`digest_opening_support`); an exactly balanced decoder gives positive probability to two equal coordinates, which distinct AES counter blocks exclude (`init_decoder_has_diagonal`). No endpoint uses these three theorems: they state the distance between the model and the deployed sampler. That distance is register row S2.

**The axioms.** The two theorems and the zero-knowledge toy use only Lean's three standard axioms. The soundness theorem takes as a hypothesis that the parameter rows of the four hash profiles and of the signature circuit are valid, and upstream proves that validity with `native_decide` (`CertifiedV1.v7Hash{1..4}_valid`, `CertifiedV1.v7SigHahn_valid`, `LigeroV1Rows.v7SigHahn_valid`): the soundness toy depends on those six facts. So the 125-bit result, applied to the v7 rows, rests on Lean's compiler as well as its kernel, as the rule of [B8.6](00-primer-spark.md#b86-the-rule-on-native_decide-and-upstreams-own-evidence) explains. `formal/AUDIT.md` allows `native_decide` only for the numerical rows of V1, and upstream's audit (`formal/scripts/Audit.lean`) finds no `sorry`, `admit` or `axiom` of its own. The axioms were printed by this project from upstream's `formal/` at fde2947a, with Lean 4.31.0 and Mathlib v4.31.0 at fabf563a, on 14 December 2026; the gate does not run it. To reproduce it, in a copy of upstream's `formal/` at fde2947a, with Mathlib from its cache:

```sh
lake build LfzkV1.V7Soundness125Instance LfzkV1.V7ZkProfileInstance
```

then `#print axioms` on each of `LfzkV1.V7Soundness125.annotated_fs_knowledge_soundness_125`, `LfzkV1.V7ZkProfile.v7mac_twofield_zk_deployed_padding`, `LfzkV1.V7Soundness125Instance.v7_soundness_125_inhabited` and `LfzkV1.V7ZkProfileInstance.v7_zk_deployed_padding_inhabited`, in a file that imports the two modules and is run with `lake env lean`.

**The ECDSA row, read with care.** The specification `StandardEcdsaVerify` (`formal/circuits/ECDSA/EcdsaSpec.lean`) and the hypothesis `h_pk_order` of the soundness theorem compare `[order]·PK` with the point at infinity by structural equality, `(0, 1, 0)`, where the curve operations leave a projective point `(0, Y, 0)` with Y other than 1. For a real P-256 key the premise is therefore false and the two theorems hold vacuously (upstream's issue 224, 3 November 2026). Upstream's pull requests 225 and 215 replace the equality with the projective equivalence `ProjectiveEquiv`. Neither is merged at fde2947a, where `EcdsaSpec.lean` line 31 still compares with `infinityPoint`. So this row is no evidence: what covers the signature circuit is this project's Gold proof that a circuit is evaluated as its terms say, and the upstream proofs and vectors it reproduces; what the circuit computes stays trusted (register row R2, ADR 0011). The row is reread at their merge (issue #122).

The components behind the two results are proved too, among them: the sumcheck rounds and chains (`SumcheckV1.sumcheck_step_reduction`, `sumcheck_multi_reduction`, `sumcheck_multi_completeness`), the extraction of Ligero V1 (`Ligero.V1.scalarGap_extraction_failure`), the distance of the Reed-Solomon code (`ReedSolomon.evaluation_code_minimum_distance`) and the binding of Merkle prefixes (`Merkle.MH.PrefixBindingGame.bad_ratio_le`), all present at fde2947a.

## The earlier reference, 7bf8a6b

Until 14 December 2026, when [ADR 0096](../adr/0096-the-lean-reference-at-fde2947a.md) moved the reference, this page cited upstream at 7bf8a6b (26 October 2026), with the circuit premises word for word those of the earlier commit d9d8d6a. Its rows were: soundness at 116 bits through the endpoints `LfzkV1.CompiledZk.FlatV7Headline.v7Hash{1..4}_deployed_fs_extraction_116_circuit` and `v7Hash{1..4}_deployed_fs_false_statement_116`; zero knowledge through `CompiledLongfellowZkV7Mac.v7mac_twofield_zk_q115` (at most 2^-127 against 2^115 Merkle queries) and `v7mac_twofield_zk_stat542` (542-bit nonces, at most 2^-131); witness indistinguishability through `CompiledLongfellowZk.compiled_longfellow_wi` and `CompiledLongfellowZkV7Mac.twofield_wi_v7`. Upstream's main at 80ed72e3 (25 November 2026) removed the 116-bit endpoints and the v7 rows of zero knowledge and witness indistinguishability, and put the two results of the table above in their place; the generic `compiled_longfellow_wi` remains. Two facts of the earlier reference stay on record.

**The 116-bit endpoints.** At 7bf8a6b the two 116-bit endpoints of each of the four hash profiles (`v7Hash{1..4}_deployed_fs_extraction_116_circuit` and `v7Hash{1..4}_deployed_fs_false_statement_116`) take two hypotheses that cannot hold together.

- `hC : Fintype.card C = 2 ^ 256`: the transcript's answers are 256-bit values.
- `H : CircuitSide …`, the hash side. Among its fields, `decodeQuery : C → Qry` reads the set of opened columns from an answer. `hbalQuery` bounds by `kq` the number of answers that give each set, and `hkq` requires `kq · card Qry ≤ card C`.

A set of 132 columns out of 3,230 is one of C(3230, 132), about 2^790, choices; more for the other profiles. So `hkq` forces `kq = 0`. Then for any answer c, the answers that give the set `decodeQuery c` number at least one, c itself, and `hbalQuery` bounds them by 0. No configuration meets both hypotheses: the theorems are true of none, as the ECDSA theorems are, and they are no evidence.

The argument is checked by Lean against upstream's `formal/` at 7bf8a6b. The check was run on 26 November 2026, with Lean 4.31.0 and Mathlib v4.31.0, and this project's gate does not run it. The file is [`lean-checks/upstream-7bf8a6b-v7-116-hypotheses.lean`](lean-checks/upstream-7bf8a6b-v7-116-hypotheses.lean). For each of the eight endpoints it derives `False` from the binders of the statement as stated. To reproduce, from upstream's `formal/` at 7bf8a6b with Mathlib v4.31.0 at `../../mathlib4`, as upstream's `lakefile.toml` requires:

```sh
lake build LfzkV1.FlatV7All
lake env lean upstream-7bf8a6b-v7-116-hypotheses.lean
```

Lean prints the eight theorems and their axioms. The lemma that carries the argument uses only Lean's standard axioms. The `native_decide` facts listed with the eight theorems are upstream's, named in the statements' own types.

**The 115-bit pair rows.** At the same commit, the earlier pair rows `CompiledZkProfileRows.v7P256Sha{1..4}_zk_circuit_tsec_sepMac` (in `CompiledZkProfileSepMac.lean`) bound the same kind of event by (1 + tA + N) · 2^-115. They put no bound on the size of `C`, so the argument above does not apply to them. They are proved under hypotheses whose joint satisfiability is not established, and upstream builds no instance of them. What was known of those hypotheses:

- upstream checks the circuit premises (`WellFormedP`, `Isolated`, `DeadEnd`) on the registered files, with inspectors written in Rust, outside Lean;
- it builds balanced decoders on an ideal alphabet (`IdealSampler`);
- it assembles no complete `CircuitSide` in Lean, nor the records the zero-knowledge rows take.

They are still in the development at fde2947a (`CompiledZkProfileSepMac.lean`, with `v7SigHahn_zk_circuit_tsec`, 127 bits for the signature circuit alone, and `v7Hash{1,2,3,4}_zk_circuit_tsec`, 115 bits for the hash circuit alone), and this page does not cite them: the 125-bit result supersedes them as upstream's headline, and is the one shown not vacuous.

## Where the Lean proofs stop

The theorems are about a verifier written in Lean. To carry them over to real code, one needs the one-way implication "whenever the code accepts, the Lean verifier accepts the same statement and proof, with the same challenge distribution". Upstream keeps it as a premise: "Linking these maps and the circuit relation to the compiled Rust or C++ verifier remains a premise" (`formal/lfzk-v1/README.md`, the row "Verifier correspondence"), and "the kernel does not certify Rust machine semantics" (`formal/AUDIT.md`). The premise `CircuitSide` holds what the code must agree on: the public-input maps, `CodeAgreesP`, the initial points, the message readers, the placement in the tableau, the domains and the size bounds. The 125-bit result adds two: the proof's messages are canonical, one valid encoding for each content (`wire`, `hvalid`, `hwire`, `hwmsgs`, `hwresp`), and the public input of the signature circuit can be recovered from the transcript's prefix (`hsigPub`).

The other premises upstream lists are:

- **The circuits.** `WellFormedP`, `Isolated` and `DeadEnd` hold on the registered circuits. Upstream checks them with Rust tools outside Lean, and the identification of the circuit files with Lean's `QuadCircuit` data is outside Lean too. This project checks `Isolated` and `DeadEnd` itself, when it loads a circuit.
- **The challenge sampler.** Each answer of the transcript is drawn from an ideal prefix oracle into an abstract alphabet, with exact balance for every decoder role. The correspondence with SHA-256, the AES expansion and the rejection samplers is not proved, and `V7SamplerAudit125` proves it cannot be literal (register row S2).
- **The hash model.** A Merkle random oracle and an independent transcript oracle (register row S2). For zero knowledge the two Merkle trees have independent, typed oracles; upstream's README notes that its Rust shares one SHA-256 input space and the same 64-byte node encoding between them.
- **The annotations.** The soundness theorem reads the opening sets and the MAC multiplier from the prover's output, where Rust derives them by replaying the transcript. The link between the annotation and the replay is "a standalone step toward a bridge" (the row "Commitments and transcript").
- **The commitments and the transcript.** The byte encodings, the field arithmetic and the byte-level transcript are implementation obligations.
- **The MAC.** Each circuit enforces its own tag equation, tag = (av + share) · message, on the common value. This is a property of the circuits, assumed (register row R2). The soundness theorem adds a condition on the key: the MAC multiplier `av` carried with the proof is the decoded answer of the transcript oracle at the key point, after the two Merkle roots (the third conjunct of the event of `annotated_fs_knowledge_soundness_125`; the decoder is exactly balanced over 2^128 values). Its premises `hrowSatH` and `hrowSatS` state the tag equation for every satisfying assignment of each circuit. In words: the key is drawn from the transcript after both commitments, so that neither circuit's prover can choose it after seeing the other. This is an obligation of the mDoc layer: the prover derives `av` from the transcript at the two roots as `mac.rs` does, and the verifier recomputes it there; the correspondence table carries it in the MAC row.

### The premises of the 125-bit result, read against this code

The premises of `annotated_fs_knowledge_soundness_125` (`formal/lfzk-v1/LfzkV1/V7Soundness125.lean`, lines 33 to 66 and 209 to 245) are of two kinds. Some are choices of the model: the uniform tape and prefix table, the abstract alphabet of coins with exactly balanced decoders, the sizes of the digests (2^256) and of the MAC field (2^128), the length of the tape, and fields fixed only by their number of elements. They are register row S2. The others are facts of the deployed system, which an implementation must meet. This table reads each against this project's code; "upstream's" means it holds here because this project's bytes are upstream's, tested byte for byte, and holds there only as upstream's own premise.

| Premise (Lean name) | What it asks | Here |
|---|---|---|
| `Hash`, `Signature : CircuitSide` | the circuits are the registered ones, with the verifier's maps (`pubIn`, `CodeAgreesP`, placement, domain, `respOf`) and `WellFormedP`, `Isolated`, `DeadEnd` | The circuit premises are checked on load (the matrix below). The circuits' content is register row R2, reduced for four clauses of the hash relation by [chapter 10](10-certified-circuits.md). The verifier's maps: by reading, row by row, in the matrix. |
| `hH`, `hS` | the parameter rows of the four hash profiles and of the signature circuit are valid | Upstream's, by `native_decide`. The geometry of the two registered circuits is held by hash in the supported profile ([chapter 9](09-mdoc.md)). |
| `hleafH`, `hnodeH`, `hleafS`, `codecH`, `codecS` | a leaf is a 32-byte nonce and the column, 16 bytes per element on the hash side and 32 on the signature side; a node is 64 bytes | The layout of leaves and nodes is proved ([chapter 5](05-ligero.md)); the bytes are upstream's, tested. |
| `wire`, `hvalid`, `hwire`, `hwmsgs`, `hwresp` | each message of the proof has one valid encoding, and the reader recovers it | Not established here as the model states it. The readers are proved to return, on `Ok`, structures of the shape they promise, and a P-256 element is refused at or above p; that no two valid encodings carry the same content is not proved. |
| `hsigPub` | the public input of the signature circuit can be recovered from each prefix of its transcript | Not read against this code. |
| `hrowSatH`, `hrowSatS`; the third conjunct of the event | every satisfying assignment meets its circuit's tag equation; the multiplier is the transcript's answer at the key point | The six products of the tag equation are proved (Gold); that the circuits enforce it is register row R2 (block 6 of the certified circuits for the signature circuit); av is drawn after both roots, by reading and tested (the MAC row of the matrix). |
| the annotations (`claimH`, `claimS`, `avOf`) | the opening sets and the multiplier carried with the proof | Derived by replaying the transcript, as upstream's Rust does; tested byte for byte (register row S3). |

So the 125-bit result is evidence for this code under the premises the table marks as by reading, upstream's or not established, and under row S2; it is not a theorem about this code.

## The implementation obligations, and what this project proves of them

`formal/AUDIT.md` lists what the Lean theorems leave to the implementation. This is where this project's proofs meet upstream's.

| Obligation upstream leaves | Here |
|----------------------------|------|
| Limb arithmetic and overflow | Proved: both fields are Gold against reference models, and no run-time error occurs anywhere in the proved units (chapters 1 and 2). |
| Allocation bounds | Proved: the working sets are sized from the circuit and the geometry, and every index is in range (chapter 6). |
| Parser validation | Proved: the circuit reader, the proof reader and the Ligero reader return, on `Ok`, structures of the shape they promise (chapters 5 and 6). |
| Serialisation | Proved for the layout: the writers write exactly the proof's length, in the shape the readers accept (chapter 7). That they rewrite every proof identically is tested. |
| Domain and hash encodings | Proved for the layout of leaves and nodes, and for the frames of the transcript on a ghost sequence of the absorbed bytes (chapter 4); SHA-256 and AES-256 are tested against FIPS vectors (register row V1). |
| The SHA and AES expansion and the rejection samplers | Tested byte for byte against Appendix B.2 and the upstream proofs; the ideal sampler stays an assumption, here as upstream (register row S2). |
| Byte-level transcript equivalence | Tested: the replayed challenges match the upstream proofs byte for byte (register row S3). |
| The registered circuit's semantics | Trusted, here as upstream: the circuit files are taken as to what they compute (register row R2, ADR 0011). |

## The matrix

For each element of the Lean model, the unit of this project that implements it, and what connects the two. "Proved" means proved by GNATprove in this project; "by reading" means a reviewer compares the two definitions.

| Lean model | This project | Link |
|------------|--------------|------|
| `QuadCircuit`: layers of terms ⟨g, h0, h1, v⟩, `ninp`, `npub`; layer 0 is the output layer | `Sumcheck_Algebra.Circuit`. The verifier and the prover load the packed form, `Packed_Circuits.Packed_Circuit`, with `Circuit_Reader.Read_Packed` from the LFC2 bytes, and the circuit of the model is its ghost expansion `Expand (P)` (ADR 0080); `Circuit_Reader.Read`, the expanded circuit, is the oracle of the tests | Proved: on `Ok`, `Read_Packed` returns a valid packed form whose expansion is a well-formed circuit of this shape, with the premises `Isolated` and `Dead_End`, and its identifier recomputed from the walk of its terms (or, for a pinned file, the identifier of the list, ADR 0074); `Read` proves the same on the circuit it returns, and `Read_Packed` is tested against it term for term on every shipped circuit. Tested, not proved: that the terms are the ones the bytes encode. The expansion of deltas, segments and tokens agrees with upstream on the vectors (ADR 0048), and the identifier relates the terms to a hash, not the bytes to the terms. Lean's premise "the circuit is the artifact's bytes" thus rests on a proved structure, a tested decoding, and an agreement of the two shapes checked by reading. |
| `WellFormed`: wire indices in range, `nv <= 2^logw`, `0 < npub <= ninp` | `Well_Formed`, the type predicate of `Circuit`, stated on `Expand (P)` by the postcondition of `Read_Packed` and asked of it, at level `Proof_Only`, by `Zk_Verifier.Verify` and `Zk_Prover.Prove`; the sizes the two programs compute come from `Shape_Of (P)`, proved to satisfy `Shape_Ok`, the part of `Well_Formed` that names no term | Proved, and stricter on the indices: each term reads only wires of its own layers. Not checked: `0 < npub` (see below). |
| `OneWire`: input wire 0 is the public constant 1 | `Zk_Verifier.Verify` (`Public_Input_Not_One`) and `Zk_Prover.Prove` (`Input_Not_One`) | Proved: each status is returned exactly when the circuit has public inputs and the first is not 1. A circuit without public inputs is accepted as upstream accepts it; its wire 0 is private, and such a circuit lies outside the Lean model. |
| `Isolated`: an assert-zero term is the only term on its output wire | `Circuit_Reader.Read_Packed` and `Read` (`Not_Isolated`), against the ghost predicate `Isolated`, on `Expand (P)` for the packed form | Proved: on `Ok` the circuit, or the expansion, satisfies the predicate. The predicate transcribes Lean's definition; the agreement is by reading. |
| `DeadEnd`: no term reads an assert-zero wire of the layer below | `Circuit_Reader.Read_Packed` and `Read` (`Not_Dead_End`), against the ghost predicate `Dead_End` | Proved, as for `Isolated`. |
| `Satisfied`: every assert-zero hand product is zero at the honest wires, every output is zero | `Packed_Eval.Eval_Circuit` (Gold), the prover's evaluation of the packed circuit from the walk: its status is "all assertions hold and every output is zero", stated on `Expand (P)` (ADR 0080). The expanded `Eval_Circuit` of `Sumcheck_Algebra` (Gold against the same references) is the oracle `prover_kat` compares it with | Proved against `Z_Ref` and `Layer_Holds` on the expansion; the agreement with `Satisfied` is by reading. The factor order differs (we write w(h1) w(h0)), which is the same value. |
| Padded sumcheck rounds, p(1) := claim − p(0), no cleartext round check (`SumcheckV1.sumcheck_step_reduction`) | `Sumcheck_Verifier.Symbolic_Round` (Gold by definition) and `Verify_Layer` | Proved that the code computes this formula; agreement with the model by reading. |
| `begin_circuit` puts both claim points at G | `Verifier_Core`: the first `Claims_State` has HC0 = HC1 = G | By reading. |
| The next points are the interleaved even and odd challenges | `Verify_Layer`: even rounds feed HC0, odd rounds HC1 | By reading. |
| The layer coefficient `bind_gh_all` at the layer's own `beta`, assert-zero terms replaced by `beta` (`prep_v`) | `Bound_K` and `Eval_Bound_Quad` (Gold), and `Eval_Bound_Quad_T` (Gold against the bindeq form of Section 6.2). The verifier computes them from the packed form with `Zk_Verifier.Bound_Quads`, through `Packed_HQuad.Bind_Quad_Packed` and `Eval_Bound_Quad_Packed` (Gold against the same references on the layer of `Expand (P)`, ADR 0080, ADR 0073); the prover takes them from its own sumcheck, `Sumcheck_Prover.Prove` on the packed circuit, through `Bind_Merge` and the rounds (ADR 0071). Each result is proved equal to `BQ_Ref` on `Expand (P)` and asserted at the two calls of `Verifier_Core` | Proved against the formulas; the agreement of the bindeq form with eq is tested (register row V9), and the packed path is tested against `Eval_Bound_Quad` and `Eval_Bound_Quad_T` on the expanded layers in `sumcheck_kat`, `circuit_kat` and `first_step_bench --check`. |
| Each layer emits its finalize row and quadratic triple | `Verify_Layer` and `Lqc_Triples`; the pad layout `Lemma_Pads_Below` | Proved: the layout of the triples and the bounds on every emitted term. |
| The input row: the `alpha_in` combination of the two points' eq vectors, the public part folded in | `Input_Constraint` (Gold against `In_Coef` and `Pub_Binding_Ref`) | Proved against the formula; agreement with the model by reading. |
| The only verdict is Ligero V1's, on the system the transcript built | `Zk_Verifier.Verify`: the status is Ligero's, after the reader and the core | Proved: the status is tied to its cause. Our verifier also refuses malformed input before Ligero, which only strengthens the one-way implication. |
| Ligero V1: the low-degree, linear and quadratic tests; rate 1/7, 132 openings (`Ligero.V1.scalarGap_extraction_failure`) | `Ligero_Verifier` (the three tests Gold against Sections 4.4 and 4.5) and `Ligero_Geometry` | Proved against the specification's formulas; the parameters come from the configuration. |
| The Merkle opening check (`Merkle.MH.PrefixBindingGame`) | `Merkle.Verify` (Gold) | Proved against the node model. |
| The leaf codec: nonce ‖ column, 256-bit digests | `Ligero_Proof.Read`, the leaves of `Ligero_Verifier` and `Merkle` | Proved for the layout; SHA-256 itself is tested (FIPS vectors, register row V1). |
| Fresh challenges, drawn in protocol order, never re-absorbed | `Transcript`, `Sumcheck_Transcript.Replay_Challenges` | The order is tested byte for byte against Appendix B.2 and the upstream proofs. The ideal sampler stays an assumption, here as upstream (register row S2). |
| The two-field MAC, a private MAC witness per circuit, tag = (av + share) · message; the key share `av` is the transcript oracle's answer at the two Merkle roots (the third conjunct of the event of `annotated_fs_knowledge_soundness_125`, with the premises `hrowSatH` and `hrowSatS`) | `Mdoc_Mac.Legacy_Tags` (the six tags, upstream's `push_legacy_macs` of `mac.rs` at d5e6be7), `Mdoc_Prover` and `Mdoc_Verifier`: av drawn from the transcript after both roots, each circuit with its own copy of the pads in its witness (chapter 9 Section 1.3) | Proved: the six products of the tag equation (Gold). By reading and tested: the order of the two commitments before av in both roles (ADR 0085, Silver on the phases; no contract states the absorbed transcript). Tested: the proofs made here are accepted by upstream's verifier and upstream's example proofs by this one (the cross-check, chapter 9 Section 5.1). The correspondence with the model's MAC is by reading, as the rest of this page: upstream's audit records that the older shared-blind argument fails for separate blinds (`SoundnessAudit.separate_blinds_collision`), and the model's statement is the one with separate blinds. |

## This project's own Lean proofs

Besides upstream's development, `lean/` holds a small Lean development of this project's own (chapter 10 Section 2). It proves two facts of the gadgets of the hash circuit that the SPARK solvers cannot reach, because they are facts of the product of GF(2^128): an output of the plucker whose assertion holds is a bit (G1), and the assertion `assert_eqmod` of 1 to 7 words of bits holds exactly when their sum modulo 2^32 is the asserted word (G3). The second rests on the order of x in the field, 2^128 - 1, which the development proves by computation in Lean's kernel.

**The ported files.** The order of x is proved with five declarations of upstream's `formal/lfzk-v2/LfzkV2/Current/GeneratorChecks.lean` and the helpers of `formal/circuits/ECDSA/PowMod.lean` they use, ported into `lean/Upstream/` with their statements unchanged and their provenance in each file. They are taken from upstream's commit 6ef3c750 (15 November 2026), the last to touch either file; they did not exist at 7bf8a6b, the reference of this page until 14 December 2026, and both files are unchanged at fde2947a, the reference now. `PowMod.lean` is ported whole: the lines after its header are upstream's file byte for byte, git blob `bcee3f504a12cc60bd89a77b07080f0a84b172e1`, and its header gives the command that computes the hash. `GeneratorChecks.lean` is ported in part, and its header lists what changed. Both keep upstream's characters, so the lint's rule on the em-dash does not cover `lean/Upstream/`. Since its pull request 232, upstream also proves the order of x itself, for the same field and by the same kernel computation (`LfzkV2.Current.ConcreteGF128.polynomialX_order`).

The SPARK proof cites the two facts through bridges (register rows L3 and L4). A bridge is checked by reading: its contract must state the Lean theorem. To keep that reading short, the Lean theorems are stated over a model of the field over `Nat`, in the same bit-level terms as `GF2_128`, and the step from that model to the field `AdjoinRoot P` of Mathlib is proved in Lean (`LongfellowSpark.GF128.ev`, an injective homomorphism below 2^128). The tables below give the reading, one row per definition.

**The field.**

| SPARK (`src/gf2_128.ads`, `src/gadgets*.ads`) | Lean (`lean/LongfellowSpark/GF128.lean`, `Model.lean`) | The same because |
|---|---|---|
| An `Element`: two limbs of 64 bits, bit I of the 128 the coefficient of x^I | A number below 2^128, bit I the coefficient of x^I (`toPoly`) | The same bits in the same order: limb 0 is bits 0 to 63 |
| `GF2_128.Add`: the limb-wise xor | `^^^` | xor of the same bits |
| `GF2_128.Mul`, proved equal to `Mul_Ref`: the product of the two polynomials reduced by x^128 = x^7 + x^2 + x + 1 (MSB-first Horner, each step `Xtime`) | `GF128.mul`: the carry-less product (`clmulAux`), then two folds by 0x87 | Two definitions of the product of GF(2)[x] / (x^128 + x^7 + x^2 + x + 1); the vectors of `lean/scripts/Vectors.lean` (`tests/vectors/lean_gf2_128.txt`, regenerated and compared by the step `lean`) agree with `GF2_128.Mul` in `gadgets_kat` |
| `Zero`, `One`, `Gadgets.X` | `0`, `1`, `2` | The polynomials 0, 1 and x |

**G1, `Gadgets.Bits.Lemma_Output_Is_Bit` and `LongfellowSpark.Model.output_is_bit`.**

| SPARK | Lean |
|---|---|
| `Pre => Bit_Assertion (V) = Zero`, with `Bit_Assertion (V) = Add (V, Mul (V, V))` | `h : v ^^^ mul v v = 0` |
| `V : Element` | `hv : v < 2 ^ 128` |
| `Post => Is_Bit (V)`, `V = Zero or else V = One` | `v = 0 ∨ v = 1` |

**G3, `Gadgets.Words.Lemma_Assert_Eqmod` and `LongfellowSpark.Model.assert_eqmod`.**

| SPARK | Lean |
|---|---|
| `Alpha_2 (I)`: `X` squared I times (`Mul (P, P)`) | `alpha2 i`: `2` squared i times (`mul b b`) |
| `Shift (I)`: `Mul (Alpha_2 (32), Shift (I - 1))`, `One` for 0 | `shift i`: `mul (alpha2 32) (shift (i - 1))`, `1` for 0 |
| `Factor (I, B) = Add (One, Mul (B, Add (Alpha_2 (I), One)))` | `factor i b = 1 ^^^ mul b (alpha2 i ^^^ 1)` |
| `Encode (W)`: `Encode_Upto (W, 32)`, one factor at a time from `One` | `encode bits = prodN 32 (fun i => factor i (bits i))` |
| `Product_Upto (L, K)`: the K words' elements, one at a time | `prodN k (fun j => encode (words j))` |
| `Assertion (L, K, A)`: the product over I < K of `Add (Product_Upto (L, K), Mul (Shift (I), Encode (A)))` | `assertion k words abits = prodN k (fun i => prodN k (...) ^^^ mul (shift i) (encode abits))` |
| `Value (W)`: the sum of `Pow2 (I)` over the bits I equal to `One` | `value bits = ∑ i < 32, if bits i = 1 then 2 ^ i else 0` |
| `Sum_Upto (L, K)`: the sum of the K values | `sumN k words = ∑ j < k, value (words j)` |
| `K : Term_Count`, 1 to 7 | `hk : 0 < k`, `hk7 : k ≤ 7` |
| `Pre => All_Bits (L, K) and then All_Bits (A)` | `hw : ∀ j < k, ∀ i < 32, words j i = 0 ∨ words j i = 1`, `ha : ∀ i < 32, abits i = 0 ∨ abits i = 1` |
| `Post => (Assertion (L, K, A) = Zero) = (Sum_Upto (L, K) mod 2 ** 32 = Value (A))` | `assertion k words abits = 0 ↔ sumN k words % 2 ^ 32 = value abits` |

Word J of the list `L` is `words j`, bit I of a word is `bits i`; the words past K are not read on either side.

## What this means for the trust model

The soundness and zero-knowledge theorems are not only trusted: upstream proves them in Lean, for a model of the verifier this project implements. They stay listed as trusted for this project (register row S1), because the link between that model and this code is the matrix above, and most of its rows are "by reading". The [trust model](trust-model.md) says so.

## What would close the gap

The three circuit premises `OneWire`, `Isolated` and `DeadEnd` are checked, with proved postconditions ([ADR 0064](../adr/0064-lean-circuit-premises.md)). What remains, in order of cost:

1. **Keep this matrix current.** Each change to the verifier, here or upstream, is checked against it, and each row names the definitions on both sides.
2. **A machine-checked link.** Express the ghost references of this project, the formulas its Gold contracts are proved against, as Lean definitions, and prove in Lean that they agree with upstream's model. That would discharge part of `CircuitSide` for this code, and it is research: a phase of its own.
