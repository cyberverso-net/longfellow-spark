# 0096 The Lean reference moves to upstream's fde2947a

## Status

Accepted (2026-12-14, with #215; decided by the maintainer on 14 December 2026). ADR 0079 and ADR 0089 get a line in their Status notes. Note of 2026-12-14 ([ADR 0097](0097-the-interop-pin-at-fde2947a.md)): the interoperability pin, which point 1 leaves at d5e6be7, moves to fde2947a; the code citations stay at d5e6be7.

## Date

2026-12-14

## Context

This project reads upstream's Lean proofs at a commit of their own, later than the pin of the code d5e6be7, because upstream's `formal/` develops faster than its code. [ADR 0079](0079-specification-migrated-to-draft-irtf-cfrg-longfellow-00.md) set that reference to 7bf8a6b (26 October 2026). What this project cited there, for the version 7 row of the supported profile ([ADR 0089](0089-the-supported-mdoc-profile.md)):
- **The 116-bit endpoints.** A Lean check showed on 26 November 2026 that their hypotheses cannot hold together, so they are no evidence (#209).
- **The 115-bit pair rows.** Their hypotheses were not known to hold together, and upstream built no instance of them.

Upstream then replaced these results on its main branch:
- **80ed72e3** gives a 125-bit knowledge soundness result for the pair of version 7 circuits and a zero-knowledge result for its four geometries. It also proves that no expansion of a 256-bit digest can be the ideal sampler of its model (`V7SamplerAudit125`).
- **fde2947a** (28 November 2026, upstream's pull request 232) adds toy instances that meet every hypothesis of both results.

The protocol of version 1 and its version 7 configuration are the same at d5e6be7 and at fde2947a. Pull request 232 changes how upstream's Rust runtime handles its inputs, not the protocol. Chapter 9 records those changes; they are not the subject of this record.

## Decision

1. **The reference.** The Lean reference is upstream's fde2947a. The pin of the code and the interoperability, d5e6be7, does not move, and neither does the specification.
2. **What is cited.** For the version 7 row:
   - `V7Soundness125.annotated_fs_knowledge_soundness_125`, the knowledge soundness of the pair at (N + tA) / 2^125;
   - `V7ZkProfile.v7mac_twofield_zk_deployed_padding`, zero knowledge within Q / 2^256 + 2^-360.

   The version 6 row cites nothing, as before.
3. **How it is cited.** Each result is cited with four facts stated next to it:
   - it is not vacuous: a toy instance (`V7Soundness125Instance`, `V7ZkProfileInstance`) meets every hypothesis;
   - that the deployed system meets the hypotheses is not proved;
   - the hypotheses are sorted into choices of the model (register row S2) and facts of the deployed system;
   - each fact of the deployed system is read against this code on [the correspondence page](../guide/lean-correspondence.md): by reading, by agreement with upstream's bytes, or not established here.

   Two facts are not established for this code: that each message of the proof has one valid encoding, and that the signature circuit's public input can be recovered from each prefix of its transcript. The wording "under hypotheses whose joint satisfiability is not established" goes.
4. **The earlier reference.** The facts of 7bf8a6b stay in a section of the correspondence page of their own, with the check that the 116-bit hypotheses cannot hold.
5. **The ECDSA row.** It is stated as it is at fde2947a: still vacuous on real keys.
6. **The next move.** The reference moves again only with a record, or with a Status note on this one, after a reading of upstream's `formal/` at the new commit that builds it and prints the axioms of what is cited.

## Alternatives considered

- **Keep 7bf8a6b.** It would cite results upstream has removed: the 116-bit endpoints that cannot hold, and pair rows whose hypotheses nothing is known to meet. The record of the evidence would lag upstream's own statement of it.
- **Move to 80ed72e3.** It has the 125-bit results but no instance of their hypotheses. That they are not vacuous would rest on reading, where fde2947a shows it in Lean.
- **Status notes on ADR 0079 and ADR 0089 only.** The move changes what the project cites under S1 and S2, and the reason it may be cited. An evaluator looks for that in a record.
- **Move the code pin too.** Out of scope. The protocol is unchanged. The interoperability tests run against upstream's binaries at d5e6be7, and moving them is a decision of its own.

## Consequences

- The correspondence page, the trust model, register rows S1 and S2, the primers, the glossary, chapter 9's supported profile and the README cite the two results with the facts of point 3.
- **Where the compiler's trust enters.** The 125-bit theorem and the zero-knowledge theorem use only Lean's standard axioms. The validity of the version 7 parameter rows, a hypothesis of the soundness theorem, is proved by upstream with `native_decide`, so the trust in Lean's compiler enters through those rows ([B8.6](../guide/00-primer-spark.md#b86-the-rule-on-native_decide-and-upstreams-own-evidence)).
- **Open at the close of the milestone.** The two facts not established for this code (point 3), and the ECDSA row still vacuous at fde2947a.
- **The ported files.** The two files ported into `lean/Upstream/` from upstream's 6ef3c750 are unchanged at fde2947a, so nothing ported moves.

## Verification impact

None on the SPARK proof or on this project's Lean lemmas: no file under `src/` or `lean/` changes. Upstream's `formal/` at fde2947a was built on 14 December 2026 with its own toolchain (Lean 4.31.0, Mathlib v4.31.0), and the axioms of the two theorems and of the toy instances were printed. The build is not part of this project's gate. It is reproduced by the commands on [the correspondence page](../guide/lean-correspondence.md).

## References

- longfellow-zk/longfellow-zk at fde2947a:
  - `formal/lfzk-v1/LfzkV1/V7Soundness125.lean`, `V7Soundness125Instance.lean`, `V7ZkProfile.lean`, `V7ZkProfileInstance.lean`, `V7SamplerAudit125.lean`;
  - `formal/lfzk-v1/README.md`, `formal/AUDIT.md`.
- [The Lean correspondence](../guide/lean-correspondence.md); [the trusted base](../guide/trusted-base.md), rows S1 and S2.
- [ADR 0079](0079-specification-migrated-to-draft-irtf-cfrg-longfellow-00.md), [ADR 0089](0089-the-supported-mdoc-profile.md).
