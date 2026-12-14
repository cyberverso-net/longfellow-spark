# 0097 The interoperability pin moves to upstream's fde2947a

## Status

Accepted (2026-12-14, with #235; decided by the maintainer on 14 December 2026). ADR 0087 and ADR 0096 get a line in their Status notes.

## Date

2026-12-14

## Context

This project compares itself with upstream, longfellow-zk/longfellow-zk, at more than one commit, each for its own purpose. Until this record, the code of upstream was cited and run at one commit, d5e6be7 (30 September 2026):
- the citations of upstream's code, in the package headers, the guide and the records;
- the interoperability tests: the cross-check of this project's mDoc proofs with upstream's Rust verifier at every gate ([ADR 0087](0087-cross-check-with-upstream-at-every-gate.md)).

Since then, [ADR 0096](0096-the-lean-reference-at-fde2947a.md) has moved the Lean reference to fde2947a (28 November 2026), and has left the interoperability pin for a decision of its own.

Two facts make that decision due:
- **Upstream's Rust is now one crate.** The workspace of d5e6be7 became one crate, `longfellow-zk`, with the version 1 runtime at `rust/src/mdoc/runtime/v1`. The crate the cross-check builds no longer exists on upstream's main branch.
- **One behaviour changed: e2 is reduced.** Upstream's pull request 232 (fc7354c8, in fde2947a) makes the Rust version 1 prover and verifier reduce the device authentication digest e2 modulo p, as upstream's C++ does. At d5e6be7 the Rust code panics on a digest of p or above (chapter 9 Section 6, the row "e2 below p"). #231 makes this project reduce it too. Its test of acceptance needs upstream's verifier to accept such a session. At d5e6be7 only the C++ code can, and it is not built on the proving machine.

**What was compared between d5e6be7 and fde2947a** (14 December 2026):

| What | Result |
|---|---|
| `lib/`, the C++ code | 8 files: `mdoc_decompress.cc`, `mdoc_circuit_id.cc` and `mdoc_zk.cc` size the decompressed circuit's buffer from the zstd frame header and free it early in the verifier (memory only); `zk_spec_test.cc` and `CMakeLists.txt` run the test of the specification table again; three READMEs. `zk_spec.cc` and the generator's sources are unchanged. |
| The registered circuits and upstream's example proofs (`artifacts/circuits`, `artifacts/proofs`) | The 72 files are the same git objects at both commits. |
| Upstream's test documents (`vectors.rs`) | The same git object. |
| The specification's Rust reference, `docs/specs/rust`, from which the recordings of `tests/vectors/upstream/` were made | Unchanged, but its README. |
| The version 1 runtime | 18 commits. Moves and visibility, internal signatures, and two changes of behaviour, both in fc7354c8: e2 reduced modulo p, and oversized attribute identifiers, values and timestamps refused with an error in place of a panic. |
| This project's proofs under upstream's verifier at fde2947a | `verify_mdoc.rs`, ported to the one crate, accepts the version 6 proof and refuses the altered and the truncated copies (a laptop run). On the proving machine, a run of the `cli` step with the ported cross-check accepts the five proofs, at both versions, and refuses the altered copy, before this record's gate. |

## Decision

1. **The interoperability pin is fde2947a.** The cross-check and the interoperability harness build upstream's crate `longfellow-zk` at fde2947a, with its feature `testonly`, on a working copy of their own made for that pin.
2. **The code citations stay at d5e6be7, as a choice.** What they cite is the same at fde2947a, or differs only in memory handling. Moving them would change the headers of 38 files under `src/`, so the proof inputs, and would take a proof from scratch to say nothing new. A citation moves to a later commit:
   - when the code it cites changes upstream;
   - or at the next change that takes a proof from scratch for another reason.
3. **Every reference to upstream, in one table.** This table is carried by the trust model, "What is trusted", "Upstream's commits".

| Reference | Commit | What it is used for | Why at that commit |
|---|---|---|---|
| Code citations | d5e6be7 (30 September 2026) | The lines of upstream's code that a header, a chapter or a record names: the LFC2 reader (R4), the mDoc layer's construction (R8, R9, R11, R12, R14), the files copied under `tests/vectors/upstream/` and the recordings made from `docs/specs/rust` (R5) | The commit the code was written against. Its cited code is unchanged at fde2947a but in memory handling (point 2). |
| Interoperability pin | fde2947a (28 November 2026) | The cross-check of this project's proofs with upstream's Rust verifier at every gate (ADR 0087), and the acceptance tests of #231 both ways | Upstream's main branch when moved. It reduces e2 as this project will. Its data are the same objects as at d5e6be7. |
| Lean reference | fde2947a (28 November 2026) | The theorems of upstream's `formal/` cited for the version 7 row (S1, S2) | ADR 0096: the 125-bit results and their instances |
| Generator | 0d92f80c (12 January 2026) | The reading of upstream's `circuit_maker` (`lib/circuits/mdoc/`), from which the relation of the hash circuit and the catalogue's required set are written (ADR 0091, ADR 0095) | The commit that produced the registered version 7 circuits. They regenerate byte for byte there and at d5e6be7. |

4. **The performance page** compares with upstream at d5e6be7, and says so, until a series against fde2947a is run in one session of the proving machine. That series is its own task.
5. **The next move.** The interoperability pin moves again only with a record, or a Status note on this one, after the same comparison: the C++ library, the artifacts, the test documents, the specification's reference, the version 1 runtime, and this project's proofs under upstream's verifier at the new commit.

## Alternatives considered

- **Keep d5e6be7.** #231's test would need upstream's C++ built on the proving machine (cmake, zstd, a C++ toolchain): a new dependency and a change of the machine, for a commit upstream has moved past. Or the test would be weaker: upstream's Rust only one way.
- **Both pins in the cross-check.** Two builds of upstream at every gate, two drivers kept, more minutes per gate, for data that are the same objects at both commits.
- **Move the code citations too.** A proof from scratch, and 270 lines in 59 records, 12 chapters and 38 files under `src/`, to cite code that is unchanged. Point 2 moves them when there is a reason.

## Consequences

- `scripts/cross-check-upstream.sh` builds at fde2947a. Its working copy is `upstream-<first 12 characters of the pin>` under the cache directory, so the build for a new pin starts afresh.
- `tests/vectors/upstream/verify_mdoc.rs` calls `longfellow_zk::mdoc::v1::run_mdoc_verifier`. At d5e6be7 it called `run_mdoc_verifier_inner` of the runtime crate. The program is otherwise the same.
- The proving machine's clone of upstream holds fde2947a, through one `git fetch`. Nothing else on the machine changes.
- The trust model's "Upstream's commits" carries the table of point 3. Chapter 9 Section 5.1 and `tests/vectors/upstream/README.md` name fde2947a for the cross-check.
- Chapter 9's row "e2 below p" already states both commits. It changes with #231, not here.
- The measurement scripts keep d5e6be7 as their default, so the performance page's figures stay comparable with one another (point 4).

## Verification impact

None on the SPARK proof or on this project's Lean lemmas: no file under `src/` or `lean/` changes, and the proof inputs are those of the parent commit, so the gate reuses its proof (ADR 0088). The cross-check is part of every gate. It now runs against fde2947a.

## References

- longfellow-zk/longfellow-zk at d5e6be7 and at fde2947a:
  - `lib/circuits/mdoc/`;
  - `rust/applications/mdoc_zk/` (d5e6be7);
  - `rust/src/mdoc/` (fde2947a);
  - `docs/specs/rust/`;
  - upstream's pull request 232 (fc7354c8).
- [ADR 0087](0087-cross-check-with-upstream-at-every-gate.md), [ADR 0096](0096-the-lean-reference-at-fde2947a.md), [ADR 0091](0091-certified-circuits-milestone.md), [ADR 0088](0088-proof-inputs-and-the-reuse-of-a-proof.md).
- [The trust model](../guide/trust-model.md), "Upstream's commits"; [chapter 9](../guide/09-mdoc.md), Section 5.1.
