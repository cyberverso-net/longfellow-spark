# Architecture decision records

Format and lifecycle: see [0001](0001-record-architecture-decisions.md) and, for the amendment notes of a Status line, [0042](0042-status-amendments.md). Records 0002 to 0011 were written retroactively on 2026-10-09 from the package headers, the README, the git history and the project notes; their Date is the date the decision was taken (the first commit that records it), and they say where rationale was not recorded at the time.

| Number | Title | Status | Date |
|--------|-------|--------|------|
| [0001](0001-record-architecture-decisions.md) | Record architecture decisions | Accepted, amended by 0042 | 2026-10-09 |
| [0002](0002-pin-the-specification.md) | Pin the specification to draft-google-cfrg-libzk-03 | Accepted, amended by 0079 | 2026-10-06 |
| [0003](0003-proof-policy-and-trust-model.md) | Proof policy and trust model | Accepted, amended by 0020, 0061 | 2026-10-06 |
| [0004](0004-gf2-128-element-representation.md) | GF(2^128) element representation | Accepted | 2026-10-06 |
| [0005](0005-mul-ref-as-proof-target.md) | Ghost reference Mul_Ref as the proof target of Mul | Accepted | 2026-10-06 |
| [0006](0006-constant-time-discipline-and-scope.md) | Constant-time discipline and its scope | Accepted | 2026-10-06 |
| [0007](0007-square-as-wrapper-over-mul.md) | Square as a wrapper over Mul | Accepted | 2026-10-08 |
| [0008](0008-inv-fixed-chain-total-function.md) | Inv as a fixed Itoh-Tsujii chain, total on zero | Accepted | 2026-10-08 |
| [0009](0009-known-answer-vectors.md) | Known-answer vectors: notation, tiers, anchors | Accepted | 2026-10-08 |
| [0010](0010-assertion-enabled-test-project.md) | Test project compiling the library with assertions | Accepted, amended by 0044 | 2026-10-08 |
| [0011](0011-circuits-as-data.md) | Circuits are data | Accepted | 2026-10-06 |
| [0012](0012-p256-limb-representation.md) | P-256 base field: limb representation | Accepted | 2026-10-09 |
| [0013](0013-p256-reduction-strategy.md) | P-256 base field: reduction strategy | Accepted, amended by 0069 | 2026-10-09 |
| [0014](0014-p256-functional-specification-and-ghost-model.md) | P-256 base field: functional specification and ghost model | Accepted, amended by 0044 | 2026-10-09 |
| [0015](0015-p256-canonical-form-and-conditional-subtraction.md) | P-256 base field: canonical form and constant-time conditional subtraction | Accepted | 2026-10-09 |
| [0016](0016-p256-inversion.md) | P-256 base field: inversion | Accepted | 2026-10-09 |
| [0017](0017-p256-test-anchors.md) | P-256 base field: test anchors | Accepted | 2026-10-09 |
| [0018](0018-continuous-verification-gate.md) | Continuous verification gate | Accepted, amended by 0019 and 0020 | 2026-10-09 |
| [0019](0019-proof-off-the-hosted-gate.md) | Proof off the hosted gate | Accepted, amended by 0021, 0033 and 0041 | 2026-10-11 |
| [0020](0020-prover-configuration-step-budget.md) | Prover configuration by step budget | Accepted | 2026-10-11 |
| [0021](0021-proof-on-pull-requests.md) | Proof on pull requests to main | Accepted, amended by 0033, 0034, 0041 and 0054 | 2026-10-11 |
| [0022](0022-stage-3-scope-and-challenges-as-input.md) | Stage 3 scope: sumcheck algebra and symbolic verifier core, challenges as input | Accepted | 2026-10-12 |
| [0023](0023-gold-perimeter-for-protocol-code.md) | Gold perimeter for protocol code | Accepted | 2026-10-12 |
| [0024](0024-field-genericity-by-formal-package.md) | Field genericity by formal package | Accepted | 2026-10-12 |
| [0025](0025-polynomials-and-lagrange-constants.md) | Polynomials and Lagrange constants | Accepted | 2026-10-12 |
| [0026](0026-sparse-expression.md) | Sparse Expression | Accepted | 2026-10-12 |
| [0027](0027-sumcheck-vectors-and-upstream-instrumentation.md) | Sumcheck vectors and upstream instrumentation | Accepted | 2026-10-12 |
| [0028](0028-stage-4-scope-and-challenge-replay.md) | Stage 4 scope: Fiat-Shamir transcript and challenge replay | Accepted | 2026-10-13 |
| [0029](0029-sha256-and-aes256-in-spark.md) | SHA-256 and AES-256 in SPARK: Silver with NIST vectors, constant-time exemption | Accepted | 2026-10-13 |
| [0030](0030-literal-rejection-sampling.md) | Literal rejection sampling and declared non-termination | Accepted | 2026-10-13 |
| [0031](0031-transcript-gold-perimeter.md) | Transcript Gold perimeter | Accepted | 2026-10-13 |
| [0032](0032-transcript-vectors.md) | Transcript vectors: Appendix B.2, Appendix B.3 end to end, NIST | Accepted | 2026-10-13 |
| [0033](0033-parallel-proof-partitions.md) | Parallel proof partitions on the hosted runner | Accepted, amended by 0034 | 2026-10-15 |
| [0034](0034-proof-as-information-harnesses-in-parallel.md) | Proof on pull requests as information; harnesses in parallel | Accepted, amended by 0041 and 0045 | 2026-10-15 |
| [0035](0035-stage-5-scope-ligero-and-the-complete-verifier.md) | Stage 5 scope: Ligero and the complete verifier | Accepted | 2026-10-15 |
| [0036](0036-lagrange-interpolation-instead-of-additive-fft.md) | Reed-Solomon by Lagrange interpolation, not the additive FFT | Accepted | 2026-10-15 |
| [0037](0037-checked-inv-and-public-data-scope.md) | Checked_Inv, and the public-data scope of the Ligero units | Accepted | 2026-10-15 |
| [0038](0038-gold-perimeter-for-merkle-and-ligero.md) | Gold perimeter for Merkle and Ligero | Accepted | 2026-10-15 |
| [0039](0039-sizes-allocation-and-status.md) | Sizes, allocation and the status enumeration | Accepted, amended by 0043 | 2026-10-15 |
| [0040](0040-ligero-vectors-and-upstream-instrumentation.md) | Ligero vectors and upstream instrumentation | Accepted | 2026-10-15 |
| [0041](0041-verification-cadence.md) | Verification cadence: the proof by hand, the slow harness cases weekly | Accepted, amended by 0044, 0045, 0060, 0062 | 2026-10-16 |
| [0042](0042-status-amendments.md) | Status amendments | Accepted | 2026-10-16 |
| [0043](0043-exhausted-status-and-streaming-slice.md) | Exhausted status and streaming slice | Accepted | 2026-10-16 |
| [0044](0044-field-contracts-at-proof-only-level.md) | Field contracts at proof-only level | Accepted | 2026-10-16 |
| [0045](0045-proof-gate-restored-through-partitions.md) | Proof gate restored through partitions | Accepted, amended by 0054 | 2026-10-16 |
| [0046](0046-phase-b-scope-lfc2-loader-and-interop.md) | Phase B scope: the LFC2 circuit loader and the interop exit criterion | Accepted, amended by 0074 | 2026-10-16 |
| [0047](0047-heap-allocation-by-ownership.md) | Heap allocation by ownership for the circuit and the working set | Accepted | 2026-10-16 |
| [0048](0048-circuit-vectors-and-interop-proofs.md) | Circuit vectors and the upstream interop proofs | Accepted | 2026-10-16 |
| [0049](0049-phase-c-scope-the-prover.md) | Phase C scope: the prover and its exit criterion | Accepted | 2026-10-17 |
| [0050](0050-randomness-as-a-byte-stream.md) | Randomness as a byte stream, and its sources | Accepted | 2026-10-17 |
| [0051](0051-constant-time-in-the-prover.md) | Constant time in the prover, unit by unit | Accepted, amended by 0083 | 2026-10-17 |
| [0052](0052-gold-perimeter-for-the-prover.md) | Gold perimeter for the prover | Accepted, amended by 0083 | 2026-10-17 |
| [0053](0053-prover-vectors-and-cross-verification.md) | Prover vectors and cross-verification | Accepted | 2026-10-17 |
| [0054](0054-prove-job-limit-sixty-minutes.md) | Prove job limit raised to sixty minutes and the prover partition split | Accepted, amended by 0060 | 2026-10-19 |
| [0055](0055-phase-d-scope-mdoc-scale.md) | Phase D scope: the mDoc scale and the proof of age | Accepted, amended by 0067 and 0082, M2 closed by 0078, closed by 0090 | 2026-10-19 |
| [0056](0056-linear-input-constraint.md) | The input constraint in linear time | Accepted | 2026-10-19 |
| [0057](0057-additive-fft.md) | The additive FFT for the Reed-Solomon code | Accepted | 2026-10-19 |
| [0058](0058-mdoc-layer.md) | The mDoc layer: MACs, public inputs, transcript, proof format and witness | Accepted for block 5, amended by 0098 | 2026-10-19 |
| [0059](0059-mdoc-vectors-and-measurement.md) | mDoc vectors, witness inputs and measurement | Accepted | 2026-10-19 |
| [0060](0060-proving-machine-on-google-cloud.md) | A proving machine on Google Cloud: prove as one job, make check remote | Accepted, amended by 0062, 0101 | 2026-10-19 |
| [0061](0061-readme-as-front-page.md) | The README as a front page, the trust model in the guide | Accepted | 2026-10-19 |
| [0062](0062-proof-on-demand.md) | The proof on demand, posted as a commit status | Accepted, amended by 0088, 0101 | 2026-10-19 |
| [0063](0063-milestone-m1-algorithmic-parity.md) | Milestone M1: algorithmic parity with the production verifier and prover | Accepted, amended by 0066, M1 closed | 2026-10-21 |
| [0064](0064-lean-circuit-premises.md) | The circuit premises of upstream's Lean proofs, checked and proved | Accepted, amended by 0079 | 2026-10-21 |
| [0065](0065-carry-less-multiplication-in-gf2-128.md) | The carry-less multiplication of upstream in GF(2^128), proved Gold | Accepted | 2026-10-21 |
| [0066](0066-lagrange-tables-by-prefix-and-suffix.md) | The verifier's Lagrange tables by prefix and suffix products, proved | Accepted, amended by 0070 | 2026-10-22 |
| [0067](0067-performance-milestones-by-trust.md) | Performance milestones by trust: the Gold limit, then a tested variant | Accepted, M2 closed by 0078 | 2026-10-22 |
| [0068](0068-release-build-without-run-time-checks.md) | The release build without run-time checks in the proved units | Accepted, amended by 0072 | 2026-10-22 |
| [0069](0069-p256-montgomery-multiplication.md) | P-256 in Montgomery form, with the multiplication of upstream | Accepted, amended by 0070, 0077 | 2026-10-22 |
| [0070](0070-sumcheck-and-ligero-kernels-as-upstream.md) | The sumcheck and Ligero kernels in upstream's form | Accepted, amended by 0075 | 2026-10-23 |
| [0071](0071-prover-reuses-the-bound-quad.md) | The prover reuses the bound quad of its own sumcheck, proved | Accepted | 2026-10-24 |
| [0072](0072-predicate-checks-in-the-prover-instances.md) | The prover instances of the command line do not check the circuit predicate again | Accepted, amended 2026-10-28 | 2026-10-26 |
| [0073](0073-verifier-binds-the-quad-as-upstream.md) | The verifier binds the quad of each layer as upstream does | Accepted | 2026-10-26 |
| [0074](0074-circuit-identifier-checked-once.md) | The command line checks the identifier of a known circuit once, not on every load | Accepted | 2026-10-27 |
| [0075](0075-round-evaluations-from-the-claim.md) | The prover's round evaluations take p (1) from the claim of the round, as upstream | Accepted | 2026-10-27 |
| [0076](0076-field-operations-without-call-and-finalisation-overhead.md) | The field operations without call and finalisation overhead | Accepted | 2026-10-27 |
| [0077](0077-p256-montgomery-round-as-cios.md) | The Montgomery round of P-256 as upstream's CIOS step | Accepted | 2026-10-28 |
| [0078](0078-milestone-m2-closed.md) | Milestone M2 closed: the Gold limit at 8.13 seconds | Accepted | 2026-10-29 |
| [0079](0079-specification-migrated-to-draft-irtf-cfrg-longfellow-00.md) | The specification migrated to draft-irtf-cfrg-longfellow-00, and upstream's new home | Accepted | 2026-10-29 |
| [0080](0080-milestone-memory.md) | A memory milestone, before the certification block and M3 | Accepted, amended by 0082, closed by 0084 | 2026-10-29 |
| [0081](0081-audience-certification-evaluators.md) | The audience: evaluators in a certification laboratory | Accepted | 2026-10-30 |
| [0082](0082-order-after-the-memory-milestone.md) | The order after the memory milestone | Accepted, amended by 0091 | 2026-10-30 |
| [0083](0083-claims-corrected-at-the-milestone-review.md) | Claims corrected at the milestone review of the memory milestone | Accepted | 2026-11-06 |
| [0084](0084-memory-milestone-closed.md) | The memory milestone closed: the peak heap at 1.17 and 1.30 times upstream's | Accepted | 2026-11-07 |
| [0085](0085-prover-and-verifier-in-two-phases.md) | The prover and the verifier in two phases: commit, then prove, on a transcript the caller opens | Accepted | 2026-11-07 |
| [0086](0086-mdoc-witness-bounds-and-constant-time.md) | The witness from the mDoc: the bounds, the constant-time perimeter and the inversion of secrets | Accepted | 2026-11-08 |
| [0087](0087-cross-check-with-upstream-at-every-gate.md) | The cross-check of the mDoc proofs with upstream's verifier at every gate | Accepted, amended by 0088 and 0097 | 2026-11-09 |
| [0089](0089-the-supported-mdoc-profile.md) | The supported mDoc profile: its invariants, its two rows, the claim of each row and one entry point per role | Accepted | 2026-11-10 |
| [0090](0090-mdoc-milestone-closed-phase-d-complete.md) | The mDoc milestone closed: Phase D complete | Accepted | 2026-11-11 |
| [0088](0088-proof-inputs-and-the-reuse-of-a-proof.md) | The proof inputs and the reuse of a proof: the gate proves again only what changed the proof's inputs | Accepted | 2026-11-09 |
| [0091](0091-certified-circuits-milestone.md) | Certified circuits: a proved checker for the registered circuits, with two proof backends | Accepted, piece 3 superseded by 0095 | 2026-11-12 |
| [0092](0092-guide-milestone-closed.md) | The guide for the evaluator closed | Accepted | 2026-11-19 |
| [0093](0093-the-checker-model.md) | The circuit checker's model: meanings over declared variables, facts computed from the circuit, the certificate as a hint | Accepted, amended by 0094 | 2026-11-26 |
| [0094](0094-the-certificate-without-hints.md) | The certificate without hints: the walk finds each pair's slot | Accepted, amended by 0099 | 2026-11-28 |
| [0095](0095-the-catalogue.md) | The catalogue: upstream's gadgets as templates, matched by bounded unfolding | Accepted, amended by 0099 | 2026-11-29 |
| [0096](0096-the-lean-reference-at-fde2947a.md) | The Lean reference moves to upstream's fde2947a | Accepted | 2026-12-14 |
| [0097](0097-the-interop-pin-at-fde2947a.md) | The interoperability pin moves to upstream's fde2947a; the code citations stay at d5e6be7 | Accepted | 2026-12-14 |
| [0098](0098-e2-taken-modulo-p.md) | The device authentication digest is taken modulo p | Accepted | 2026-12-15 |
| [0099](0099-the-rest-of-the-hash-circuit.md) | The rest of the hash circuit: the item's blocks in `Catalogue_Hash`, a second unit, and the amendments to the catalogue | Proposed | (on acceptance) |
| [0100](0100-the-signature-circuit.md) | The signature circuit: the P-256 catalogue, G9 to G12, and the bridge to upstream's ECDSA model | Proposed | (on acceptance) |
| [0101](0101-the-dedicated-server-as-a-second-proving-machine.md) | The dedicated server as a second proving machine | Accepted | 2026-12-26 |
