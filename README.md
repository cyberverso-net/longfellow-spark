# longfellow-spark

A formally verified reimplementation, in Ada/SPARK, of [Longfellow ZK](https://github.com/longfellow-zk/longfellow-zk), a zero-knowledge proof system for identity credentials. Longfellow ZK was created at Google, which donated it in September 2026 to the [Post-Quantum Cryptography Alliance](https://pqca.org/), a foundation under Linux Foundation Europe.

It follows **IETF draft-irtf-cfrg-longfellow-00 (22 October 2026)**, the CFRG version of draft-google-cfrg-libzk-03, with the same technical text (ADR 0079). Changes in later drafts are handled as explicit migrations (ADR 0002).

What the system does, and why its proofs matter:

- A holder proves one fact about a signed credential, for example that they are over 18.
- The relying party learns that fact. By upstream's zero-knowledge theorem (whose hypotheses a toy instance shows can hold together, not shown for the deployed system, [the correspondence page](docs/guide/lean-correspondence.md)) it learns nothing else of the credential but [which of six hidden values are zero](docs/guide/00-primer-cryptography.md#a114-how-strong-is-the-guarantee): the halves of the three secret values the two circuits share, and for a real credential none is zero in practice.
- The code runs on inputs an adversary chooses: the proofs, the circuits and the credential. A crash, a read out of bounds or a wrong field operation would be a flaw, whatever the cryptography guarantees.
- This project proves that its SPARK code has no run-time error, for any input that meets the preconditions of its units.
- It proves that its fields and the formulas of its building blocks are those of their references.
- It lists what is only tested, SHA-256 and AES-256 among them, and what is trusted: the command-line programs outside SPARK, a failed allocation, the compiler and the provers.
- So an evaluator can follow the evidence from the specification and upstream's proofs down to the code.

The project is built in phases, each released when complete:

| Phase | What it adds | Release | Checks proved |
|-------|--------------|---------|---------------|
| A | A complete verifier, from the proof string to a verdict, in five stages: GF(2^128), the P-256 base field, the sumcheck algebra, the Fiat-Shamir transcript, Ligero | 0.1.0 | 10738 |
| B | A loader for the circuits the upstream compiler produces, and the upstream proofs accepted from their files | 0.2.0 | 11967 |
| C | The prover, which reproduces the two upstream example proofs byte for byte | 0.3.0 | 16671 |
| D | The production mDoc circuits at full scale: performance and memory (0.4.0), then the mDoc layer and the proof of age (0.5.0) | 0.4.0, then 0.5.0 | 33276 at 0.4.0, 39177 at 0.5.0 |
| The guide for the evaluator, a milestone | A primer on the cryptography and on SPARK, a glossary, the reading paths, every chapter revised against the code, and a review of the whole repository (ADR 0081, ADR 0092) | 0.6.0 | 39245 |
| Certified circuits, a milestone after the guide for the evaluator | A proved checker that takes the registered circuit files as they are, with an untrusted certificate, and establishes what each circuit accepts. Criterion: both circuits of the version 7 one-attribute pair accepted by the checker, the theorems Gold (ADR 0091) | to come | |

In Phase D, milestone M2 closed at a round trip of 8.13 s for the two mDoc proofs and their verifications, and the memory milestone at a peak heap of 1.17 times upstream's for the prover and 1.30 times for the verifier on the hash circuit, with every contract proved; [the performance page](docs/guide/performance.md) gives the steps and the comparison with upstream. Release 0.4.0 closes the memory milestone. Release 0.5.0 closes Phase D: the proof of age made from the credential itself, in upstream's format and accepted by upstream's verifier, at 1.10 times upstream's time to prove and 1.58 times to verify, with every contract proved. Release 0.6.0 closes the guide for the evaluator, which changed no contract, and carries three new refusals of the witness builder (#165).

[CHANGELOG.md](CHANGELOG.md) describes each release.

## What you can rely on

Every claim is either proved, tested or trusted. The full list is in [the trust model](docs/guide/trust-model.md), and every trusted item has a row in [the trusted base register](docs/guide/trusted-base.md). In short:

- **No run-time errors.** GNATprove shows that no SPARK code can overflow, index out of range or read uninitialised data, for any input that meets the preconditions of the units. Proofs and circuits come from untrusted parties, so this matters on its own. A failed allocation, code outside SPARK and the probabilistic termination of the samplers stay outside, as the trust model lists.
- **Correct arithmetic.** Both fields are proved equal to simple reference implementations. Test vectors, whose expected answers do not come from the code under test, confirm that the references follow the specification.
- **Faithful building blocks.** The sumcheck, Merkle and Ligero pieces and the proof reader and writers are proved against transcriptions of the specification's formulas. The circuit loader is proved to return only well-formed circuits; that it decodes the terms the file encodes is tested against upstream.
- **Interoperability.** The verifier accepts the proofs the upstream prover makes. The prover reproduces upstream's proofs byte for byte. Both are tested.
- **Not proved.** Soundness and zero knowledge are properties of the protocol, not of the code. The implementation follows the specification step by step instead. Constant time is a coding discipline, valid only in builds without assertions.
- **Trusted.** The compiler, GNATprove and its solvers, the specification itself, the operating system's random generator, and the upstream circuit files as to what they compute.

No check is justified away and no `pragma Assume` is used.

## Documentation

The repository is meant to be read. [docs/guide/](docs/guide/README.md) has one chapter per stage. Each chapter covers the mathematics, the algorithm and the SPARK code, explained for a reader new to SPARK, then says what is proved, tested and trusted. Start with the guide's [short reading path](docs/guide/README.md#the-short-path-for-a-first-assessment), written for an evaluator.

Every non-trivial decision has a record in [docs/adr/](docs/adr/README.md).

How work is planned, proved and accepted is in [the development process](docs/process.md); how to contribute is in [CONTRIBUTING.md](CONTRIBUTING.md).

## Building and proving

You need [Alire](https://alire.ada.dev). The compiler, the builder and the prover are dependencies of the crate, at the versions pinned in `alire.toml`, so the first `alr build` fetches them. Python 3 is needed only to regenerate the test vectors. The Lean proofs of `lean/` need [elan](https://github.com/leanprover/elan), which installs the Lean version of `lean/lean-toolchain`; Mathlib comes from its cache (`make lean`).

```bash
alr build                                    # the library
make prove                                   # the whole proof, on every core
make check                                   # everything, in order
```

The repository is `longfellow-spark`. The Alire crate and the project file are `longfellow_spark`, because those names cannot contain hyphens.

The prover settings are in `longfellow_spark.gpr` (ADR 0020): CVC5, Z3 and Alt-Ergo with a budget of 600000 steps per check. The budget makes a proof reproducible across machines. A timeout of 120 seconds guards against runs that never end.

`make check` runs every check of the project, in order:

1. the build and the check that the proof partitions cover the project;
2. the full proof, with any unproved check treated as an error, then the Lean proofs of `lean/` that the SPARK proof cites, with their axioms checked (on the proving machine);
3. the fifteen test harnesses;
4. the release build: the interop harness, the command-line verifier on the upstream proofs, the command-line prover reproducing them, the mDoc round trips and the proof of age from every one of upstream's 38 test documents;
5. the vector generators, compared with the committed files;
6. a lint of the tracked files, of the relative links of the documentation, of the guide's code maps and of the code outside SPARK, each with its row in the register of the trusted base.

`scripts/check.sh` defines these steps. `make build`, `make prove`, `make lean`, `make test`, `make cli`, `make vectors` and `make lint` run them one at a time. `make prove` gives GNATprove `-j0`, every core; without it the proof runs on one core and did not end within three hours on the proving machine. On the proving machine, 12 cores, `make check` took 183 minutes on 18 November 2026.

The project's proving machines, a virtual machine on Google Cloud and a dedicated server, run the same check on demand and post the status `prove` ([ADR 0060](docs/adr/0060-proving-machine-on-google-cloud.md), ADR 0062, ADR 0101); [the development process](docs/process.md), "The proving machines", describes `scripts/remote-check.sh` and its modes.

## Testing

The harnesses in `tests/` compile the library with assertions on, so every executable contract and invariant runs. A contract violation is a test failure. The field contracts are the exception: they are proved but never compiled, so the fields are tested through their vectors (ADR 0044).

This is not the constant-time build. Never measure or ship binaries built from `tests/`.

```bash
alr exec -- gprbuild -P tests/longfellow_spark_tests.gpr -p
make test        # the fifteen harnesses, concurrently, in about a minute
```

Each harness reads its vector files from `tests/vectors/` by default, prints pass and fail counts, and fails if any case fails or none ran. The [trust model](docs/guide/trust-model.md) maps each file to its generator and harness.

The release project in `cli/` builds the library as it is meant to run: no assertions, optimised. It holds the command-line verifier and prover, the interop harness, and `first_step_bench`, which measures the first step of a layer from the packed circuit and checks it against the exact bound quad on the expanded layer (chapter 3, Section 3.5):

```bash
alr exec -- gprbuild -P cli/longfellow_verify.gpr -p -s
cli/bin/interop_kat
cli/bin/first_step_bench --field gf2_128 --circuit tests/vectors/upstream/circuits/sha256_circuit.lfc2
```

## Verifying a proof

`cli/bin/longfellow_verify` checks a proof file against an LFC2 circuit file (chapter 6). It needs the transcript label and the Ligero configuration the proof was made with. Public inputs are given as big-endian hex: 32 digits on GF(2^128), 64 on P-256.

It prints a status and exits with 0 when the proof is accepted, 1 when it is refused or the circuit is rejected, and 2 on a usage or file error. The two upstream examples:

```bash
alr exec -- gprbuild -P cli/longfellow_verify.gpr -p -s
cli/bin/longfellow_verify --field gf2_128 \
   --circuit tests/vectors/upstream/circuits/sha256_circuit.lfc2 \
   --proof tests/vectors/upstream/circuits/sha256_proof.bin \
   --label sha256_spec_test --rate-inv 3 --nreq 16 --ncol 256
cli/bin/longfellow_verify --field p256 \
   --circuit tests/vectors/upstream/circuits/ecdsa2_circuit.lfc2 \
   --proof tests/vectors/upstream/circuits/ecdsa2_proof.bin \
   --label ecdsa2_spec_test --rate-inv 4 --nreq 16 --ncol 256
```

Both print `ok` in about a second. The verifier proves the shape of a circuit file when it loads it and checks its identifier. It still trusts the file as to what the circuit computes (ADR 0011).

The mDoc circuits under `tests/vectors/upstream/mdoc/` are in a fixed list, `cli/src/pinned_circuits.adb`, with the digest of each file and its identifier, checked once. The verifier and the prover load a listed file without recomputing the identifier, which takes seconds on these circuits. `--check-circuit-id` recomputes it all the same (ADR 0074). Circuits that are malformed, or larger than this project's bounds, are refused with `not_well_formed` or `bound_exceeded`.

## Proving

`cli/bin/longfellow_prove` makes a proof from an LFC2 circuit file and an inputs file (chapter 7). The inputs file uses the format of the upstream test data: a JSON array of decimal strings, with the public inputs first.

It exits with 0 when the proof is written, 1 on a prover or circuit status, and 2 on a usage or file error. The prover statuses are `input_length`, `input_not_one`, `not_satisfied`, `not_in_subfield`, `config_invalid` and `exhausted`.

By default the randomness comes from the operating system. `--seed N` switches to the generator of the upstream test instead. That makes the proof reproducible, and also predictable, so it is for testing only. With the upstream seeds, the two upstream proofs come out byte for byte:

```bash
cli/bin/longfellow_prove --field gf2_128 \
   --circuit tests/vectors/upstream/circuits/sha256_circuit.lfc2 \
   --inputs tests/vectors/upstream/circuits/sha256_inputs.json \
   --label sha256_spec_test --rate-inv 3 --nreq 16 --ncol 256 \
   --seed 12345 --out /tmp/sha256_proof.bin
cmp /tmp/sha256_proof.bin tests/vectors/upstream/circuits/sha256_proof.bin
cli/bin/longfellow_prove --field p256 \
   --circuit tests/vectors/upstream/circuits/ecdsa2_circuit.lfc2 \
   --inputs tests/vectors/upstream/circuits/ecdsa2_inputs.json \
   --label ecdsa2_spec_test --rate-inv 4 --nreq 16 --ncol 256 \
   --seed 123456789 --out /tmp/ecdsa2_proof.bin
cmp /tmp/ecdsa2_proof.bin tests/vectors/upstream/circuits/ecdsa2_proof.bin
```

The times are on [the performance page](docs/guide/performance.md). Without `--seed` the proof changes at every run, and `longfellow_verify` accepts it. To check a proof with the upstream verifier, see `tests/vectors/upstream/verify_proof_file.rs`.

## The mDoc proof of age

`cli/bin/longfellow_prove_mdoc` and `cli/bin/longfellow_verify_mdoc` make and check an mDoc proof of age in the format of upstream's `applications/mdoc_zk` (chapter 9, ADR 0058): two proofs, over the hash circuit and the signature circuit of one of the archives this project holds, bound by six tags on one transcript. The prover takes the archive by its combined identifier (`--spec`), the credential as the holder presents it (`--mdoc FILE`: the library parses it and builds both witnesses, chapter 9 Section 3.7) or upstream's two witness files, in which it places fresh one-time pads, and the relying party's request: the issuer's key, the session transcript, the date, the document type and the attribute with the value asked for. The verifier takes the same request and the proof. The witness files under `tests/vectors/upstream/mdoc/` were made by upstream on its test case `FAMILYNAME_MUSTERMANN_MDOC_3` (the attribute `family_name` with the text value `Mustermann`), whose parameters `scripts/measure-mdoc.sh` holds; the round trip on both archives, with the upstream example proofs and the refusals:

```bash
scripts/measure-mdoc.sh mdoc
```

On the proving machine, at release 0.5.0, the proof of age from the credential takes 4.55 s and a peak heap of 132 MB, its verification 2.60 s and 64 MB, against 4.12 s and 107 MB, 1.65 s and 48 MB for upstream's generic code on the same document in the same session (1.10 and 1.23 times for the proof, 1.58 and 1.33 for the verification; [the performance page](docs/guide/performance.md)); the parse and the witnesses cost nothing measurable beside the proof from the witness files. The verifier accepts upstream's own example proofs too. To check a proof with upstream's mDoc verifier, see `tests/vectors/upstream/verify_mdoc.rs`. `make mdoc-cases` proves and verifies every one of upstream's 38 test documents (`tests/vectors/upstream/mdoc/testcases/`) with upstream's own requests, as the `cli` step of `make check` does on the proving machine at every gate; at version 6 an item must hold `elementValue` right after `elementIdentifier` (chapter 9 Section 3.7).

## Continuous integration

[![verify](https://github.com/cyberverso-net/longfellow-spark/actions/workflows/verify.yml/badge.svg)](https://github.com/cyberverso-net/longfellow-spark/actions/workflows/verify.yml)

Two checks guard `main`, both with the toolchain pinned in `alire.toml`: `gnat_native 16.1.0`, `gprbuild 26.0.1` and `gnatprove 16.1.0`. The workflow reads the versions from that file, and its actions are pinned by commit hash (Dependabot proposes the updates).

To reproduce the environment on another machine:

1. Install Alire.
2. Clone the repository and run `alr build`: Alire fetches the pinned compiler, builder and prover.
3. Check the versions with `alr exec -- gnat --version` and `alr exec -- gnatprove --version`.

- **`verify`** is a job of the workflow. It runs on every push and pull request, on a hosted Ubuntu runner, and covers everything in `make check` except the SPARK and Lean proofs.
- **`lean`** is the other job of the workflow: the step `lean` of `make check`, the Lean proofs of `lean/` built from Mathlib's cache, their axioms checked and their declarations replayed by `leanchecker`.
- **`prove`** is a commit status. `scripts/remote-check.sh` posts it after running `make check` on the proving machine for that exact commit. The SPARK proof and the Lean proofs each have their own proof inputs (for the SPARK proof the sources, the project file, the toolchain pins and the prover's switches; for the Lean proofs the tree of `lean/`, its vectors and its step). When those of one prover equal those of a proved ancestor, that proof is not run again: the machine runs every other check and the status names the proved commit of each proof reused (ADR 0088); the proof from scratch returns at every release, milestone close and once a week on `main`. [The development process](docs/process.md) has the rule.

Work happens on a branch per stage or block, and reaches `main` through a pull request once the three checks are green (ADR 0062). A red check is fixed with a new commit on the branch. Before a release, or after a toolchain change, the check is run on `main` as well.

Together the three checks certify what `make check` certifies. None says anything about constant time, or about fidelity to the specification beyond the vectors.

## About this project

longfellow-spark is a personal project of its author, Paolo De Rosa. It is not affiliated with the author's employer, nor with Google or the Post-Quantum Cryptography Alliance. The views and opinions expressed in it are the author's own and do not represent those of the author's employer.

## Licence

Apache-2.0.
