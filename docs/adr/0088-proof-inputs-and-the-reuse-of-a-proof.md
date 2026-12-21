# 0088 The proof inputs and the reuse of a proof

## Status

Accepted (2026-11-09, at the merge of pull request #145; proposed 2026-11-09 with #144). Amends [ADR 0062](0062-proof-on-demand.md): the text-only mode and its list of harmless files are replaced by the rule below. Amends [ADR 0087](0087-cross-check-with-upstream-at-every-gate.md) on one point: the cross-check runs at every gate, proof proved again or reused.

Note of 25 November 2026, #169. The proof inputs include the Lean proofs: the tree of `lean/` and a hash of the `lake` command lines of `scripts/check.sh` (`lean-lines`), as `gnatprove-lines` does for GNATprove. A commit whose `lean/` or Lean step changes is proved again, SPARK and Lean; one whose inputs are unchanged reuses both. A commit before `lean/` existed has neither line.

Note of 14 December 2026, #233. The gnatprove command lines include the assignments of the arrays of flags that a gnatprove line expands (`partition_flags`, `cache_flags` in `scripts/check.sh`), whose options are on a line of their own; the gate's `make check` writes its flags on the gnatprove line and was covered already. The walk reads the latest state of the status `prove` from the combined status of each commit, which has one state per context, not from the first page of its list of statuses.

Note of 26 November 2026, #212. The proof inputs are two lists, each with its digest, one per prover, and each proof is reused on its own. The SPARK proof's list is the list of the Decision, without the two Lean lines. The Lean proofs' list is the tree of `lean/`, the vectors `tests/vectors/lean_gf2_128.txt` that the step `lean` compares with the model's output (an input the note of 25 November missed), and a hash of the text of the step (the function `do_lean` of `scripts/check.sh` without its comment lines), in place of `lean-lines`. The machine runs `make check-reuse` when both proofs are reused, `make check-reuse-spark` when only the SPARK proof is (the step `lean` runs), `make check-reuse-lean` when only the Lean proofs are (the SPARK proof runs), and `make check` otherwise; the status names the proved commit and the digest of each proof reused. A commit without `lean/` has no Lean proofs: the reuse of its SPARK proof is `make check-reuse`, as before. The target must be one the commit's own Makefile has; a commit older than the partial targets runs `make check`. The functions are `spark_inputs`, `lean_inputs` and `proved_bases`. For a commit without `lean/`, the SPARK digest is the digest of the Decision, so the digests the guide cites stay valid.

Note of 9 December 2026, #222. Development runs of a tree (`scripts/remote-check.sh --tree`) may use GNATprove's results cache on request, whose entries are missed when the generated text of a subprogram or a goal changes, and which is emptied when the prover settings or the toolchain change; such a run posts nothing and is not a proof that counts. The reuse of this record is unchanged: a proof is reused only from a proved commit with the same digest, and a proof that is not reused runs from scratch; `scripts/check.sh prove` refuses to run with the cache set. The gnatprove command line of `prove-partition` changed with the cache option, so `gnatprove-lines` changes once and the next gate proves from scratch. The rule and its reason are in `docs/process.md`.

Note of 16 December 2026, #238. The inputs of the SPARK proof include the steps of the proof (`proof-steps`): the text, without comment lines, of the functions of `scripts/check.sh` that run the SPARK proof and its audit (`clean_session`, `prove_summary`, `do_prove`, `do_audit`), of the branches `all` and `reuse` of its dispatch, which give the order of the steps, and of the Makefile's rules `check` and `check-reuse`, `check-reuse-spark`, `check-reuse-lean`. A change to them can change what a gate proves without changing a gnatprove line; such a commit is proved again. A change elsewhere in `check.sh` still reuses the proof. The Makefile's rules are read as make reads them: every rule that names one of those targets, with its recipe across blank and comment lines. A Makefile with a conditional, an `include`, a `define` or `.RECIPEPREFIX` is not read. When one of them is not found or the Makefile is not read, the list fails and the proof runs.

Note of 21 December 2026, #273. The weekly proof from scratch of `main` is started by hand by the maintainer, with `git fetch origin` and then `scripts/remote-check.sh --full origin/main`, not by a scheduled job. The job of the Decision (`scripts/weekly-proof.plist`, later with `scripts/weekly-proof.sh`) never ran a proof: it was first installed on 14 December 2026, and at its first scheduled run, on 21 December, `gcloud` was not on its path and gcloud's session had expired. Every proof needs a valid gcloud session at its start and at its collection, so it needs the maintainer all the same. The job's files are removed; the three points of the proof from scratch are unchanged. `docs/process.md` gives the commands.

## Date

2026-11-09

## Context

Every gate proves the whole project from a clean session: `scripts/check.sh` runs `gnatprove --clean` before `gnatprove`, because a kept session returned stale results for unchanged checks (three false failures in stage 4), and [ADR 0020](0020-prover-configuration-step-budget.md) rejected session replay. The proof takes about 150 of the 163 minutes of `make check`; the other steps (build, partitions, tests, the command line with the cross-check of [ADR 0087](0087-cross-check-with-upstream-at-every-gate.md), vectors, lint) take about fifteen.

The proof reads a short list of files: the SPARK units under `src/`, the project file `longfellow_spark.gpr` (the source directories, the compiler switches through the project Alire generates under `config/`, the `Prove` package with the provers, the step budget, the timeout and the memory limit), the toolchain pinned by `alire.toml` (GNAT, GNATprove, sparklib, exact versions), and the gnatprove command lines of `scripts/check.sh`; the partition list `scripts/prove-partitions.txt` decides what a partition run proves. It does not read `tests/`, `cli/`, the rest of `scripts/`, the workflows, the vectors or the documents.

Of the four gates of 8 and 9 November 2026, three (#133, #141, #143) proved the same 37,810 checks on the same sources as the gate before them, about eight hours of the machine; a merge of `main` into the branch of #138, with the same sources, had no `prove` until the maintainer posted it by hand. [ADR 0062](0062-proof-on-demand.md) had given `scripts/remote-check.sh --text-only` an allowlist of files that cannot change the proof (Markdown, LICENSE, the configuration under `.github/`), extended by #132 to `scripts/measure/`; an allowlist of what is harmless grows one exception at a time, where the list of what the proof reads is short, stable, and can be read from the project file itself.

## Decision

**The proof inputs** of a commit are, each by its git object hash, one line each:

- `longfellow_spark.gpr`, and the tree of every directory its `Source_Dirs` names and the repository holds (`src/`); `config/` is generated by Alire from `alire.toml` and is recorded as "generated";
- `alire.toml` (the exact pins of the toolchain), and the lockfile whenever it is in the repository (`alire/alire.lock`, where Alire 2 keeps it, or `alire.lock`);
- `scripts/prove-partitions.txt`;
- every configuration pragma file (`.adc`) anywhere in the repository (none today);
- the gnatprove command lines of `scripts/check.sh` and the Makefile (the lines that name `gnatprove`, continuation lines joined first so that an option on a line of its own counts, comment lines excluded), as one hash.

The **digest** is the SHA-256 of that list. `scripts/remote-check.sh --digest [commit]` prints the list, the digest and the proved ancestor with the same digest, if any.

**The rule.** Before starting a run for a commit, `scripts/remote-check.sh` computes its digest and walks its ancestors, along every parent, within 200 commits, for one whose digest is equal and whose status `prove` is success. If it finds one, the machine runs `make check-reuse` (every check but the proof: build, partitions, tests, the command line with the cross-check, vectors, lint) and the status `prove` is posted as success with the description "proof inputs <digest> as <commit>, proved; build, test, cli, vectors, lint passed on prove-runner in N min". Otherwise the machine runs `make check` and proves from scratch, as before. A reused status counts as a proved ancestor for later commits: it names the commit it rests on, and every chain ends at a proof from scratch.

**The refusals.** The reuse is refused, and the proof runs, when the project file uses an attribute the list does not cover (`Source_Files`, `Excluded_Source_Files`, `Excluded_Source_Dirs`, `Source_List_File`, a configuration pragmas attribute), declares `Source_Dirs` more than once or inside a `case` statement, names a source directory by anything but a string literal without wildcards, names one the repository does not hold (`config/` excepted, generated by Alire), withs a project by path other than the generated one under `config/`, or when the repository holds a project file the list does not know (the known ones the proof does not read: `cli/longfellow_verify.gpr`, `tests/longfellow_spark_tests.gpr`). The list of inputs lives in one function of the script, `proof_inputs`.

**The machine always runs.** A reused proof saves the proof, not the gate: the fifteen minutes of checks run on every commit, so the harnesses, the command line, the cross-check with upstream, the vectors and the lint are exercised on the exact commit.

**The proof from scratch** stays the rule at three points, with `scripts/remote-check.sh --full`: every release tag, every milestone close, and once a week on `main`, started on Monday at 03:00 by a scheduled job on the maintainer's machine (`scripts/weekly-proof.plist`, a launchd agent running `--full origin/main`), detached on the machine as the tree runs of #84 are, its status posted on the head of `main`.

**`--text-only` goes.** Its cases, Markdown, LICENSE, `.github` configuration, `scripts/measure/`, are commits whose proof inputs are unchanged; they now take the fifteen minutes, which exercise what they may have changed.

## Alternatives considered

- **Extend the allowlist.** #132 did it once; every new kind of harmless file would need another record. The list of inputs needs none: a new source directory is read from the project file, a new configuration file is found in the tree, an unknown project file refuses the reuse.
- **Keep gnatprove's session between gates.** Rejected in stage 4 for stale results and in ADR 0020 for replay; "proved" means proved from scratch, and the project does not depend on the session's cache being right.
- **Prove the affected partitions only.** Would also save on changes of Ada, but needs the dependency closure of the units, generics and their instances included (the lesson of block 4a: a declaration in a generic's formal package enters every instance); a wrong closure would pass a proof that should have failed. Not taken; possible later, on top of this record.
- **No machine run when the inputs are unchanged.** The hosted `verify` workflow runs build, tests, command line, vectors and lint, but not the cross-check with upstream, and the machine's run is the record the status points to. Rejected: the fifteen minutes stay.
- **Compare diffs against the proved ancestor** instead of digests. The same rule with a weaker tool: a digest is a property of the commit alone, so a merge of `main` or a commit far from the proved one is handled without special cases.

## Consequences

- A change that does not touch the proof inputs costs about fifteen minutes of the machine instead of about 165, and the merge of `main` into a branch needs nothing by hand.
- The description of a reused `prove` names the proved commit and the digest; the gate's record is explicit about what was proved when.
- Every release, milestone close and week has a proof from scratch of `main`; the weekly job's schedule lives on the maintainer's machine, outside the repository, with its file in `scripts/`.
- The pull request of this record takes the full gate, under the rule in force when it was opened.
- A forgotten input is the risk. The source directories are read from the project file, the configuration files and the project files are found in the tree, and the unknown refuses; what the list cannot see is a change of the machine itself (the GNATprove installed there is the one `alire.toml` pins, fetched by Alire) or of Alire's own version, which the weekly proof from scratch bounds to a week.

## Verification impact

No Ada, no contract, no proof setting changes. The gate's rule changes: the proof runs again only when its inputs changed, by digest; `make check-reuse` is the gate's other mode, chosen by `scripts/remote-check.sh` and never by hand.

## References

- #144; the decision note of 9 November; `docs/process.md`.
- `scripts/remote-check.sh` (`proof_inputs`, `proof_digest`, `proved_base`, `--digest`, `--full`), `scripts/check.sh` (`reuse`), the Makefile (`check-reuse`), `scripts/weekly-proof.plist`.
- ADR 0020 (the prover configuration; replay rejected), ADR 0060 and ADR 0062 (the proving machine and the status `prove`), ADR 0087 (the cross-check at every gate), #84 (the detached runs), #132 (the last extension of the allowlist).
