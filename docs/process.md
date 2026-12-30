# Development process

How work on this project is planned, tracked and delivered. It applies to every contributor,
including the maintainer. The rules of proof and of documentation it refers to are in the
[verification approach](guide/verification-approach.md), the [trust model](guide/trust-model.md)
and the [records](adr/README.md).

## Planning structure

| Level | GitHub feature | Purpose |
| --- | --- | --- |
| Milestone | Milestone | A deliverable with a criterion of its own, fixed by a record: a phase, a performance or memory milestone, a documentation milestone. Its description states the criterion and the record. |
| Block | Issue of type *Story* | One increment that is designed, proved, measured, documented and reviewed on its own, usually one pull request |
| Task | Issue of type *Task* | Work with no proof obligation of its own: a measurement, a document, tooling, a release |
| Bug | Issue of type *Bug* | A defect in merged or released behaviour, or a wrong statement in the documentation |

The project board, *longfellow-spark roadmap*, shows every open item with its status, milestone
and labels. A block too large for one pull request is split into sub-issues. Every item has a
milestone, except the tasks of tooling and surveillance (the scripts of the proving machine, the
watch on the proof budget), which may have none. A dependency between issues is a GitHub
blocked-by relation on the issue that waits.

## Writing a block

Every block uses the *Block* issue form and states:

- its goal, in one or two sentences; when the reader is the one served, as in the guide, the
  goal may be written as "As an evaluator, I want … so that …";
- the context: the record that governs it, the guide chapter it belongs to, the sections of the
  specification and the files of upstream it follows;
- numbered acceptance criteria, each one checkable;
- the proof obligations: the units and contracts it adds or changes, with the assurance level
  of each (Gold, Silver, tested, trusted);
- the measurements it must report, with the criterion they are compared against;
- the tests and vectors it adds;
- the documentation it owes: the chapter, the records, the package headers, the trust model, the
  changelog;
- the decisions it needs from the maintainer before the work (a contract weakened, an assurance
  level changed, a prover setting changed);
- what is out of scope.

## Definition of Ready

A block may move to *Ready* when:

- its acceptance criteria are complete and checkable;
- the decisions it depends on are recorded, as *Proposed* at least, in a record;
- every issue it is blocked by is closed;
- any decision the maintainer must take before the work has been taken, and is stated in the
  issue.

A task or a bug moves to *Ready* when every issue it is blocked by is closed. An item that
waits on an open issue stays in *Backlog*, whatever else is ready.

## Workflow

| Status | Meaning |
| --- | --- |
| Backlog | Identified, not yet ready |
| Ready | Meets the Definition of Ready |
| In progress | Being implemented on a branch |
| In review | Pull request open |
| Done | Merged and meets the Definition of Done |

Branches are named `<type>/<issue>-<short-slug>`, for example `block/57-packed-first-step`
or `task/58-prover-memory-profile`. Pull requests reference their issue with `Closes #57`.

The gate of a pull request is three checks, all green: `verify` (GitHub Actions: build,
partitions, tests, command line, vectors, lint), `lean` (GitHub Actions: the step `lean`, the
Lean proofs of `lean/` built from Mathlib's cache, their axioms checked, the environment
replayed by `leanchecker`, the model's vectors compared) and the status `prove` (`make check`
on the proving machine, posted by `scripts/remote-check.sh`). The ruleset on `main` requires
the three. The
machine runs on its own clone, restored to the commit and checked clean at it before the
run starts; the copy of upstream for the cross-check is checked the same way at the pin. The
proving machine's `make check` also runs the cross-check of the mDoc proofs with upstream's
verifier, which needs cargo and a clone of upstream and is skipped, with a line saying so,
where they are absent (`scripts/cross-check-upstream.sh`, ADR 0087), the step `lean` (the
Lean proofs of `lean/` that the SPARK proof cites, built with Mathlib's cached files, their
axioms checked, the environment replayed by `leanchecker`; skipped, with a line saying so, in
the job `verify` of GitHub Actions and run by its job `lean`; chapter 10 Section 2.8),
and the proof of age
from every one of upstream's 38 test documents (`scripts/mdoc-cases.sh`), which is skipped,
with a line saying so, on GitHub Actions, whose job would exceed its 45 minutes.

The step lint (`make lint`), in both checks, holds these rules:

- the tests of the clean checkout the proving machine makes pass (`scripts/clean-checkout-test.sh`);
- every relative link of the Markdown under `docs/` and of the README resolves: the file
  exists, with the case as written, and an anchor names a heading of the target, as GitHub
  computes it (`scripts/check-links.py`). A wrong link in the body of an Accepted record stays,
  corrected in its Status line (ADR 0042); the script lists each such link with where it is
  corrected, and fails if the link is no longer there. Its tests run first
  (`scripts/check-links-test.py`): broken links it must report, valid ones it must accept;
- every unit named in a diagram of the guide or in a code map exists, every subprogram named
  is declared in its unit, and every unit of the proof partitions and of `cli/src` is in at
  least one map (`scripts/check-map.py`);
- the attribution of profiles by step that the performance page's matrices use gives each
  recorded call stack of its tests the expected step and circuit
  (`scripts/measure/attribute-steps-test.py`);
- the script that gives each chapter of the guide its table of verification conditions counts
  small runs right and refuses those whose units do not add up to the summary of GNATprove
  (`scripts/vc-count-test.py`, for `scripts/vc-count.py`);
- every body of `src/` outside SPARK, which the proof takes as given, has a row in the register
  of the trusted base whose column Item names it by its full name (its unit, the packages that
  enclose it, its own name); the aspect or pragma is found across line breaks, in the text read
  as Ada's lexer reads it (comments removed, string and character literals blanked); a body
  outside SPARK nested in a subprogram body, and a file whose scopes the script cannot follow,
  are refused (`scripts/check-spark-off.py`, after its tests `scripts/check-spark-off-test.py`);
- no call is dropped by the compiler: GNAT 16.1.0 removes a call statement to an ordinary
  procedure, without a message, when the homonym it meets first is ghost code at a level the
  build disables (#291). Each project is compiled in a temporary tree with its expanded code
  written out: the library, the tools' shipped build, and the three test projects. A statement
  removed while its name resolves, in the cross-references, to code that is not ghost fails the
  step. A generic body is read twice. Its own expansion is read as any unit's; a call dropped
  there fails the step even when every instance keeps it, which errs on the safe side. Each
  instance's expansion has no source lines, so for each name that is both a procedure that
  is not ghost and a ghost entity, the calls in each body of the generic are counted in the
  same body of every instance, including those declared inside another generic and those of
  a generic held by another unit's package; an instance with fewer fails the step (#297).
  The step rests on a reader of the
  cross-reference format and of the expanded code written from observation of what
  GNAT 16.1.0 writes, in which the reviews found nine defects, now fixed; its tests pin that
  reader's behaviour on a small reproducer and a small generic, and are run first when the
  compiler changes (`scripts/check-dropped-calls.py`, after its tests
  `scripts/check-dropped-calls-test.py`; `make dropped-calls` alone; about five minutes on a
  laptop, of which the instances take about half a minute);
- no em-dash in any tracked file but the files ported from upstream under `lean/Upstream/`,
  which keep upstream's bytes;
- none of the attribution and tooling words that `scripts/check.sh` lists, in any tracked file.

Each proof is proved again only when its inputs changed (ADR 0088). `scripts/remote-check.sh`
lists the proof inputs of the commit for each prover, each file by its git object hash, and
digests each list:

- **the SPARK proof**, every file gnatprove reads: the project file and the source directories
  it names, `alire.toml` (the toolchain pins), the partition list, every configuration pragma
  file, the gnatprove command lines of `scripts/check.sh` and the Makefile, and the steps of the
  proof (#238): the functions of `scripts/check.sh` that run the SPARK proof and its audit, the
  steps of `all` and of the `reuse` targets in their order, and the Makefile's rules of those
  targets, each without comment lines;
- **the Lean proofs**: the tree of `lean/` (the Lake project, its pinned versions, the sources
  and the scripts of the step), the vectors `tests/vectors/lean_gf2_128.txt` that the step
  compares with the model's output, and the text of the step `lean` of `scripts/check.sh`.

For each prover, if an ancestor along any parent has the same digest and its status `prove` is
success, that proof is reused. When both are, the machine runs every check but the proofs
(`make check-reuse`: build, partitions, tests, the command line with the 38 test documents and
the cross-check of the mDoc proofs, vectors, lint, about twenty minutes). When only the SPARK
proof is, it runs the step `lean` too (`make check-reuse-spark`, a few minutes more); when only
the Lean proofs are, it runs the SPARK proof too (`make check-reuse-lean`). `prove` is posted
naming, for each proof reused, the proved commit and the digest. Otherwise the machine runs
`make check` and proves both from scratch. `make check` removes the build directories first
and builds from scratch too (`alire/`, `config/` and the Lean build `lean/.lake` stay), then
runs the checks of minutes (build, partitions, tests, command line, vectors, lint) before the
hours of the SPARK proof, so that a defect they find does not wait for it. After the proof it
audits the run's output: the files of every unit add up to the summary, and no check is
unproved or justified and no unit has a `pragma Assume` (`scripts/vc-count.py --all`). The
Lean proofs come last. `make check-reuse-lean` audits its proof the same way. The SPARK proof runs whenever the project file names
a source directory, a file or an attribute the list does not cover, declares its source
directories conditionally or more than once, or when a project file the list does not know
appears. A merge of `main` into a branch that brings no change of the inputs reuses the proofs
like any other commit. `scripts/remote-check.sh --digest [commit]` shows both lists, both
digests and the proved ancestor of each without starting anything.

The proof from scratch stays the rule at three points, with `scripts/remote-check.sh --full`:
every release tag, every milestone close, and once a week on `main`. The weekly proof runs on
the dedicated server (ADR 0101). A scheduled job of the maintainer's laptop is to start it on
Monday at 03:00; until that job exists, the maintainer starts it by hand, on Monday or on the
first working day after it, with the server's configuration (below, "A host that is always on"):

```bash
git fetch origin                            # origin/main at the head of main
scripts/upstream-watch.sh --notify          # the watch on upstream, below
scripts/remote-check.sh --full origin/main  # the proof from scratch of the head of main
```

The fetch comes first and must succeed: `--full` proves the commit that `origin/main` names
in the local clone, without fetching, so a stale `origin/main` would prove an older commit.

The run is detached on the machine, takes about 550 minutes on the server, and posts its
status on the head of `main` when it ends. The server needs no cloud session. On the Google
machine a proof needs gcloud's session at the start and at the collection; if it expires
before then, the proof goes on and its result is picked up later (below).

From 14 to 21 December 2026 a scheduled job on the maintainer's machine (a launchd agent,
`scripts/weekly-proof.plist` and `scripts/weekly-proof.sh`, #236, #254, #262) was meant to start
the weekly proof on Monday at 03:00. It never ran one. At its first scheduled run, on
21 December, `gcloud` was not on the job's path, and gcloud's session had expired in any case.
Every proof needs a valid gcloud session when it starts and when it is collected, so it needs
the maintainer near it all the same. The job was removed (#273). Before 14 December no weekly
proof from scratch ran, although the job's file was in the repository from 9 November 2026.

**The watch on upstream (#236).** Before the weekly proof the maintainer reads upstream's `main`
and tags with `scripts/upstream-watch.sh`. It runs `git ls-remote` on upstream's public
repository, with no credential, and compares the result with `scripts/upstream-refs.txt`, the
last reading. It prints one line, "unchanged" or what moved, and with `--notify` shows a
notification when something moved or upstream could not be read. Its result does not stop the
proof. The record changes only by a pull request, once what moved has been read and its
consequences for the pins considered (ADR 0097): `scripts/upstream-watch.sh --update` rewrites
it. Upstream's tags come without GitHub releases and a push to its `main` is not notified, so
watching its releases on GitHub would not be enough.

**gcloud's session (#262).** gcloud's session on the maintainer's account expires some hours
after each login: 16 by default, the organisation's Google Cloud session control. gcloud is
needed when a run starts and when its result is collected, not in between.
`scripts/remote-check.sh` tells an expired session from a network or a token service that is
down by the reason in gcloud's message ("Reauthentication failed", or Google's error
`invalid_grant` or `invalid_rapt`), since both ask for `gcloud auth login`, and stops with a
status of its own instead of retrying:

- 3, before the launch: nothing started, nothing posted;
- 4, while waiting for the run, or in `--collect`: the run goes on and the machine stops itself at its end. The
  status `prove` stays `pending`, as posted at the launch, not a failure. `gcloud auth login`,
  then `scripts/remote-check.sh --collect <commit>`, post the result.

## The proving machines

Two machines prove, and the status `prove` counts from either (ADR 0101). Each gate runs on one of them, chosen by the maintainer when launching it:

- **The Google machine,** a virtual machine on Google Cloud (c4-standard-24, Intel Xeon Platinum 8581C, 12 cores, one thread per core; ADR 0060, ADR 0062). Its status says "on prove-runner". A proof from scratch takes about 650 minutes. The performance measurements stay on it.
- **The dedicated server,** always on (AMD Ryzen 9 7950X3D, 16 cores, one thread per core: the processor's second hardware threads are switched off by the kernel parameter `nosmt`). Its status says "on prove-server". A proof from scratch takes about 550 minutes. The weekly proof runs on it.

Per check, the server takes 0.90 times the Google machine's processor time (the median over 49,889 checks; ninety per cent at or below 1.04). The tools are the same on both, and so are the digests of a commit's proof inputs, so a proof made on one machine may be reused by a run on the other. A change of either machine's configuration needs the maintainer's agreement.

Each runs `make check` on demand through `scripts/remote-check.sh`:

```bash
scripts/remote-check.sh               # make check on the pushed commit, posts the status prove
scripts/remote-check.sh --collect     # picks up that run later, if the terminal was closed
scripts/remote-check.sh --digest      # the proof inputs of HEAD for each prover, the digests, the proved ancestor of each
scripts/remote-check.sh --full        # the proof from scratch even when the inputs are unchanged
scripts/remote-check.sh --tree prove  # the working tree as it is, any target, posts nothing
REMOTE_CHECK_CACHE=1 scripts/remote-check.sh --tree build prove-partition PARTITION=catalogue  # the same, with the results cache
scripts/remote-check.sh --tree build prove-alone UNIT=catalogue_hash SUBP=catalogue_hash.adb:1538  # one subprogram proved alone
scripts/remote-check.sh --tree-collect  # picks up a tree run later, if the terminal was closed
```

**A host that is always on (#285).** The script drives one of two kinds of host:

- **The VM above, by default.** It is started for a run and powers itself off five minutes after it. It is reached through gcloud, whose session must be valid.
- **A host of kind `ssh`.** It is always on and reached by ssh with a key. Nothing is started or stopped, no cloud session is checked, and no run arms a poweroff.

Everything else is the same for both: the lock, the free space, the results kept, the collection and the status. The kind and the host come from a local configuration outside the repository, `~/.config/longfellow-spark/remote-check.conf`, or the file named by `REMOTE_CHECK_CONFIG`:

```text
kind=ssh
host=<the name or address ssh connects to, without a colon>
user=<the account the runs use>
key=<the private key>
label=<the host's name in statuses and messages>
```

- **The label** is the only name of the host that leaves the laptop: the status `prove` says "on <label>". It holds letters, digits and hyphens only, so a host name with its domain is refused, and at most 12 characters, so that every status fits the 140 that GitHub allows.
- **The host** is a name or an IPv4 address: an IPv6 address would break the destination of rsync, so a host with a colon is refused; an alias of `~/.ssh/config` serves instead.
- **The host's key** must already be in `~/.ssh/known_hosts`. It is checked at every connection.
- **The account** needs, in its home: the repository cloned read-only over https at `~/longfellow-spark`, the toolchain installed through Alire, elan, Rust, and upstream's clone at `~/upstream`. It needs no root rights and no GitHub credential: the status is posted from the laptop.
- **Without the file,** the host is the VM, as before. `scripts/proof-scripts-test.sh` tests both kinds.

**A tree run's results (#264).** The proof results of a tree run, its `.spark` files and `gnatprove.out`, stay in the machine's working tree only until the next run cleans it. So when a tree run ends, the machine copies the results it wrote to `~/runs/<run>.gnatprove/`, where no later run's cleaning reaches; the latest 20 copies are kept. The collector fetches them to `remote-check-results.tgz` beside `remote-check.log`. A run that only builds keeps none: only files newer than the run's start are copied.

A tree run that ended without being collected (the laptop asleep, a gcloud timeout) is marked on the machine until `--tree-collect` has read its log and fetched its results. While the latest tree run carries the mark, `--tree` does not start and names the `--tree-collect` to run. A sequence of tree runs therefore stops at the first collection that fails, and the results of the run not collected stay to be read. The commit runs of the gate are not held back by it.

A tree run may use a results cache, on request (`REMOTE_CHECK_CACHE=1 scripts/remote-check.sh --tree ...`). GNATprove keeps in a directory of the machine the results of each subprogram and each prover's answer on each goal. An entry is missed when the generated text of the subprogram, or of the goal, changes. That happens for the subprograms of the unit that changed and for those of the units that see a changed declaration; the others are taken from the cache. It exists to shorten development runs of a large unit.

Four cases were tested on 11 December 2026, during #222, each with a change made only in the copied tree:

1. A contract: the postcondition of a lemma of `Sha256.Trace.Netlist.Gadget` changed. The checks of `Catalogue_Hash.Blocks` that rely on it were proved again and failed.
2. A visible expression function: `H_Words` of the same unit changed. The check of `Catalogue_Hash.Blocks` that reads it was proved again and failed.
3. A body that no other unit sees: the body of a lemma of the Gadget changed. Every check of `Catalogue_Hash.Blocks` was taken from the cache.
4. The body of a generic unit: a body of `Catalogue_Polynomials` changed, its instance `Catalogue_Polynomials_GF2_128` unchanged. The instance's check was proved again and failed.

No case returned an old result for a changed check. Whether the key also covers the provers' limits was not tested. The rule that makes it unnecessary: the cache is emptied whenever the prover settings or the toolchain change. `prove-partition` keeps beside the cache a record of the package `Prove` of the project, its own gnatprove flags and the versions and paths of GNAT, gnatprove, Why3 and each prover, compares it at the start of each run, and on a difference, or on a cache with no record, empties the cache and says so in the log. A cache made before its record existed is adopted only by the author's decision, when the settings and the toolchain are known not to have changed since it began: `REMOTE_CHECK_CACHE=1 scripts/remote-check.sh --tree proof-cache-adopt` writes the record with the same code that later compares it, keeps the entries, and refuses when a record exists.

A run with the cache is not a proof that counts: its log says "proof cache: on", and a slice of work is called proved only on a run from scratch or on the gate. `make check` and the commit modes never use it, and `scripts/check.sh prove` refuses to run with it set. The Why3 session under `obj/` is still deleted before every proof: the session matched old results to checks by its own identifiers and returned stale results three times in stage 4, while the cache matches by the generated text.

A subprogram proved alone (`make prove-alone UNIT=<unit> SUBP=<file>:<line>`) is the way to check a fix of one subprogram before the run of its partition. It is a development result, not a proof that counts: a slice is called proved only on a run from scratch or on the gate. It is the only way a limited proof is launched:

- it deletes the Why3 session first, as every proof does, and its log says "session cleaned";
- it gives gnatprove the flags of `prove-partition`, and the prover settings come from the project file, so it proves under the same limits;
- its log names the subprogram and the sources (the commit, or for a tree run the commit the tree was copied from and whether it had uncommitted changes), then lists the checks of that subprogram that were not proved.

A lint test fails if the command stops cleaning the session or its flags differ from `prove-partition`'s. The rule comes from #261: two subprograms proved alone by a command typed by hand, on a session left by earlier runs, reported the step limit reached with far fewer steps than the budget of 600,000 that the project sets; the same sources were proved once the session was cleaned.

No run depends on the connection: the laptop may sleep. The machine keeps the result and shuts itself down; the script reads the result when it next reaches it, and for a pushed commit posts the status. It then stops the machine, unless another run holds it.

- **Success only with the evidence read.** The status is `success` only for a run whose log was read back and whose kind (`make check` or a reuse, with the commit and digest reused) is known. A missing or unknown kind, a log that could not be read, a run lost, or a run that could not start (the fetch or the checkout failed) posts `error`.
- **One run at a time.** A run started while another holds the machine is refused, in either mode. Both modes take the machine under one lock on it, so two runs launched at the same moment cannot both start. One job at a time stays the rule, since a refused run must be started again.
- **One job per machine (ADR 0101).** Two jobs on one machine, measured on the server on 26 December 2026, finished no sooner than one after the other: 148 minutes against 144. Each was slowed by waiting for cores, the partition 2.1 times, the longest proof by 37 per cent. The processor time of each check barely changed, 1.2 per cent in the median: the reason is the gate's length, not the 60-second rule.
- **The tools' versions** start each run's log (`scripts/tool-versions.sh`): the system, Alire, GNAT, gnatprove with Why3 and each prover, Lean, Rust, Python, and the commit of upstream's clone.
- **The free space (#276).** Every run starts only with 50,000 MB free on the machine's disk (`MIN_FREE_MB` in `scripts/remote-check.sh`). The details follow.

**The space a proof needs.** The figures below are in MB of 1,048,576 bytes, as `df -B1M` counts them.

- A proof from scratch needs at least 35,331 MB above the free space at its start, as measured on 24 to 25 December 2026 (the gate of 02c7412). That run had up to 25,247 MB in `/tmp` at once, the problem files that Why3 writes there for the provers, almost all of them for `Catalogue_Hash`. It kept about 12,300 MB of proof output in the working tree.
- On 22 December 2026 the need was 29,375 MB, with up to 19,206 MB in `/tmp` (#275). It grew by about 6,000 MB with one change to `Catalogue_Hash` (#278), so the threshold was raised from 45,000 to 50,000 MB (#279): from 50,000 MB, the run of 24 December would have ended with about 14,700 MB free at its least.
- On 21 December 2026 a proof from scratch started with 30,165 MB free and filled the disk. The provers' answers were lost, and the proof failed with 31 checks unproved; the next run, with the space it needed, proved them all. How much the need varies between runs of the same sources is not yet known.
- `scripts/space-guard.sh` checks the space. `scripts/remote-check.sh` sends it to the machine with each launch, so that a commit older than the script is checked too.
- When the run proves, the guard first cleans the proof session, as the run itself would. It then reads the free space: it measures, it does not estimate.
- Below the threshold the run does not start. Its log says why, and a commit's status `prove` is `error`, since nothing was checked.
- There is one threshold for every kind of run. The peak comes from one unit, and a partition run of that unit reaches it as the whole proof does.
- The log of every run gives the free space at the start, the least free space and the peak of `/tmp`. The collector prints them too.
- A run that used more than 40,000 MB above its start is named in its log, to be reported to the maintainer with a proposal for a new threshold.

## Proof rules

- No `pragma Assume`, anywhere, ever.
- A contract is not weakened, and the assurance level of a unit is not changed, without the
  maintainer's explicit agreement, recorded in the record that governs the unit. The issue
  carries the label `needs: approval` until it is given.
- The prover settings (`longfellow_spark.gpr`, package `Prove`) change only with a recorded
  rationale.
- **No check above 60 seconds of processor time** in the per-check results of the machine that
  ran the gate, the Google machine or the dedicated server (ADR 0101). It is one rule, for a
  subprogram proved alone and for a gate. The provers are stopped at 241 seconds of processor
  time, twice the timeout plus one, so a check that keeps the rule is proved again on a processor
  up to four times slower ([the primer, B9.5](guide/00-primer-spark.md#b95-a-slower-machine)). A
  check above it in new code is split by the change that adds it.
- **The rule does not hold on `main` yet.** Eight checks of older code are above it on one
  machine or both, in the last proof from scratch on each, with the same proof inputs (318267b
  on the Google machine, 561a44e on the server, 27 and 28 December 2026). Four on both:
  `Lemma_Mac_Close` of the P-256 and of the Q-256 field, `Fixed_Rows` and `Quad_Rows` of the
  Ligero prover on GF(2^128). Four on the server only: `Lemma_Low128_All` (92.2 s),
  `Lemma_Kara_Bit`, `Lemma_Rev_Shift` and `Place_Pads`. #298 brings them to 40 seconds or
  less; ADR 0101 gives each time.
- **A check's time is read in its partition or in the gate, not alone.** A subprogram proved
  alone (`prove-alone`) is proved with a smaller context, and its time does not predict the
  gate's: `Place_Pads` of `Mdoc_Inputs` took 0.5 seconds alone and 66.9 in its unit. A check
  is judged hardened, at 40 seconds or less, on its time in its partition
  (`prove-partition`), and kept within the rule on its time in the gate.
- **A check proved on one machine and not on the other** fails the gate on the machine that ran
  it. It is reported, and treated as a slow check to harden.
- An unproved check in existing code is reported with a diagnosis before it is touched. Unproved
  checks in the code a block adds are fixed by the block and listed, with their diagnosis and
  fix, in the pull request.
- Package headers state the proof status honestly: proved, tested, trusted, and cite the
  records and the guide sections they implement.

## Measurement rules

- Measurements are taken on the proving machine, in one session, three runs per commit, the
  median reported, with upstream's bench in the same session. Sessions are not compared with
  each other.
- A performance or memory change reports the figures before and after, and the proofs of the
  command line unchanged byte for byte where that is expected.

## Testing policy

The proofs cover every line of SPARK code for every input: no run-time error anywhere, and the
functional contracts of the Gold units. Tests therefore have a different job from the one they
have in a project without proofs. They do three things:

- they check that the ghost references the code is proved against read the specification
  correctly: known-answer vectors from the specification, and vectors of intermediate state
  extracted from upstream;
- they cover what is only tested or trusted: completeness (the verifier accepts the honest
  proof), interoperability with upstream, the units outside the proof perimeter (the command
  line, the randomness source), and the tested build when there is one;
- they stand in for the properties no proof expresses: soundness and zero knowledge are
  properties of the protocol and are addressed by fidelity to the specification, checked step by
  step; constant time is a coding discipline, checked on the generated code.

Every test harness under `tests/` compiles the library with assertions on, so every executable
contract and invariant runs; a contract violation is a test failure. `interop_kat` and
`first_step_bench --check` are the exceptions: they run on the release build of the command line,
without assertions, so they test the verdict, not the contracts. In the test build a harness
compares on small inputs, since executed contracts can cost far more than the code; large inputs
are compared in the release build.

A rule for the harnesses, learnt in the memory milestone: in the test build, compare on small inputs; measure in the release build. The harnesses of `tests/` run every executable contract and ghost function, and some cost far more than the code they check: a postcondition that names a recursive reference, such as `Eval_Bound_Quad`'s `EBQ_Ref`, runs a recursion over the terms of the layer at every call, and the loop invariants of a table builder cost the size of the table at every iteration. `circuit_kat` therefore compares the packed first step with the expanded one on the small layers only (at most 128 terms without the eq tables, Logv and Logw at most 10 with them), and `first_step_bench` in the release build (`cli/`, assertions off) compares and times the two on every layer of the mDoc circuits (chapter 3, Section 3.5). A comparison on a large input belongs in the release build, as a test (`first_step_bench --check` in the `cli` step of `make check`) or as a measurement.

The categories of test, each with its place in the repository:

| Category | What it checks | Where |
| --- | --- | --- |
| Specification vectors | A reference against the specification's own examples | `tests/vectors/`, generated by independent scripts |
| Upstream vectors | Intermediate states and outputs of upstream on the same inputs | `tests/vectors/upstream/` |
| Interoperability and byte identity | Upstream's proofs accepted, and this project's accepted by upstream (interoperability); upstream's proofs reproduced byte for byte from the same inputs and seeds (byte identity) | `interop_kat`, the command-line programs |
| Negative vectors | Every refusal status produced by at least one input | the harness of the unit that reports it |
| Generated-code checks | No conditional branch or data-dependent index in the listed constant-time functions | planned: a script under `scripts/`, run by the check `verify`; until then, a reading of the disassembly |

A unit that is only tested or trusted names, in its header, the tests and vectors that cover
it. The trust model says which units these are.

Planned, each in its milestone: test coverage per unit, a differential campaign against
upstream on random inputs, a mutation campaign, and a timing measurement of the field kernels
(the certification block); fuzzing of the parsers in the tested build (M3). The policy is
recorded in a record of its own.

## Definition of Done

A block is done when:

- every acceptance criterion is met;
- the gate is green: `verify`, `lean` and `prove`;
- every check in the units it touches is proved, with no justification and no `pragma Assume`;
- the measurements it owes are reported in the pull request and, where a record requires it,
  in that record;
- the tests and vectors it owes are in the repository;
- the documentation it owes is written: the chapter, the records (*Accepted* when the code that
  realises them is merged), the package headers, the trust model, the trusted base register
  for an item it adds or discharges, the changelog;
- a chapter it changes describes the design as it is: no chapter or record carries a dated
  "Update" paragraph. What changed, and when, goes in the records and the changelog; an
  Accepted record's body is not edited, its Status line carries a dated note (ADR 0042);
- the pull request has been reviewed against the checklist below.

## Review checklist

- Does the code follow the specification section and the upstream file it cites, and is every
  divergence recorded?
- Is every new contract either proved or stated as tested or trusted, in the header and in the
  trust model? Does every new trusted item have its row in the trusted base register?
- Is any secret-dependent branch or index in executable library code?
- Do the measurements satisfy the measurement rules, and is the comparison with upstream at equal
  scope?
- Are the chapter, the records, the headers and the changelog consistent with the code, names
  and numbers included? Does the chapter describe the current design, with no dated "Update"
  paragraph?
- Is the issue's "out of scope" respected, with nothing added on the way?

## Labels

| Label | Use |
| --- | --- |
| `area: fields`, `area: sumcheck`, `area: ligero`, `area: verifier`, `area: prover`, `area: circuits`, `area: mdoc`, `area: docs`, `area: measurements`, `area: ci` | The part of the project concerned |
| `assurance: gold`, `assurance: silver`, `assurance: tested`, `assurance: trusted` | What the item delivers or changes, read with the trust model |
| `needs: adr`, `needs: discussion`, `needs: approval` | What must happen before the work can proceed |
| `blocked` | Waiting on something that is not an issue (an upstream change, an external decision), named in the issue; a wait on an issue is a blocked-by relation, not a label |
| `priority: high`, `priority: low` | Deviation from normal priority |

Issue type, milestone and status are not duplicated as labels. Dependabot labels its pull
requests `area: ci` (`.github/dependabot.yml`); they need no issue.

## The review at the close of a milestone

Before the closing record of a milestone, the whole repository is reviewed:

- the documents against each other and against the code;
- the alignment with upstream and with the pinned specification;
- the integrity of the proofs;
- the clarity of the guide for its reader, and the evidence for certification;
- the commands the guide gives for reproducing the evidence, run as written on a clean clone, on the proving machine, with their outputs compared with the text.

The author triages the findings: each is fixed in a pull request of its own before the closing record, recorded as an issue, or answered with the reason.

## Releases

A release is tagged `vX.Y.Z` from `main` when its milestone's criterion is met, and published
as a GitHub release whose notes are the changelog section of that version. Before the tag,
the version in `alire.toml`, which the library is built with, is set to the release's
number in the same pull request as the changelog section. On the release commit, beside the
proof from scratch (`scripts/remote-check.sh --full`), the Lean proofs are built once with
Mathlib from source, without its cache (`scripts/remote-check.sh --tree lean-source` on a
clean tree of that commit; register row L2); the release's pull request reports its result.
Before the tag, run `scripts/remote-check.sh --full` on the commit to be tagged. Its status
`prove` must say "make check passed", not "proof inputs ... as ...": a reused proof does not
count for a release or a milestone close, even when the inputs are unchanged.
That run includes the check that no call is dropped, in every instance of every generic body
(step `lint`; `make dropped-calls` alone): so it runs at every release and milestone close,
and at every pull request, a change that gives a generic body a call to a name that a ghost
entity also has included.
Until the interface
of the project is more than the pinned specification, the version numbers mark milestones, not
API compatibility, as [CHANGELOG.md](../CHANGELOG.md) says.
