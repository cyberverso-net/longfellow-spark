#  Thin wrapper over scripts/check.sh, the single definition of the
#  project's checks. `make check` runs everything in order and is the
#  definition of done for every commit and every pull request (ADR
#  0041, ADR 0044).

.PHONY: proof-cache-adopt check check-reuse check-reuse-spark check-reuse-lean build prove prove-partition prove-alone partitions-check test cli vectors values bindings lint dropped-calls lean lean-source mdoc-cases sig-relation-cases

check:
	scripts/check.sh all

#  Every check but the proofs reused, for a commit whose proof inputs
#  equal those of a commit already proved (ADR 0088): check-reuse reuses
#  the SPARK and the Lean proofs, check-reuse-spark the SPARK proof only,
#  check-reuse-lean the Lean proofs only. scripts/remote-check.sh chooses
#  them, never a developer by hand.
check-reuse:
	scripts/check.sh reuse

check-reuse-spark:
	scripts/check.sh reuse-spark

check-reuse-lean:
	scripts/check.sh reuse-lean

build:
	scripts/check.sh build

prove:
	scripts/check.sh prove

#  One proof partition of the hosted runner (ADR 0033), for example
#  `make prove-partition PARTITION=p256`; names in scripts/prove-partitions.txt.
prove-partition:
	scripts/check.sh prove-partition $(PARTITION)

#  One subprogram proved alone, a development result, for example
#  `make prove-alone UNIT=catalogue_hash SUBP=catalogue_hash.adb:1538`;
#  the only way a limited proof is launched (docs/process.md).
prove-alone:
	scripts/check.sh prove-alone $(UNIT) $(SUBP)

partitions-check:
	scripts/check.sh partitions-check

#  Adopt the results cache of development runs as made under the current
#  prover settings and toolchain (docs/process.md); with REMOTE_CHECK_CACHE=1.
proof-cache-adopt:
	scripts/check.sh proof-cache-adopt

test:
	scripts/check.sh test

#  The command-line verifier on the upstream proofs (ADR 0046, 0048).
cli:
	scripts/check.sh cli

vectors:
	scripts/check.sh vectors

#  The values check of the SHA-256 clauses on the registered hash circuit
#  (#171), on demand: not in make check since the catalogue proves those
#  clauses (ADR 0095).
values:
	scripts/check.sh values

#  The catalogue's bindings regenerated and compared with the pinned
#  certificate (ADR 0095), on demand and at a release; about 20 minutes.
bindings:
	scripts/check.sh bindings

#  The proof of age from every test document of upstream, alone (the
#  cli step of make check runs it too on the proving machine, not on
#  GitHub Actions; about seven minutes; ADR 0086).
#  Needs the release build.
mdoc-cases:
	scripts/mdoc-cases.sh

#  The relation of the signature circuit against its evaluator, case by
#  case (tests/relation/sig_relation_cases; block 6, chapter 10 Section
#  7). On the proving machine only, as relation_cases. Not yet a step
#  of make check.
sig-relation-cases:
	alr -n exec -- gprbuild -P tests/relation/relation_cases.gpr -p -s sig_relation_cases.adb
	tests/relation/bin/sig_relation_cases \
	   tests/vectors/upstream/mdoc/8d079211715200ff06c5109639245502bfe94aa869908d31176aae4016182121_sig.lfc2 \
	   tests/vectors/relation_cases.txt tests/vectors/upstream/mdoc/testcases

lint:
	scripts/check.sh lint

#  The calls the compiler drops (#291), alone; the step lint runs it too.
dropped-calls:
	scripts/check.sh dropped-calls

#  The Lean proofs of lean/ and the axiom check of the theorems the
#  SPARK proof cites (ADR 0091; chapter 10 Section 2).
lean:
	scripts/check.sh lean

#  At a release: the same proofs with Mathlib built from source, without
#  its cache (docs/process.md, "Releases"; register row L2).
lean-source:
	scripts/check.sh lean-source
