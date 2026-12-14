#!/bin/bash
#  The tests of three rules of the proof's scripts (#233), on temporary
#  trees. Run by the lint step of make check; needs only git, and runs
#  remote-check.sh --digest with a stand-in for gh, so no network.
#  - partitions-check: a body with no spec that is not a subunit is a
#    unit, and must be in a partition; a separate body is not one; a
#    generic spec is not one.
#  - The proof inputs (ADR 0088) count the assignments of the arrays of
#    flags that a gnatprove line expands: a change to partition_flags
#    changes the SPARK digest, so no ancestor's proof is reused.
#  - The walk for a proved ancestor reads the latest state of the status
#    `prove` from the combined status of a commit, not from the first
#    page of its list of statuses.

set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
ROOT="$PWD"
T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT
fail() { echo "proof-scripts-test: $1" >&2; exit 1; }

#  1. partitions-check, on a small tree.
mkdir -p "$T/tree/scripts" "$T/tree/src"
cp "$ROOT/scripts/check.sh" "$T/tree/scripts/check.sh"
printf 'package P is\n   procedure S;\nend P;\n' > "$T/tree/src/p.ads"
printf 'package body P is\n   procedure S is separate;\nend P;\n' > "$T/tree/src/p.adb"
printf -- '--  A subunit.\n\nseparate (P)\nprocedure S is\nbegin\n   null;\nend S;\n' > "$T/tree/src/p-s.adb"
printf 'generic\npackage G is\nend G;\n' > "$T/tree/src/g.ads"
printf -- '--  A library subprogram given as a body alone.\nprocedure Lone is\nbegin\n   null;\nend Lone;\n' > "$T/tree/src/lone.adb"
printf 'one p\n' > "$T/tree/scripts/prove-partitions.txt"
out="$(cd "$T/tree" && scripts/check.sh partitions-check 2>&1)" \
   && fail "partitions-check passed with lone.adb in no partition"
grep -q '^< lone$' <<< "$out" \
   || fail "partitions-check did not name lone as missing: $out"
grep -q -E 'p-s|< g$' <<< "$out" \
   && fail "partitions-check required a subunit or a generic: $out"
printf 'one p lone\n' > "$T/tree/scripts/prove-partitions.txt"
out="$(cd "$T/tree" && scripts/check.sh partitions-check 2>&1)" \
   || fail "partitions-check refused a complete list: $out"

#  2 and 3. remote-check.sh --digest on a clone of this repository whose
#  history is cut to one root commit R, its tree that of HEAD with this
#  tree's scripts, with a
#  stand-in for gh that says which commits have the status prove.
git clone -q --shared "$ROOT" "$T/repo" 2> /dev/null || fail "cannot clone"
g() { git -C "$T/repo" -c user.name=t -c user.email=t@t -c commit.gpgsign=false "$@"; }
g config core.hooksPath /dev/null
#  The scripts under test are this tree's: remote-check.sh works from
#  the repository it lives in.
cp "$ROOT/scripts/remote-check.sh" "$ROOT/scripts/check.sh" "$T/repo/scripts/"
g add scripts/remote-check.sh scripts/check.sh
R="$(g commit-tree -m root "$(g write-tree)")"
g checkout -q -f --detach "$R" || fail "cannot check out the root"
mkdir -p "$T/bin"
#  The stand-in: the combined status of the commit in $PROVED gives the
#  status prove success; its list of statuses, as if prove were on a
#  later page, gives nothing.
cat > "$T/bin/gh" <<'EOF'
#!/bin/bash
case "$*" in
   "repo view"*) echo test/repo ;;
   *"/commits/$PROVED/status "*) echo success ;;
   *) echo "" ;;
esac
EOF
chmod +x "$T/bin/gh"
digest() {  # commit
   (cd "$T/repo" && PATH="$T/bin:$PATH" PROVED="$R" \
      bash scripts/remote-check.sh --digest "$1" 2>&1)
}

#  A change to Markdown only: the SPARK proof of R is reused, found
#  through the combined status.
printf '\nA line.\n' >> "$T/repo/README.md"
g commit -q -a -m text
C="$(g rev-parse HEAD)"
out="$(digest "$C")"
grep -q "^SPARK: inputs [0-9a-f]* proved at $R: reused" <<< "$out" \
   || fail "a Markdown change did not reuse the proof of its parent: $out"

#  A change to partition_flags only: the SPARK digest changes.
g checkout -q "$R"
sed -i.bak 's/^partition_flags=(-j0 /partition_flags=(-j1 /' "$T/repo/scripts/check.sh"
rm -f "$T/repo/scripts/check.sh.bak"
grep -q '^partition_flags=(-j1 ' "$T/repo/scripts/check.sh" \
   || fail "the test could not change partition_flags"
g commit -q -a -m flags
F="$(g rev-parse HEAD)"
out="$(digest "$F")"
grep -q '^SPARK: no proved ancestor' <<< "$out" \
   || fail "a change to partition_flags reused the proof: $out"

echo "proof-scripts-test: 3 rules, all as expected"
