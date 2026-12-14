#!/bin/bash
#  The tests of three rules of the proof's scripts (#233), on temporary
#  trees. Run by the lint step of make check; needs only git, and runs
#  remote-check.sh --digest with a stand-in for gh, so no network.
#  - partitions-check: a body with no spec that is not a subunit is a
#    unit, and must be in a partition; a separate body is not one, with
#    or without a context clause before it, its header on one line or
#    two; a generic spec is not one.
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
printf 'package Q is\n   procedure S;\nend Q;\n' > "$T/tree/src/q.ads"
printf 'package body Q is\n   procedure S is separate;\nend Q;\n' > "$T/tree/src/q.adb"
printf -- '--  A subunit with a context clause.\nwith Ada.Text_IO;\nuse Ada.Text_IO;\n\nSEPARATE (Q)\nprocedure S is\nbegin\n   Put_Line ("s");\nend S;\n' > "$T/tree/src/q-s.adb"
printf -- '--  A library subprogram given as a body alone.\nprocedure Lone is\nbegin\n   null;\nend Lone;\n' > "$T/tree/src/lone.adb"
printf 'package R is\n   procedure S;\nend R;\n' > "$T/tree/src/r.ads"
printf 'package body R is\n   procedure S is separate;\nend R;\n' > "$T/tree/src/r.adb"
printf -- 'separate\n   --  The parent on the next line.\n   (R)\nprocedure S is\nbegin\n   null;\nend S;\n' > "$T/tree/src/r-s.adb"
printf 'one p q r\n' > "$T/tree/scripts/prove-partitions.txt"
out="$(cd "$T/tree" && scripts/check.sh partitions-check 2>&1)" \
   && fail "partitions-check passed with lone.adb in no partition"
grep -q '^< lone$' <<< "$out" \
   || fail "partitions-check did not name lone as missing: $out"
grep -q -E 'p-s|q-s|r-s|< g$' <<< "$out" \
   && fail "partitions-check required a subunit or a generic: $out"
printf 'one p q r lone\n' > "$T/tree/scripts/prove-partitions.txt"
out="$(cd "$T/tree" && scripts/check.sh partitions-check 2>&1)" \
   || fail "partitions-check refused a complete list: $out"

#  2 and 3. remote-check.sh --digest on a small repository made here (the
#  tree this test runs in need not be a git clone: the tree runs of the
#  proving machine copy it without .git): this tree's project file,
#  alire.toml, Makefile and scripts, one unit under src/, one root
#  commit R, and a stand-in for gh that says which commits have the
#  status prove.
mkdir -p "$T/repo/scripts" "$T/repo/src"
cp longfellow_spark.gpr alire.toml Makefile README.md "$T/repo/"
cp scripts/check.sh scripts/remote-check.sh scripts/prove-partitions.txt "$T/repo/scripts/"
printf 'package P is\nend P;\n' > "$T/repo/src/p.ads"
g() { git -C "$T/repo" -c user.name=t -c user.email=t@t -c commit.gpgsign=false "$@"; }
g init -q || fail "cannot make the test repository"
g config core.hooksPath /dev/null
{ g add -A && g commit -q -m root; } || fail "cannot commit the test repository"
R="$(g rev-parse HEAD)"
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
