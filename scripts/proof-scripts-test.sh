#!/bin/bash
#  The tests of eleven rules of the proof's scripts (#233, #239, #262,
#  #264, #261, #276, #280, #285, #286), on
#  temporary trees. Run by the lint step of make check; needs only git,
#  and runs remote-check.sh with stand-ins for gh and gcloud, so no
#  network.
#  - partitions-check: a body with no spec that is not a subunit is a
#    unit, and must be in a partition; a separate body is not one, with
#    or without a context clause before it, its header on one line or
#    two; a generic spec is not one.
#  - The proof inputs (ADR 0088) count the assignments of the arrays of
#    flags that a gnatprove line expands: a change to partition_flags
#    changes the SPARK digest, so no ancestor's proof is reused. They
#    count the steps of the proof too (#238): a change to the function
#    that runs the proof, or to the order of the steps of all, is not
#    reused; a change to another function of check.sh still is.
#  - The walk for a proved ancestor reads the latest state of the status
#    `prove` from the combined status of a commit, not from the first
#    page of its list of statuses.
#  - The status of a commit run that ended (remote-check-result.sh):
#    success only with its log read and a known kind; a missing or
#    unknown .targets, or a log not read, is an error.
#  - scripts/tool-versions.sh starts with its header and ends with
#    status 0 when a tool is missing.
#  - An expired gcloud session ends remote-check.sh with status 3 before
#    the launch and 4 while waiting for a run, naming gcloud auth login,
#    and posts no status; a token service that cannot be reached is
#    retried.
#  - A tree run keeps its own proof results, out of the next run's
#    reach, and the collector fetches them; a run that only builds keeps
#    none of an earlier run's. --tree does not start while the latest
#    tree run was not collected, or its results could not be fetched,
#    and does once it is (#264).
#    A run that starts while the collector reads its state is collected,
#    not taken for lost (#286).
#  - The check of the free space (#276): a run starts only with the
#    threshold free, read after the cleaning of the proof session when
#    the run proves; its log gives the free space at the start, the
#    least free space and the peak of /tmp, and names a run that used
#    more than 40,000 MB; a refused commit run posts error, not failure.
#  - prove-alone (#261) cleans the session before its proof and gives
#    gnatprove the flags prove-partition gives it; its log names the
#    subprogram, the sources and "session cleaned", and lists the
#    checks not proved.
#  - The step test (#280) gives each harness's time, slowest first, and
#    a harness killed by a signal fails with its status and the shell's
#    message in its log, its time still given; the times have a decimal
#    point under a locale whose mark is a comma.
#  - A host that is always on (#285), of kind ssh in the local
#    configuration: a tree run and a commit run complete with no call
#    of gcloud and no poweroff, and the status names the host by its
#    label only; a configuration that is incomplete, has an unknown kind
#    or key, a host with a colon (an IPv6 address, which rsync's
#    destination cannot hold), or a label with a domain or of more than
#    12 characters, is
#    refused, and the longest descriptions with a label of 12 fit.

set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
ROOT="$PWD"
T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT
#  No local configuration of the proving host (#285) is read: the tests
#  name their own, or none, and never reach a real machine.
export REMOTE_CHECK_CONFIG="$T/no-config"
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
cp scripts/check.sh scripts/remote-check.sh scripts/remote-check-result.sh scripts/space-guard.sh scripts/prove-partitions.txt "$T/repo/scripts/"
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

#  The steps of the proof (#238), each a commit on R: one changes the
#  function that runs the proof, one the order of the steps of all,
#  both without a gnatprove line; one changes another function.
step_commit() {  # message, sed expression, line the change leaves
   g checkout -q "$R"
   sed -i.bak "$2" "$T/repo/scripts/check.sh"
   rm -f "$T/repo/scripts/check.sh.bak"
   grep -q -x -- "$3" "$T/repo/scripts/check.sh" || fail "the test could not make the change: $1"
   g commit -q -a -m "$1"
   g rev-parse HEAD
}
S="$(step_commit prove-function '/^do_prove() {$/a\
   echo "the proof starts"' '   echo "the proof starts"')"
out="$(digest "$S")"
grep -q '^SPARK: no proved ancestor' <<< "$out" \
   || fail "a change to do_prove reused the proof: $out"
S="$(step_commit order '/^   all)$/,/^      ;;$/{/^      do_audit$/d;}' '      do_prove')"
grep -q -x '      do_audit' <(sed -n '/^   all)$/,/^      ;;$/p' "$T/repo/scripts/check.sh") \
   && fail "the test did not take the audit out of all"
out="$(digest "$S")"
grep -q '^SPARK: no proved ancestor' <<< "$out" \
   || fail "a change to the steps of all reused the proof: $out"
S="$(step_commit other-function '/^do_test() {$/a\
   echo "the tests start"' '   echo "the tests start"')"
out="$(digest "$S")"
grep -q "^SPARK: inputs [0-9a-f]* proved at $R: reused" <<< "$out" \
   || fail "a change to do_test did not reuse the proof: $out"

#  The Makefile's rules, each a commit on R: a recipe line of check
#  after a blank line, which make still runs; a second rule of check
#  that adds a prerequisite; a rule that names check after another
#  target; a conditional. None reuses the proof.
make_commit() {  # message, awk program that rewrites the Makefile
   g checkout -q "$R"
   awk "$2" "$T/repo/Makefile" > "$T/Makefile.new"
   cmp -s "$T/Makefile.new" "$T/repo/Makefile" && fail "the test could not change the Makefile: $1"
   mv "$T/Makefile.new" "$T/repo/Makefile"
   g commit -q -a -m "$1"
   g rev-parse HEAD
}
S="$(make_commit after-blank '{ print } $0 == "\tscripts/check.sh all" { print ""; print "\tfalse" }')"
out="$(digest "$S")"
grep -q '^SPARK: no proved ancestor' <<< "$out" \
   || fail "a recipe line of check after a blank line reused the proof: $out"
S="$(make_commit prerequisite '{ print } END { print ""; print "check: extra"; print "extra:"; print "\tfalse" }')"
out="$(digest "$S")"
grep -q '^SPARK: no proved ancestor' <<< "$out" \
   || fail "a prerequisite added to check reused the proof: $out"
S="$(make_commit override '{ print } END { print "other check: ; @true" }')"
out="$(digest "$S")"
grep -q '^SPARK: no proved ancestor' <<< "$out" \
   || fail "a rule of check later in a target list reused the proof: $out"
S="$(make_commit conditional '$0 == "check:" { print "ifeq (yes,yes)" } { print } $0 == "\tscripts/check.sh all" { print "endif" }')"
out="$(digest "$S")"
grep -q '^SPARK: the inputs cannot be listed: the SPARK proof would run' <<< "$out" \
   || fail "a conditional in the Makefile reused the proof: $out"

#  4. The status a commit run's result gets (describe_result, #239):
#  success only with the log read and a known kind.
# shellcheck source=scripts/remote-check-result.sh
. "$ROOT/scripts/remote-check-result.sh"
expect() {  # state, description pattern, then describe_result's arguments
   local state="$1" pattern="$2"; shift 2
   describe_result "$@"
   if [ "$RESULT_STATE" != "$state" ] || ! grep -q -- "$pattern" <<< "$RESULT_DESC"; then
      fail "describe_result $*: $RESULT_STATE, $RESULT_DESC (expected $state, $pattern)"
   fi
   [ "${#RESULT_DESC}" -le 140 ] || fail "describe_result $*: a description of ${#RESULT_DESC} characters"
}
H=0123456789abcdef0123456789abcdef01234567
G=fedcba9876543210fedcba9876543210fedcba98
expect success '^make check passed on vm in 600 min$' 0 600 check yes prove vm
expect success "^SPARK 01234567 as fedcba9, Lean fedcba98 as 0123456, proved" 0 25 "check-reuse $G $H $H $G" yes lint vm
expect success "^proof inputs 0123456789ab as fedcba9, proved" 0 25 "check-reuse $G $H" yes lint vm
expect success "^SPARK 0123456789ab as fedcba9, proved; lean" 0 30 "check-reuse-spark $G $H" yes lint vm
expect success "^Lean 0123456789ab as fedcba9, proved; SPARK proof" 0 600 "check-reuse-lean $G $H" yes lint vm
expect failure '^make check failed in step test on vm after 40 min$' 2 40 check yes test vm
expect error 'missing' 0 600 none yes prove vm
expect error 'missing' 0 600 "" yes prove vm
expect error 'unknown (check-all)' 0 600 check-all yes prove vm
expect error 'without its proved commit' 0 25 check-reuse-spark yes lint vm
expect error 'log was not read' 0 600 check no "" vm
expect error 'log was not read' 2 600 check no "" vm
expect error '^make check did not start on vm: too little free space' 75 0 check yes space vm
expect failure '^make check failed in step prove on vm' 75 3 check yes prove vm
expect error '^make check-reuse-spark did not start on prove-runner: too little free space' 75 0 "check-reuse-spark $G $H" yes space prove-runner
expect error '^make check-reuse-lean did not start on prove-runner: too little free space' 75 0 "check-reuse-lean $G $H" yes space prove-runner
expect error '^make check-reuse did not start on prove-runner: too little free space' 75 0 "check-reuse $G $H $H $G" yes space prove-runner
#  The longest descriptions, with a label of the most characters a host
#  of kind ssh may have (#285), still fit.
expect success "^SPARK 01234567 as fedcba9, Lean fedcba98 as 0123456, proved" 0 999 "check-reuse $G $H $H $G" yes lint abcdefghijkl
expect error '^make check-reuse did not start on abcdefghijkl: too little free space' 75 0 "check-reuse $G $H $H $G" yes space abcdefghijkl
expect failure '^make check failed in step vectors on abcdefghijkl after 9999 min$' 2 9999 check yes vectors abcdefghijkl

#  5. The tools' versions at the start of a run's log: a header first,
#  status 0 with no tool on the path.
out="$(PATH=/nonexistent /bin/bash scripts/tool-versions.sh)" \
   || fail "tool-versions.sh failed with no tool on the path"
[ "$(head -1 <<< "$out")" = "=== versions: the tools of this run ===" ] \
   || fail "tool-versions.sh does not start with its header: $out"
grep -q '^alr: not found$' <<< "$out" || fail "tool-versions.sh does not name a missing tool: $out"

#  6. gcloud's session expired. The stand-in for gcloud answers as an
#  expired session does, for every command or for the description of
#  the machine only; with "transient", its first description fails as a
#  token service out of reach does, which also asks for gcloud auth
#  login, and the next ones as an expired session. The one for gh
#  records what it is asked.
cat > "$T/bin/gcloud" <<EOF
#!/bin/bash
case "\$*" in
   *os-login*) if [ "\$EXPIRED" = all ]; then :; else echo user; exit 0; fi ;;
esac
echo "\$*" >> "$T/gcloud-calls"
if [ "\$EXPIRED" = transient ] && [ "\$(wc -l < "$T/gcloud-calls")" -eq 1 ]; then
   echo "ERROR: (gcloud) There was a problem refreshing your current auth tokens: HTTPSConnectionPool(host='oauth2.googleapis.com', port=443): Max retries exceeded with url: /token" >&2
else
   echo "ERROR: (gcloud) There was a problem refreshing your current auth tokens: Reauthentication failed. cannot prompt during non-interactive execution." >&2
fi
echo "Please run:" >&2
echo "  \\\$ gcloud auth login" >&2
exit 1
EOF
cat > "$T/bin/gh" <<EOF
#!/bin/bash
echo "\$*" >> "$T/gh-calls"
echo test/repo
EOF
chmod +x "$T/bin/gcloud" "$T/bin/gh"
expired() {  # all|describe, arguments of remote-check.sh
   local which="$1"
   shift
   rm -f "$T/gh-calls" "$T/gcloud-calls"
   out="$(cd "$T/repo" && PATH="$T/bin:$PATH" EXPIRED="$which" REMOTE_CHECK_POLL=1 \
             bash scripts/remote-check.sh "$@" 2>&1)"
   status=$?
}
expired all --full "$R"
[ "$status" -eq 3 ] || fail "a session expired at the start: status $status, $out"
grep -q "gcloud's session has expired; nothing was started: run gcloud auth login" <<< "$out" \
   || fail "a session expired at the start: $out"
! grep -q statuses "$T/gh-calls" 2> /dev/null || fail "a status was posted with the session expired: $(cat "$T/gh-calls")"
expired describe --collect "$R"
[ "$status" -eq 4 ] || fail "a session expired while waiting: status $status, $out"
grep -q "the run goes on on prove-runner: run gcloud auth login, then scripts/remote-check.sh --collect ${R:0:12}" <<< "$out" \
   || fail "a session expired while waiting: $out"
#  Expired before the collector's first call of gcloud: still a run not
#  collected, for both collectors.
expired all --collect "$R"
[ "$status" -eq 4 ] || fail "--collect with a session already expired: status $status, $out"
grep -q "before the run was collected; .*--collect $R" <<< "$out" \
   || fail "--collect with a session already expired: $out"
expired all --tree-collect run-1
[ "$status" -eq 4 ] || fail "--tree-collect with a session already expired: status $status, $out"
grep -q "then scripts/remote-check.sh --tree-collect run-1" <<< "$out" \
   || fail "--tree-collect with a session already expired: $out"
! grep -q statuses "$T/gh-calls" 2> /dev/null || fail "a status was posted with the session expired: $(cat "$T/gh-calls")"
expired transient --collect "$R"
[ "$status" -eq 4 ] || fail "a token service out of reach: status $status, $out"
[ "$(grep -c 'instances describe' "$T/gcloud-calls")" -eq 2 ] \
   || fail "a token service out of reach was not retried: $(cat "$T/gcloud-calls")"

#  7. The tree runs' results and the run not collected. The machine is a
#  directory, $T/vm: the stand-in for ssh runs the remote command there
#  with bash, the one for rsync copies the tree into it, and make writes
#  proof results when its targets prove something.
mkdir -p "$T/vm/runs"
cat > "$T/bin/gcloud" <<'EOF'
#!/bin/bash
case "$*" in
   *os-login*) echo user ;;
   *describe*) echo RUNNING ;;
esac
exit 0
EOF
cat > "$T/bin/ssh" <<EOF
#!/bin/bash
cmd="\${*: -1}"
case "\$cmd" in
   *"tar czf"*) if [ -e "$T/tar-fails" ]; then exit 255; fi ;;
   *"echo cleared"*) if [ -e "$T/clear-fails" ]; then exit 255; fi ;;
esac
cd "$T/vm" && HOME="$T/vm" bash -c "\$cmd"
EOF
cat > "$T/bin/rsync" <<EOF
#!/bin/bash
mkdir -p "$T/vm/remote-check" && tar cf - --exclude .git . | tar xf - -C "$T/vm/remote-check"
EOF
printf '#!/bin/bash\nexit 0\n' > "$T/bin/flock"
#  cp fails on the copy of a run's results when $T/cp-fails exists.
cat > "$T/bin/cp" <<EOF
#!/bin/bash
case "\$*" in
   *.gnatprove/) if [ -e "$T/cp-fails" ]; then exit 1; fi ;;
esac
exec /bin/cp "\$@"
EOF
printf '#!/bin/bash\n"$@"\n' > "$T/bin/setsid"
cat > "$T/bin/make" <<'EOF'
#!/bin/bash
case "$*" in
   *prove*) mkdir -p obj/development/gnatprove
            echo "{}" > obj/development/gnatprove/unit.spark
            echo summary > obj/development/gnatprove/gnatprove.out ;;
esac
exit 0
EOF
#  The machine's disk: df gives the free space in $T/free, then, if
#  $T/free-next exists, the next calls give that; du gives /tmp the size
#  in $T/tmp-size. alr records its calls.
cat > "$T/bin/df" <<EOF
#!/bin/bash
echo Avail
cat "$T/free"
if [ -e "$T/free-next" ]; then mv "$T/free-next" "$T/free"; fi
EOF
cat > "$T/bin/du" <<EOF
#!/bin/bash
printf '%s\t/tmp\n' "\$(cat "$T/tmp-size" 2> /dev/null || echo 1)"
EOF
cat > "$T/bin/alr" <<EOF
#!/bin/bash
echo "\$*" >> "$T/alr-calls"
EOF
echo 50000 > "$T/free"
chmod +x "$T/bin/gcloud" "$T/bin/ssh" "$T/bin/rsync" "$T/bin/flock" "$T/bin/setsid" "$T/bin/make" "$T/bin/cp" "$T/bin/df" "$T/bin/du" "$T/bin/alr"
touch "$T/repo/.gitignore"
tree() {  # arguments of remote-check.sh
   out="$(cd "$T/repo" && PATH="$T/bin:$PATH" REMOTE_CHECK_KEEP=1 REMOTE_CHECK_POLL=1 \
             bash scripts/remote-check.sh "$@" 2>&1)"
   status=$?
}
tree --tree prove-partition
[ "$status" -eq 0 ] || fail "a tree run that proves: status $status, $out"
run1="$(cat "$T/vm/runs/tree.last")"
[ -e "$T/vm/runs/$run1.gnatprove/unit.spark" ] && [ -e "$T/vm/runs/$run1.gnatprove/gnatprove.out" ] \
   || fail "a tree run's results were not kept: $(ls "$T/vm/runs")"
tar tzf "$T/repo/remote-check-results.tgz" 2> /dev/null | grep -q "^$run1.gnatprove/unit.spark$" \
   || fail "a tree run's results were not fetched: $out"
[ ! -e "$T/vm/runs/$run1.uncollected" ] || fail "a collected run kept its mark"
sleep 1
tree --tree build
[ "$status" -eq 0 ] || fail "a tree run that builds: status $status, $out"
run2="$(cat "$T/vm/runs/tree.last")"
[ "$run2" != "$run1" ] || fail "the second tree run has the first one's name"
[ ! -e "$T/vm/runs/$run2.gnatprove" ] && [ ! -e "$T/repo/remote-check-results.tgz" ] \
   || fail "a run that only builds kept an earlier run's results"
[ -e "$T/vm/runs/$run1.gnatprove/unit.spark" ] || fail "a later run removed an earlier run's results"
#  A run that ended without being collected: --tree refuses, naming it,
#  and starts again once --tree-collect has picked it up.
touch "$T/vm/runs/$run2.uncollected"
tree --tree build
[ "$status" -eq 2 ] || fail "a tree run after one not collected: status $status, $out"
grep -q "the tree run $run2 ended but was not collected; collect it first: scripts/remote-check.sh --tree-collect $run2" <<< "$out" \
   || fail "a tree run after one not collected: $out"
[ "$(cat "$T/vm/runs/tree.last")" = "$run2" ] || fail "a refused tree run was started"
tree --tree-collect "$run2"
[ "$status" -eq 0 ] && [ ! -e "$T/vm/runs/$run2.uncollected" ] || fail "--tree-collect did not clear the mark: $out"
#  Results kept but not fetched: the run is not collected, and the next
#  one does not start.
touch "$T/tar-fails"
tree --tree prove-partition
[ "$status" -eq 1 ] || fail "results not fetched: status $status, $out"
run3="$(cat "$T/vm/runs/tree.last")"
grep -q "could not fetch the proof results of $run3" <<< "$out" || fail "results not fetched: $out"
[ -e "$T/vm/runs/$run3.uncollected" ] && [ -e "$T/vm/runs/$run3.gnatprove/unit.spark" ] \
   || fail "results not fetched: the run was counted as collected"
tree --tree build
[ "$status" -eq 2 ] || fail "a tree run after results not fetched: status $status, $out"
rm "$T/tar-fails"
tree --tree-collect "$run3"
[ "$status" -eq 0 ] && [ ! -e "$T/vm/runs/$run3.uncollected" ] || fail "--tree-collect after results not fetched: $out"
#  Results the machine could not keep: not collected either.
touch "$T/cp-fails"
tree --tree prove-partition
[ "$status" -eq 1 ] || fail "results not kept: status $status, $out"
run4="$(cat "$T/vm/runs/tree.last")"
grep -q "the machine could not keep the proof results of $run4" <<< "$out" && [ -e "$T/vm/runs/$run4.uncollected" ] \
   || fail "results not kept: counted as collected: $out"
rm "$T/cp-fails" "$T/vm/runs/$run4.keep-failed" "$T/vm/runs/$run4.uncollected"
#  A mark that cannot be cleared: the collector says so and fails.
touch "$T/clear-fails"
tree --tree build
[ "$status" -eq 1 ] || fail "a mark not cleared: status $status, $out"
run5="$(cat "$T/vm/runs/tree.last")"
grep -q "its mark on prove-runner could not be cleared: scripts/remote-check.sh --tree-collect $run5" <<< "$out" \
   || fail "a mark not cleared: $out"
rm "$T/clear-fails"
tree --tree-collect "$run5"
[ "$status" -eq 0 ] || fail "--tree-collect after a mark not cleared: $out"
tree --tree build
[ "$status" -eq 0 ] || fail "a tree run after a collection: status $status, $out"
#  A run that starts while the collector reads its state (#286). The
#  stand-in for find, at its first call on the reservation, takes the
#  worker's first steps in their order: it writes ~/runs/tree.pid for a
#  live process, then removes the reservation. That process ends the
#  run two seconds later. The collector must see the run as running,
#  then collect it, never take it for lost.
starting=tree-20991231-000000-1
mkdir -p "$T/vm/runs/tree.reserved"
touch "$T/vm/runs/tree.reserved/$starting" "$T/race"
echo "$starting" > "$T/vm/runs/current"
echo build > "$T/vm/runs/$starting.targets"
real_find="$(command -v find)"
cat > "$T/bin/find" <<EOF
#!/bin/bash
if [ -e "$T/race" ] && [[ "\$*" == *tree.reserved* ]]; then
   rm -f "$T/race"
   ( sleep 2; echo "exit 0" > "$T/vm/runs/$starting.log"; touch "$T/vm/runs/$starting.uncollected"
     echo "0 1" > "$T/vm/runs/$starting.done"; rm -f "$T/vm/runs/current" "$T/vm/runs/tree.pid" ) > /dev/null 2>&1 &
   echo "\$! \$(cat /proc/sys/kernel/random/boot_id 2> /dev/null)" > "$T/vm/runs/tree.pid"
   rm -rf "$T/vm/runs/tree.reserved"
fi
exec "$real_find" "\$@"
EOF
chmod +x "$T/bin/find"
tree --tree-collect "$starting"
rm -f "$T/bin/find"
[ "$status" -eq 0 ] && [ ! -e "$T/race" ] || fail "a run collected while it starts: status $status, $out"

#  8. prove-alone, with a stand-in for alr that records its arguments:
#  the session cleaned first, then the proof with prove-partition's
#  flags, as prove-partition itself calls gnatprove on the same tree.
mkdir -p "$T/alone/scripts" "$T/alone/src" "$T/alone/bin"
cp "$ROOT/scripts/check.sh" "$T/alone/scripts/check.sh"
printf 'package P is\nend P;\n' > "$T/alone/src/p.ads"
printf 'one p\n' > "$T/alone/scripts/prove-partitions.txt"
printf 'tree tree-test, copied from commit %s\n' "$H" > "$T/alone/.tree-source"
cat > "$T/alone/bin/alr" <<'EOF'
#!/bin/bash
echo "$*" >> "$ALR_LOG"
case "$*" in
   *--clean*) exit 0 ;;
   *--limit-subp=*)
      printf ' info: precondition proved\n--> p.adb:4:7\n\n'
      printf ' medium: assertion might fail\n--> p.adb:5:22\n\n'
      exit 1 ;;
esac
mkdir -p obj/development/gnatprove
printf 'Summary of SPARK analysis\nmax steps used for successful proof: 1\nAnalyzed 1 unit\n' \
   > obj/development/gnatprove/gnatprove.out
EOF
chmod +x "$T/alone/bin/alr"
alone() {  # log file, then check.sh's arguments
   local log="$1"; shift
   (cd "$T/alone" && GIT_CEILING_DIRECTORIES="$T" PATH="$T/alone/bin:$PATH" ALR_LOG="$log" \
      scripts/check.sh "$@" 2>&1)
}
out="$(alone "$T/alr-alone.log" prove-alone p p.adb:3)" \
   && fail "prove-alone passed with a check not proved: $out"
part="$(alone "$T/alr-part.log" prove-partition one)" \
   || fail "prove-partition failed on the stand-in: $part"
proof="-n exec -- gnatprove -P longfellow_spark.gpr"
[ "$(sed -n 1p "$T/alr-alone.log")" = "$proof --clean" ] \
   || fail "prove-alone did not clean the session before its proof: $(cat "$T/alr-alone.log")"
[ "$(wc -l < "$T/alr-alone.log" | tr -d ' ')" = 2 ] \
   || fail "prove-alone did not run one cleaning and one proof: $(cat "$T/alr-alone.log")"
flags_alone="$(sed -n 2p "$T/alr-alone.log" | sed 's/ -u p --limit-subp=p\.adb:3$//')"
flags_part="$(sed -n 2p "$T/alr-part.log" | sed 's/ -u p\.ads$//')"
[ "$flags_alone" != "$(sed -n 2p "$T/alr-alone.log")" ] \
   || fail "prove-alone did not prove the unit and subprogram given: $(cat "$T/alr-alone.log")"
[ "$flags_alone" = "$flags_part" ] && [ "${flags_alone#"$proof "}" != "$flags_alone" ] \
   || fail "prove-alone's flags ($flags_alone) are not prove-partition's ($flags_part)"
for line in 'prove-alone: subprogram p.adb:3, unit p' \
            "prove-alone: sources: tree tree-test, copied from commit $H" \
            'prove-alone: session cleaned' 'p.adb:5:22: medium: assertion might fail' \
            "prove-alone: 1 checks proved; gnatprove's exit status 1; development result, not a proof that counts"; do
   grep -q -x -F -- "$line" <<< "$out" || fail "prove-alone's log lacks \"$line\": $out"
done
grep -q 'p.adb:4:7: ' <<< "$out" && fail "prove-alone listed a proved check as not proved: $out"


#  9. The check of the free space (#276), first alone: a run that proves
#  has its session cleaned before the free space is read; the sampler
#  keeps the least free space and the peak of /tmp; a run that used more
#  than 40,000 MB is named; below the threshold the run does not start.
guard() {  # arguments of space-guard.sh
   out="$(cd "$T/vm" && PATH="$T/bin:$PATH" bash "$ROOT/scripts/space-guard.sh" "$@" 2>&1)"
   status=$?
}
rm -f "$T/alr-calls"
echo 50000 > "$T/free"; echo 9000 > "$T/free-next"; echo 20000 > "$T/tmp-size"
sleep 60 & watch=$!
guard start 50000 "$T/space" "$watch" prove-partition PARTITION=one
[ "$status" -eq 0 ] || fail "the guard refused a run with the threshold free: $out"
grep -q -- '--clean' "$T/alr-calls" 2> /dev/null || fail "the guard did not clean the session of a run that proves"
for line in "space: the proof session cleaned first, as the run's proof does" \
            'space: free at the start: 50000 MB (threshold 50000 MB)'; do
   grep -q -x -F -- "$line" <<< "$out" || fail "the guard's start lacks \"$line\": $out"
done
for _ in $(seq 1 100); do
   read -r _ least _ < "$T/space" && [ "$least" = 9000 ] && break
   sleep 0.1
done
guard end "$T/space"
kill "$watch" 2> /dev/null
for line in 'space: free at the start: 50000 MB' 'space: least free: 9000 MB' 'space: peak of /tmp: 20000 MB' \
            'space: most used above the start: 41000 MB' \
            'space: more than 40000 MB used above the start: to be reported to the maintainer, with a proposal for a new threshold'; do
   grep -q -x -F -- "$line" <<< "$out" || fail "the guard's end lacks \"$line\": $out"
done
grep -q '^=== ' <<< "$out" && fail "the guard's end has a header, which the collector would take for the failed step: $out"
[ ! -e "$T/space" ] && [ ! -e "$T/space.pid" ] || fail "the guard's end left its record"
rm -f "$T/alr-calls"
echo 49999 > "$T/free"
guard start 50000 "$T/space" $$ build
[ "$status" -eq 75 ] || fail "the guard did not refuse a run below the threshold: status $status, $out"
grep -q -x -F 'space: 49999 MB free, below the threshold of 50000 MB: the run does not start; free the disk (docs/process.md)' <<< "$out" \
   || fail "the guard's refusal: $out"
[ ! -e "$T/alr-calls" ] || fail "the guard cleaned the session of a run that does not prove"
[ ! -e "$T/space" ] || fail "a refused run started the sampler"
#  Then through remote-check.sh: a tree run below the threshold does not
#  start and is collected; one above it carries the lines in its log and
#  on the terminal.
echo 1000 > "$T/free"; echo 1 > "$T/tmp-size"
tree --tree prove-partition
[ "$status" -eq 1 ] || fail "a tree run below the threshold: status $status, $out"
grep -q 'make prove-partition did not start: too little free space on prove-runner' <<< "$out" \
   || fail "a tree run below the threshold: $out"
grep -q -x 'space: free at the start: 1000 MB (threshold 50000 MB)' "$T/repo/remote-check.log" \
   || fail "the log of a refused tree run: $(cat "$T/repo/remote-check.log")"
run6="$(cat "$T/vm/runs/tree.last")"
[ ! -e "$T/vm/runs/$run6.uncollected" ] || fail "a refused tree run was not counted as collected"
echo 50000 > "$T/free"
tree --tree prove-partition
[ "$status" -eq 0 ] || fail "a tree run above the threshold: status $status, $out"
grep -q '^remote-check: space: least free: 50000 MB$' <<< "$out" || fail "a tree run's space on the terminal: $out"
#  A commit run, from the VM's own clone: the guard runs before make
#  check and a refusal posts error. The stand-in for gcloud takes a
#  second to describe the machine, as gcloud does, so that the run has
#  ended or written its pid when the collector first looks: the test
#  does not depend on reading the boot's identifier under /proc.
git clone -q "$T/repo" "$T/vm/longfellow-spark"
git -C "$T/vm/longfellow-spark" config advice.detachedHead false
cat > "$T/bin/gcloud" <<'EOF'
#!/bin/bash
case "$*" in
   *os-login*) echo user ;;
   *describe*) sleep 1; echo RUNNING ;;
esac
exit 0
EOF
commit_run() {
   rm -f "$T/gh-calls"
   out="$(cd "$T/repo" && PATH="$T/bin:$PATH" REMOTE_CHECK_KEEP=1 REMOTE_CHECK_POLL=1 \
             bash scripts/remote-check.sh --full "$R" 2>&1)"
   status=$?
}
commit_run
[ "$status" -eq 0 ] || fail "a commit run above the threshold: status $status, $out"
grep -q '^remote-check: space: free at the start: 50000 MB (threshold 50000 MB)$' <<< "$out" \
   || fail "a commit run's space on the terminal: $out"
grep -q 'state=success' "$T/gh-calls" || fail "a commit run above the threshold did not post success: $(cat "$T/gh-calls")"
echo 1000 > "$T/free"
commit_run
[ "$status" -eq 1 ] || fail "a commit run below the threshold: status $status, $out"
grep -q 'state=error.*too little free space' "$T/gh-calls" \
   || fail "a commit run below the threshold did not post error: $(cat "$T/gh-calls")"
echo 50000 > "$T/free"
#  Each launch sends the guard under a name of its own, which another
#  launch cannot overwrite while the run reads it, and the run removes
#  it when it ends.
compgen -G "$T/vm/runs/space-guard*" > /dev/null && fail "a run left its copy of the guard: $(ls "$T/vm/runs")"
grep -q 'cat > ~/runs/space-guard.sh' "$T/repo/scripts/remote-check.sh" && fail "the guard is sent under a name shared by every launch"
grep -c 'GUARD="space-guard-\$' "$T/repo/scripts/remote-check.sh" | grep -q '^2$' || fail "the commit and tree launches do not each name their own guard"

#  10. The step test (#280), with stand-ins for alr and for the
#  harnesses: each prints a line, and catalogue_kat kills itself.
mkdir -p "$T/harness/scripts" "$T/harness/tests/bin" "$T/harness/bin"
cp "$ROOT/scripts/check.sh" "$T/harness/scripts/check.sh"
printf '#!/bin/bash\nexit 0\n' > "$T/harness/bin/alr"
names="$(sed -n 's/^   local harnesses="\(.*\)"$/\1/p' "$ROOT/scripts/check.sh")"
[ -n "$names" ] || fail "the test could not read the list of harnesses"
for h in $names; do
   printf '#!/bin/bash\necho "%s ran"\n' "$h" > "$T/harness/tests/bin/$h"
done
printf '#!/bin/bash\necho "catalogue_kat started"\nkill -9 $$\n' > "$T/harness/tests/bin/catalogue_kat"
chmod +x "$T/harness/bin/alr" "$T/harness/tests/bin/"*
#  Under a locale whose decimal mark is a comma, if the system has one,
#  as the user's may be: the times are still written with a point.
comma=""
for l in de_DE.UTF-8 de_DE.utf8 it_IT.UTF-8 it_IT.utf8 fr_FR.UTF-8 fr_FR.utf8; do
   if [ "$(LC_ALL=$l awk 'BEGIN { printf "%.1f", 1.5 }' 2> /dev/null)" = "1,5" ]; then comma="$l"; break; fi
done
out="$(cd "$T/harness" && GIT_CEILING_DIRECTORIES="$T" PATH="$T/harness/bin:$PATH" env ${comma:+LC_ALL=$comma} scripts/check.sh test 2>&1)" \
   && fail "the step test passed with a harness killed${comma:+ (locale $comma)}: $out"
grep -q -x 'test: catalogue_kat failed (exit status 137)' <<< "$out" \
   || fail "a killed harness did not fail with its status: $out"
grep -q 'Killed' <<< "$out" || fail "the shell's message on the killed harness is not shown: $out"
grep -q -x 'catalogue_kat started' <<< "$out" || fail "the killed harness's log is not shown: $out"
grep -q -x 'gf2_128_kat ran' <<< "$out" || fail "a harness's log is not shown: $out"
times="$(sed -n '/^=== test: the time of each harness, slowest first ===$/,$p' <<< "$out" | tail -n +2)"
for h in $names; do
   grep -q -E "^ *[0-9]+\.[0-9] s on the clock, +[0-9]+\.[0-9] s of processor time  $h\$" <<< "$times" \
      || fail "the time of $h is not given: $times"
done
[ "$(grep -c 's on the clock' <<< "$times")" -eq "$(wc -w <<< "$names")" ] \
   || fail "the times are not one line per harness: $times"
sort -rn -c <<< "$times" 2> /dev/null || fail "the times are not slowest first: $times"

#  11. A host that is always on (#285), named in a local configuration:
#  kind ssh. The stand-in for gcloud records every call, and none may
#  come; the machine is still $T/vm, with REMOTE_CHECK_KEEP unset, and
#  the run must not arm a poweroff. The status names the host by its
#  label, never by its address. A configuration that is not complete,
#  or whose label is a host name with its domain, is refused.
cat > "$T/bin/gcloud" <<EOF
#!/bin/bash
echo "\$*" >> "$T/gcloud-calls"
exit 1
EOF
#  sudo records its calls: the machine is this one.
cat > "$T/bin/sudo" <<EOF
#!/bin/bash
echo "\$*" >> "$T/sudo-calls"
EOF
chmod +x "$T/bin/gcloud" "$T/bin/sudo"
printf 'kind=ssh\n# the host\nhost=host.example.invalid\nuser=prover\nkey=~/.ssh/test-key\nlabel=test-host\n' > "$T/always-on.conf"
rm -f "$T/gcloud-calls" "$T/vm/runs/off.pid"
always_on() {  # arguments of remote-check.sh
   rm -f "$T/gh-calls"
   out="$(cd "$T/repo" && PATH="$T/bin:$PATH" REMOTE_CHECK_CONFIG="$T/always-on.conf" REMOTE_CHECK_POLL=1 \
             bash scripts/remote-check.sh "$@" 2>&1)"
   status=$?
}
always_on --tree build
[ "$status" -eq 0 ] || fail "a tree run on a host that is always on: status $status, $out"
grep -q 'make build on test-host, detached' <<< "$out" || fail "a tree run on a host that is always on: $out"
always_on --full "$R"
[ "$status" -eq 0 ] || fail "a commit run on a host that is always on: status $status, $out"
grep -q 'state=success.*on test-host' "$T/gh-calls" || fail "a commit run on a host that is always on: $(cat "$T/gh-calls")"
grep -q 'example' "$T/gh-calls" && fail "a status named the host's address: $(cat "$T/gh-calls")"
[ ! -e "$T/gcloud-calls" ] || fail "a host that is always on called gcloud: $(cat "$T/gcloud-calls")"
if [ -e "$T/vm/runs/off.pid" ]; then
   kill "$(cat "$T/vm/runs/off.pid")" 2> /dev/null
   fail "a run on a host that is always on armed a poweroff"
fi
printf 'kind=ssh\nhost=host.example.invalid\nuser=prover\nkey=k\n' > "$T/always-on.conf"
always_on --tree build
[ "$status" -eq 2 ] && grep -q 'needs host, user, key and label' <<< "$out" || fail "a configuration without a label: status $status, $out"
printf 'kind=ssh\nhost=host.example.invalid\nuser=prover\nkey=k\nlabel=host.example.invalid\n' > "$T/always-on.conf"
always_on --tree build
[ "$status" -eq 2 ] && grep -q 'letters, digits and hyphens' <<< "$out" || fail "a label with a domain: status $status, $out"
printf 'kind=ssh\nhost=h\nuser=prover\nkey=k\nlabel=abcdefghijklm\n' > "$T/always-on.conf"
always_on --tree build
[ "$status" -eq 2 ] && grep -q '12 characters at most' <<< "$out" || fail "a label of 13 characters: status $status, $out"
printf 'kind=ssh\nhost=2001:db8::1\nuser=prover\nkey=k\nlabel=test-host\n' > "$T/always-on.conf"
always_on --tree build
[ "$status" -eq 2 ] && grep -q 'may not contain a colon' <<< "$out" || fail "a host with a colon: status $status, $out"
printf 'kind=other\n' > "$T/always-on.conf"
always_on --tree build
[ "$status" -eq 2 ] && grep -q 'unknown kind of host' <<< "$out" || fail "an unknown kind of host: status $status, $out"
printf 'kind=ssh\nport=22\n' > "$T/always-on.conf"
always_on --tree build
[ "$status" -eq 2 ] && grep -q 'unknown key: port' <<< "$out" || fail "an unknown key: status $status, $out"
[ ! -e "$T/gcloud-calls" ] || fail "a refused configuration called gcloud: $(cat "$T/gcloud-calls")"

echo "proof-scripts-test: 11 rules, all as expected"
