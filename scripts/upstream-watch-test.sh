#!/bin/bash
#  The tests of scripts/upstream-watch.sh (#236), with a stand-in for
#  git ls-remote and for the notification, so no network: unchanged,
#  main moved, a tag added, a tag moved and one removed, upstream not
#  read, a read that stalls, a record that cannot be read, --update,
#  and an --update that cannot be written. Run by the lint step of make check.

set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT
fail() { echo "upstream-watch-test: $1" >&2; exit 1; }

A=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
B=bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
C=cccccccccccccccccccccccccccccccccccccccc
D=dddddddddddddddddddddddddddddddddddddddd

#  The stand-ins: git ls-remote prints $T/remote, or fails when it is
#  absent; the notification appends its arguments to $T/notified.
printf '#!/bin/bash\ncat "%s/remote" 2> /dev/null || { echo "fatal: unable to access" >&2; exit 128; }\n' "$T" > "$T/ls-remote"
# shellcheck disable=SC2016
printf '#!/bin/bash\necho "$1 | $2" >> "%s/notified"\n' "$T" > "$T/notify"
chmod +x "$T/ls-remote" "$T/notify"
export UPSTREAM_WATCH_LS_REMOTE="$T/ls-remote" UPSTREAM_WATCH_REFS="$T/refs.txt" NOTIFY_COMMAND="$T/notify"

printf '# a comment\n%s\tHEAD\n%s\trefs/tags/v1\n%s\trefs/tags/v2\n' "$A" "$B" "$C" > "$T/refs.txt"
run() { out="$(scripts/upstream-watch.sh "$@")"; status=$?; }

#  1. Unchanged, in another order: status 0, one line, no notification.
printf '%s\trefs/tags/v2\n%s\tHEAD\n%s\trefs/tags/v1\n' "$C" "$A" "$B" > "$T/remote"
run --notify
[ "$status" -eq 0 ] || fail "unchanged: status $status"
[ "$out" = "upstream-watch: unchanged, main at aaaaaaaaaaaa, 2 tags" ] || fail "unchanged: $out"
[ ! -e "$T/notified" ] || fail "unchanged: a notification"

#  2. main moved: status 1, the line names it, a notification.
printf '%s\tHEAD\n%s\trefs/tags/v1\n%s\trefs/tags/v2\n' "$D" "$B" "$C" > "$T/remote"
run --notify
[ "$status" -eq 1 ] || fail "main moved: status $status"
[ "$out" = "upstream-watch: main moved aaaaaaaaaaaa -> dddddddddddd" ] || fail "main moved: $out"
grep -q '^longfellow-spark: Upstream moved | main moved aaaaaaaaaaaa -> dddddddddddd$' "$T/notified" \
   || fail "main moved: no notification"
rm -f "$T/notified"

#  3. A tag added, without --notify: status 1, no notification.
printf '%s\tHEAD\n%s\trefs/tags/v1\n%s\trefs/tags/v2\n%s\trefs/tags/v3\n' "$A" "$B" "$C" "$D" > "$T/remote"
run
[ "$status" -eq 1 ] || fail "tag added: status $status"
[ "$out" = "upstream-watch: tag v3 added at dddddddddddd" ] || fail "tag added: $out"
[ ! -e "$T/notified" ] || fail "tag added: a notification without --notify"

#  4. A tag moved and another removed, on one line.
printf '%s\tHEAD\n%s\trefs/tags/v1\n' "$A" "$D" > "$T/remote"
run
[ "$status" -eq 1 ] || fail "tag moved: status $status"
[ "$out" = "upstream-watch: tag v1 moved bbbbbbbbbbbb -> dddddddddddd; tag v2 removed (was cccccccccccc)" ] \
   || fail "tag moved: $out"

#  5. Upstream not read: status 2, a notification with --notify.
rm -f "$T/remote"
run --notify
[ "$status" -eq 2 ] || fail "not read: status $status"
grep -q '^upstream-watch: could not read' <<< "$out" || fail "not read: $out"
grep -q '^longfellow-spark: Upstream not read' "$T/notified" || fail "not read: no notification"

#  6. A read that stalls: stopped after the limit, status 2, a notification.
rm -f "$T/notified"
printf '#!/bin/bash\nexec sleep 30\n' > "$T/ls-stall"
chmod +x "$T/ls-stall"
start=$SECONDS
out="$(UPSTREAM_WATCH_LS_REMOTE="$T/ls-stall" UPSTREAM_WATCH_TIMEOUT=2 scripts/upstream-watch.sh --notify)"; status=$?
[ "$status" -eq 2 ] || fail "stalled: status $status"
[ $((SECONDS - start)) -lt 15 ] || fail "stalled: not stopped at the limit"
grep -q 'no answer in 2 s' <<< "$out" || fail "stalled: $out"
grep -q '^longfellow-spark: Upstream not read' "$T/notified" || fail "stalled: no notification"

#  7. A read that stalls and ignores the request to stop: killed, status 2.
printf '#!/bin/bash\ntrap "" TERM\nsleep 30\n' > "$T/ls-deaf"
chmod +x "$T/ls-deaf"
start=$SECONDS
out="$(UPSTREAM_WATCH_LS_REMOTE="$T/ls-deaf" UPSTREAM_WATCH_TIMEOUT=2 scripts/upstream-watch.sh)"; status=$?
[ "$status" -eq 2 ] || fail "deaf: status $status"
[ $((SECONDS - start)) -lt 20 ] || fail "deaf: not killed"
grep -q 'no answer in 2 s' <<< "$out" || fail "deaf: $out"

#  8. --update into a directory that cannot be written: status 2, the
#  record unchanged.
mkdir "$T/ro"
cp "$T/refs.txt" "$T/ro/refs.txt"
chmod a-w "$T/ro"
printf '%s\tHEAD\n' "$D" > "$T/remote"
out="$(UPSTREAM_WATCH_REFS="$T/ro/refs.txt" scripts/upstream-watch.sh --update)"; status=$?
chmod u+w "$T/ro"
[ "$status" -eq 2 ] || fail "update not written: status $status, $out"
grep -q '^upstream-watch: could not write' <<< "$out" || fail "update not written: $out"
cmp -s "$T/refs.txt" "$T/ro/refs.txt" || fail "update not written: the record changed"

#  9. A record that cannot be read: status 2, not every ref reported as
#  added.
cp "$T/refs.txt" "$T/unreadable.txt"
chmod a-r "$T/unreadable.txt"
out="$(UPSTREAM_WATCH_REFS="$T/unreadable.txt" scripts/upstream-watch.sh)"; status=$?
chmod u+r "$T/unreadable.txt"
[ "$status" -eq 2 ] || fail "record not read: status $status, $out"
grep -q '^upstream-watch: could not read the record' <<< "$out" || fail "record not read: $out"

#  10. --update writes the reading, and the next reading is unchanged.
printf '%s\tHEAD\n%s\trefs/tags/v1\n' "$D" "$B" > "$T/remote"
run --update
[ "$status" -eq 0 ] || fail "update: status $status"
run
[ "$status" -eq 0 ] || fail "after update: status $status, $out"
[ "$(grep -vc '^#' "$T/refs.txt")" -eq 2 ] || fail "update: the record has not two entries"

echo "upstream-watch-test: 10 cases passed"
