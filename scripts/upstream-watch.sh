#!/bin/bash
#  The watch on upstream (#236): whether upstream's main or its tags
#  moved since the last reading recorded in scripts/upstream-refs.txt.
#
#     scripts/upstream-watch.sh            one line: unchanged, or what moved
#     scripts/upstream-watch.sh --notify   the same, and a desktop notification
#                                          when something moved or upstream
#                                          could not be read
#     scripts/upstream-watch.sh --update   rewrite the record from the reading
#
#  It reads `git ls-remote` of upstream's public repository, anonymously:
#  no credential. The maintainer runs it before the weekly proof
#  (docs/process.md). The record changes only by a commit, once what
#  moved has been read and its consequences for the pins considered
#  (ADR 0097).
#
#  Exit status: 0 unchanged, 1 something moved, 2 upstream could not be
#  read, or the record could not be read or written. A read is stopped
#  after UPSTREAM_WATCH_TIMEOUT seconds, 120 by default. For the tests,
#  UPSTREAM_WATCH_LS_REMOTE names a command run in place of git
#  ls-remote, and UPSTREAM_WATCH_REFS another record.

set -uo pipefail
cd "$(dirname "$0")/.." || exit 2

URL=https://github.com/longfellow-zk/longfellow-zk
REFS="${UPSTREAM_WATCH_REFS:-scripts/upstream-refs.txt}"
LS_REMOTE="${UPSTREAM_WATCH_LS_REMOTE:-}"
LIMIT="${UPSTREAM_WATCH_TIMEOUT:-120}"

mode=report
case "${1:-}" in
   "")        ;;
   --notify)  mode=notify ;;
   --update)  mode=update ;;
   *)         echo "usage: scripts/upstream-watch.sh [--notify | --update]" >&2; exit 2 ;;
esac

T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT

#  The reading: commit and name, one per line, sorted by name.
#  Bounded: a read that stalls is stopped after LIMIT seconds and counts
#  as not read, so that it cannot hold back the weekly proof. A read
#  that ignores the request to stop is killed five seconds later.
if [ -n "$LS_REMOTE" ]; then
   "$LS_REMOTE" > "$T/raw" 2> "$T/err" &
else
   GIT_TERMINAL_PROMPT=0 git ls-remote "$URL" HEAD 'refs/tags/*' > "$T/raw" 2> "$T/err" &
fi
pid=$!
waited=0
while kill -0 "$pid" 2> /dev/null && [ "$waited" -lt "$LIMIT" ]; do
   sleep 1
   waited=$((waited + 1))
done
if kill -0 "$pid" 2> /dev/null; then
   kill "$pid" 2> /dev/null
   waited=0
   while kill -0 "$pid" 2> /dev/null && [ "$waited" -lt 5 ]; do
      sleep 1
      waited=$((waited + 1))
   done
   kill -KILL "$pid" 2> /dev/null
   wait "$pid" 2> /dev/null
   echo "no answer in $LIMIT s" > "$T/err"
   status=124
else
   wait "$pid"
   status=$?
fi
if [ "$status" -ne 0 ] || ! grep -q $'\tHEAD$' "$T/raw"; then
   echo "upstream-watch: could not read $URL ($(head -1 "$T/err"))"
   if [ "$mode" = notify ]; then
      scripts/notify.sh "Upstream not read" "git ls-remote of $URL failed"
   fi
   exit 2
fi
awk -F '\t' 'NF == 2 { print $1 "\t" $2 }' "$T/raw" | sort -t $'\t' -k 2 > "$T/now"

if [ "$mode" = update ]; then
   #  Written beside the record, then renamed over it: a failure at
   #  either step leaves the record as it was and is reported.
   if ! { {
      echo "# Upstream's main (HEAD) and tags at the last reading, as git ls-remote"
      echo "# gives them: commit, a tab, the name. Written by"
      echo "# scripts/upstream-watch.sh --update and changed only by a commit (#236)."
      cat "$T/now"
   } > "$REFS.new"; } 2> /dev/null || ! mv -f "$REFS.new" "$REFS" 2> /dev/null; then
      rm -f "$REFS.new" 2> /dev/null
      echo "upstream-watch: could not write $REFS"
      exit 2
   fi
   echo "upstream-watch: $REFS updated, main at $(awk -F '\t' '$2 == "HEAD" { print substr($1, 1, 12) }' "$T/now")"
   exit 0
fi

if [ ! -f "$REFS" ]; then
   echo "upstream-watch: no record $REFS"
   exit 2
fi
#  grep's status 1 is a record with no entry; 2 is a record not read.
grep -v '^#' "$REFS" > "$T/then.raw" 2> /dev/null
if [ $? -gt 1 ]; then
   echo "upstream-watch: could not read the record $REFS"
   exit 2
fi
sort -t $'\t' -k 2 "$T/then.raw" > "$T/then"

#  What moved: main, and each tag added, moved or removed.
changes="$(join -t $'\t' -1 2 -2 2 -a 1 -a 2 -e - -o 0,1.1,2.1 "$T/then" "$T/now" \
   | awk -F '\t' '
      $2 == $3 { next }
      {
         name = ($1 == "HEAD") ? "main" : $1
         sub(/^refs\/tags\//, "tag ", name)
         if ($2 == "-")      printf "%s added at %s; ", name, substr($3, 1, 12)
         else if ($3 == "-") printf "%s removed (was %s); ", name, substr($2, 1, 12)
         else                printf "%s moved %s -> %s; ", name, substr($2, 1, 12), substr($3, 1, 12)
      }')"

if [ -z "$changes" ]; then
   echo "upstream-watch: unchanged, main at $(awk -F '\t' '$2 == "HEAD" { print substr($1, 1, 12) }' "$T/now"), $(grep -c $'\trefs/tags/' "$T/now") tags"
   exit 0
fi
line="upstream-watch: ${changes%; }"
echo "$line"
if [ "$mode" = notify ]; then
   scripts/notify.sh "Upstream moved" "${changes%; }"
fi
exit 1
