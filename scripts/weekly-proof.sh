#!/bin/bash
#  The weekly job (scripts/weekly-proof.plist, ADR 0088): the watch on
#  upstream, then the proof from scratch of main on the proving machine.
#
#  1. Fetch origin.
#  2. scripts/upstream-watch.sh --notify: one line in the log, unchanged
#     or what moved in upstream's main and tags, and a notification when
#     something moved. Its result does not stop the proof.
#  3. scripts/remote-check.sh --full on the head of main, read once, which
#     posts the status prove on it.
#  4. A notification of the result, with the commit: passed, or did not
#     pass with remote-check.sh's status. A status other than 0 is a
#     failed proof or a run that did not start or was not collected (the
#     machine busy, a gcloud timeout); the log says which, and
#     remote-check.sh --collect picks up a run that was not collected.

set -uo pipefail
cd "$(dirname "$0")/.." || exit 1

echo "weekly-proof: $(date -u '+%Y-%m-%d %H:%M UTC')"
if ! git fetch -q origin; then
   echo "weekly-proof: git fetch failed"
   scripts/notify.sh "Weekly proof not started" "git fetch of origin failed"
   exit 1
fi
scripts/upstream-watch.sh --notify
#  The commit is read once: the proof and the notification name the same.
sha="$(git rev-parse origin/main)"
head="${sha:0:12}"
scripts/remote-check.sh --full "$sha"
status=$?
if [ "$status" -eq 0 ]; then
   scripts/notify.sh "Weekly proof passed" "main at $head proved from scratch"
else
   scripts/notify.sh "Weekly proof did not pass" "main at $head, status $status: see ~/Library/Logs/longfellow-spark-weekly-proof.log"
fi
exit "$status"
