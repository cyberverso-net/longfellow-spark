#!/bin/bash
#  A desktop notification on the maintainer's machine, for the weekly job
#  (scripts/weekly-proof.sh, scripts/upstream-watch.sh --notify):
#
#     scripts/notify.sh TITLE MESSAGE
#
#  On macOS it uses osascript, the title and the message passed as
#  arguments, not inside the script's text. Elsewhere, or when osascript
#  fails, it does nothing: a notification is a convenience, the log holds
#  the same line. For the tests, NOTIFY_COMMAND names a command run in
#  place of osascript, with the title and the message as arguments.

set -uo pipefail
title="longfellow-spark: ${1:-}"
message="${2:-}"
if [ -n "${NOTIFY_COMMAND:-}" ]; then
   "$NOTIFY_COMMAND" "$title" "$message"
elif command -v osascript > /dev/null 2>&1; then
   osascript -e 'on run argv' \
             -e 'display notification (item 2 of argv) with title (item 1 of argv)' \
             -e 'end run' "$title" "$message" > /dev/null 2>&1 || true
fi
exit 0
