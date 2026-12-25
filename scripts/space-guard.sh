#!/bin/bash
#  The check of the free space of the proving machine's disk (#276). It
#  runs on the machine, around every run that scripts/remote-check.sh
#  starts there: that script sends this file with each launch, to
#  ~/runs/space-guard-<launch>.sh, a name of that launch's own, so that a
#  commit older than this file is checked too.
#
#     space-guard.sh start MIN_FREE_MB STATE WATCH TARGET...
#        Run in the run's tree, before make. When a target proves
#        (check, check-reuse-lean, prove, prove-partition, prove-alone),
#        it first cleans the proof session, as the run's own proof does
#        before it starts (clean_session of scripts/check.sh), so that
#        the free space is read after the run's own cleaning, not
#        estimated. It writes the free space and the threshold. With
#        less free than MIN_FREE_MB it says so and ends with status 75:
#        the run does not start. Otherwise it starts a sampler that,
#        every 5 seconds while the process WATCH lives, reads the free
#        space of / and the size of /tmp, and keeps in the file STATE the
#        free space at the start, the least free space and the peak of
#        /tmp.
#     space-guard.sh end STATE
#        Run after make. Stops the sampler and writes the free space at
#        the start, the least free space, the peak of /tmp and the most
#        used above the start. A run that used more than 40,000 MB above
#        its start is named, to be reported with a proposal for a new
#        threshold.
#
#  Sizes are in MB of 1,048,576 bytes, as df -B1M and du -sm count them.
#  The provers' temporary files are written to /tmp, on the same disk:
#  the proof of 24 to 25 December 2026 needed 35,331 MB above its start,
#  up to 25,247 MB of them in /tmp at once (docs/process.md).

set -u

REPORT_MB=40000

free_mb() { df -B1M --output=avail / | tail -1 | tr -d ' '; }
tmp_mb() { du -sm /tmp 2> /dev/null | cut -f1; }

start() {
   local min="$1" state="$2" watch="$3" free proves=""
   shift 3
   for t in "$@"; do
      case "$t" in
         check|check-reuse-lean|prove|prove-partition|prove-alone) proves=yes ;;
      esac
   done
   echo "=== space: the free space of the proving machine's disk (scripts/space-guard.sh) ==="
   if [ -n "$proves" ]; then
      if alr -n exec -- gnatprove -P longfellow_spark.gpr --clean > /dev/null 2>&1; then
         echo "space: the proof session cleaned first, as the run's proof does"
      else
         echo "space: the cleaning of the proof session failed; the free space is read without it"
      fi
   fi
   free="$(free_mb)"
   case "$free" in
      ''|*[!0-9]*) echo "space: the free space could not be read (${free:0:40}); the run does not start"; return 75 ;;
   esac
   echo "space: free at the start: $free MB (threshold $min MB)"
   if [ "$free" -lt "$min" ]; then
      echo "space: $free MB free, below the threshold of $min MB: the run does not start; free the disk (docs/process.md)"
      return 75
   fi
   echo "$free $free $(tmp_mb)" > "$state"
   ( exec > /dev/null 2>&1 < /dev/null
     read -r first least peak < "$state"
     while kill -0 "$watch" 2> /dev/null && [ -e "$state" ]; do
        f="$(free_mb)"; t="$(tmp_mb)"
        case "$f" in ''|*[!0-9]*) f="$least" ;; esac
        case "$t" in ''|*[!0-9]*) t=0 ;; esac
        [ "$f" -lt "$least" ] && least="$f"
        [ "$t" -gt "$peak" ] && peak="$t"
        echo "$first $least $peak" > "$state.new" && mv "$state.new" "$state"
        sleep 5
     done ) &
   echo $! > "$state.pid"
   return 0
}

end() {
   local state="$1" first least peak
   if [ -e "$state.pid" ]; then
      kill "$(cat "$state.pid")" 2> /dev/null
      rm -f "$state.pid"
   fi
   #  Plain lines, no header: the collector names a failed run's step
   #  by the last header of its log.
   echo "space: what the run used of the proving machine's disk (scripts/space-guard.sh)"
   if ! read -r first least peak < "$state" 2> /dev/null; then
      echo "space: the record of the run's space is missing"
      return 0
   fi
   rm -f "$state" "$state.new"
   echo "space: free at the start: $first MB"
   echo "space: least free: $least MB"
   echo "space: peak of /tmp: $peak MB"
   echo "space: most used above the start: $((first - least)) MB"
   if [ $((first - least)) -gt "$REPORT_MB" ]; then
      echo "space: more than $REPORT_MB MB used above the start: to be reported to the maintainer, with a proposal for a new threshold"
   fi
   return 0
}

case "${1:-}" in
   start) shift; [ "$#" -ge 3 ] || { echo "usage: space-guard.sh start MIN_FREE_MB STATE WATCH TARGET..." >&2; exit 2; }; start "$@" ;;
   end)   shift; [ "$#" -eq 1 ] || { echo "usage: space-guard.sh end STATE" >&2; exit 2; }; end "$1" ;;
   *)     echo "usage: space-guard.sh start MIN_FREE_MB STATE WATCH TARGET... | end STATE" >&2; exit 2 ;;
esac
