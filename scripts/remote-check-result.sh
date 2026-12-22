#!/bin/bash
# shellcheck disable=SC2034  # RESULT_STATE and RESULT_DESC are read by the caller.
#  The status that scripts/remote-check.sh posts for a commit run that
#  ended, from what it read back from the proving machine. Sourced by
#  that script, and by scripts/proof-scripts-test.sh, which tests it
#  with no machine.
#
#     describe_result CODE MINUTES TARGETS LOGGED STEP VM
#
#  CODE and MINUTES are the run's ~/runs/<commit>.done; TARGETS its
#  ~/runs/<commit>.targets, "none" when the machine has no such file;
#  LOGGED "yes" when its log was read back, "no" otherwise; STEP the
#  last step its log names; VM the machine's name. Sets RESULT_STATE
#  (success, failure or error) and RESULT_DESC (at most 140 characters).
#
#  success only for a run whose log was read and whose kind is known:
#  - TARGETS is "check"; "check-reuse <SPARK base> <digest> <Lean base>
#    <digest>", or "check-reuse <base> <digest>" from a run before the
#    two digests (ADR 0088); "check-reuse-spark <base> <digest>"; or
#    "check-reuse-lean <base> <digest>";
#  - a missing or unknown kind, or a reuse without its base and digest,
#    is an error, not a full run assumed: the status would name a proof
#    that may not have run.

describe_result() {
   local code="$1" minutes="$2" targets="$3" logged="$4" step="$5" vm="$6"
   local target base digest base2 digest2
   read -r target base digest base2 digest2 <<< "$targets"
   case "$target" in
      check) ;;
      check-reuse|check-reuse-spark|check-reuse-lean)
         if [ -z "${digest:-}" ]; then
            RESULT_STATE=error
            RESULT_DESC="the run's kind on $vm is $target without its proved commit and digest; run remote-check.sh again"
            return
         fi ;;
      none|"")
         RESULT_STATE=error
         RESULT_DESC="the run's kind (.targets) is missing on $vm; run remote-check.sh again"
         return ;;
      *)
         RESULT_STATE=error
         RESULT_DESC="the run's kind on $vm is unknown (${target:0:40}); run remote-check.sh again"
         return ;;
   esac
   if [ "$logged" != yes ]; then
      RESULT_STATE=error
      RESULT_DESC="make $target ended with status $code, but its log was not read from $vm; run remote-check.sh --collect"
      return
   fi
   #  Refused by scripts/space-guard.sh (#276): the commit was not
   #  checked, so an error, not a failure.
   if [ "$code" = 75 ] && [ "$step" = space ]; then
      RESULT_STATE=error
      RESULT_DESC="make $target did not start on $vm: too little free space (scripts/space-guard.sh); free the disk and run remote-check.sh again"
      return
   fi
   if [ "$code" != 0 ]; then
      RESULT_STATE=failure
      RESULT_DESC="make $target failed in step ${step:-unknown} on $vm after $minutes min"
      return
   fi
   RESULT_STATE=success
   case "$target" in
      check-reuse)
         if [ -n "${digest2:-}" ]; then
            RESULT_DESC="SPARK ${digest:0:8} as ${base:0:7}, Lean ${digest2:0:8} as ${base2:0:7}, proved; build, test, cli, vectors, lint passed on $vm in $minutes min"
         else
            RESULT_DESC="proof inputs ${digest:0:12} as ${base:0:7}, proved; build, test, cli, vectors, lint passed on $vm in $minutes min"
         fi ;;
      check-reuse-spark)
         RESULT_DESC="SPARK ${digest:0:12} as ${base:0:7}, proved; lean, build, test, cli, vectors, lint passed on $vm in $minutes min" ;;
      check-reuse-lean)
         RESULT_DESC="Lean ${digest:0:12} as ${base:0:7}, proved; SPARK proof, build, test, cli, vectors, lint passed on $vm in $minutes min" ;;
      *)
         RESULT_DESC="make check passed on $vm in $minutes min" ;;
   esac
}
