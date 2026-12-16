#!/bin/bash
#  The weekly job (scripts/weekly-proof.plist, ADR 0088). It runs from a
#  clone of its own, which the plist brings to origin/main before each
#  run (#254), so that the scripts that run are always main's.
#
#     scripts/weekly-proof.sh              the proof, steps 1 to 4
#     scripts/weekly-proof.sh --check      everything but the proof
#     scripts/weekly-proof.sh --scheduled  as the plist runs it: the check
#                                          on Sunday and on Monday before
#                                          03:00, the proof otherwise
#
#  The proof:
#  1. Fetch origin.
#  2. scripts/upstream-watch.sh --notify: one line in the log, unchanged
#     or what moved in upstream's main and tags, and a notification when
#     something moved. Its result does not stop the proof.
#  3. scripts/remote-check.sh --full on the head of main, read once, which
#     posts the status prove on it.
#  4. A notification of the result, with the commit, by remote-check.sh's
#     status:
#     - 0, passed;
#     - 2, not started: the machine busy with another run, or the commit
#       not on GitHub;
#     - 3, not started: gcloud's session had expired at the start;
#     - 4, not collected: gcloud's session expired during the proof. The
#       proof goes on and the machine stops itself; the status on main
#       stays pending, not a failure. The notification names the two
#       commands that pick the result up;
#     - any other, did not pass: a failed proof, or a run lost or that
#       could not start on the machine (the status on main and the log
#       say which).
#
#  gcloud is needed at the start of the proof and at its collection,
#  not in between. Its session expires SESSION_HOURS after each login
#  (the organisation's session control, 16 hours by default). A login
#  covers the proof when it is still valid when the proof ends, about
#  PROOF_MINUTES after 03:00 on Monday: the check gives the time from
#  which a login does.
#
#  The check starts no machine and posts nothing. It reports, one line
#  each and in one notification: the clone at the head of main, the
#  watch on upstream, gcloud able to describe the machine, gh able to
#  post a status on the repository (the account's access and the
#  token's scopes), and the ssh key of remote-check.sh.
#  Its status is 0 when every item passed, 1 otherwise. The machine's
#  name, zone, project and key are read from remote-check.sh.
#
#  --scheduled chooses by the day and the hour: launchd runs a missed
#  entry when the laptop wakes, so a check missed on Sunday evening may
#  run on Monday night, and must not start a proof before the one of
#  03:00. A run missed on Monday runs the proof when the laptop wakes,
#  from Monday to Saturday; if the laptop sleeps until Sunday, that
#  week's proof is not run, and the next is the following Monday's.
#
#  For the tests (scripts/weekly-proof-test.sh): WEEKLY_PROOF_SESSION_HOURS
#  in place of SESSION_HOURS; WEEKLY_PROOF_NOW, the
#  day of the week (1 Monday to 7 Sunday) and the hour, in place of the
#  clock; WEEKLY_PROOF_REMOTE_CHECK, a command in place of
#  scripts/remote-check.sh for the proof.

set -uo pipefail
cd "$(dirname "$0")/.." || exit 1

#  The length of gcloud's session, in hours, and the proof's duration
#  from scratch, in minutes (694 on 15 December 2026, with a margin).
SESSION_HOURS="${WEEKLY_PROOF_SESSION_HOURS:-16}"
PROOF_MINUTES=700

mode=proof
case "${1:-}" in
   "")           ;;
   --check)      mode=check ;;
   --scheduled)  read -r day hour <<< "${WEEKLY_PROOF_NOW:-$(date '+%u %H')}"
                 if [ "$day" -eq 7 ] || { [ "$day" -eq 1 ] && [ $((10#$hour)) -lt 3 ]; }; then
                    mode=check
                 fi ;;
   *)            echo "usage: scripts/weekly-proof.sh [--check | --scheduled]" >&2; exit 2 ;;
esac

#  A setting of remote-check.sh, NAME="value" at the start of a line,
#  with $HOME replaced.
setting() {
   local v
   v="$(sed -n "s/^$1=\"\{0,1\}\([^\"]*\)\"\{0,1\}\$/\1/p" scripts/remote-check.sh | head -1)"
   printf '%s\n' "${v//\$HOME/$HOME}"
}

#  From when, before the proof of 03:00 on Monday, a gcloud login is
#  still valid at its end.
login_window() {
   local m=$(( 3 * 60 + PROOF_MINUTES - SESSION_HOURS * 60 ))
   if [ "$m" -ge $(( 3 * 60 )) ]; then
      echo "no login before 03:00 on Monday lasts the whole proof (session ${SESSION_HOURS} h)"
   elif [ "$m" -lt 0 ]; then
      m=$(( m + 24 * 60 ))
      printf 'a gcloud login after Sunday %02d:%02d lasts the whole proof (session %s h)\n' $(( m / 60 )) $(( m % 60 )) "$SESSION_HOURS"
   else
      printf 'a gcloud login after Monday %02d:%02d lasts the whole proof (session %s h)\n' $(( m / 60 )) $(( m % 60 )) "$SESSION_HOURS"
   fi
}

if [ "$mode" = check ]; then
   echo "weekly-check: $(date -u '+%Y-%m-%d %H:%M UTC')"
   window="$(login_window); otherwise the proof runs all the same and Monday's notification says how to collect it"
   echo "weekly-check: $window"
   failed=()
   if git fetch -q origin && [ "$(git rev-parse HEAD)" = "$(git rev-parse origin/main)" ]; then
      echo "weekly-check: clone at main, $(git rev-parse --short=12 HEAD)"
   else
      echo "weekly-check: FAILED clone: not fetched, or not at the head of main"
      failed+=("clone not at main (see the log)")
   fi
   scripts/upstream-watch.sh
   case $? in
      0|1) ;;
      *)   failed+=("upstream not read") ;;
   esac
   project="$(setting PROJECT)"; zone="$(setting ZONE)"; vm="$(setting VM)"; key="$(setting KEY)"
   if state="$(gcloud compute instances describe "$vm" --zone "$zone" --project "$project" \
                  --format='value(status)' < /dev/null 2>&1)"; then
      echo "weekly-check: gcloud describes $vm: $state"
   else
      echo "weekly-check: FAILED gcloud: ${state%%$'\n'*}"
      failed+=("gcloud: run gcloud auth login")
   fi
   #  Two conditions: the account may write to the repository, and the
   #  token's scopes include repo or repo:status. A token whose scopes
   #  are not given (a fine-grained token) is not confirmed: it fails.
   answer="$(gh api -i 'repos/{owner}/{repo}' 2> /dev/null | tr -d '\r')"
   scopes="$(grep -i -m 1 '^x-oauth-scopes:' <<< "$answer" | cut -d : -f 2-)"
   if grep -Eq '"push"[[:space:]]*:[[:space:]]*true' <<< "$answer" \
      && grep -Eq '(^|[ ,])repo(:status)?(,|$)' <<< "$scopes"; then
      echo "weekly-check: gh can post a status (scopes:$scopes)"
   else
      echo "weekly-check: FAILED gh: no write access, or no scope repo or repo:status (scopes:${scopes:- not given})"
      failed+=("gh: run gh auth login with the scope repo")
   fi
   if [ -r "$key" ]; then
      echo "weekly-check: ssh key present"
   else
      echo "weekly-check: FAILED ssh key: $key not readable"
      failed+=("ssh key missing")
   fi
   if [ "${#failed[@]}" -eq 0 ]; then
      scripts/notify.sh "Weekly check passed" "clone, upstream, gcloud, gh and the ssh key ready; $window"
      exit 0
   fi
   message="$(IFS=';'; echo "${failed[*]}")"
   scripts/notify.sh "Weekly check failed" "${message//;/; }; $window"
   exit 1
fi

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
"${WEEKLY_PROOF_REMOTE_CHECK:-scripts/remote-check.sh}" --full "$sha"
status=$?
log="see ~/Library/Logs/longfellow-spark-weekly-proof.log"
case "$status" in
   0) scripts/notify.sh "Weekly proof passed" "main at $head proved from scratch" ;;
   2) scripts/notify.sh "Weekly proof not started" "main at $head: the machine busy with another run, or the commit not on GitHub; $log" ;;
   3) scripts/notify.sh "Weekly proof not started" "gcloud's session had expired: gcloud auth login, then scripts/weekly-proof.sh" ;;
   4) scripts/notify.sh "Weekly proof not collected" "main at $head: gcloud's session expired during the proof, which goes on; status pending. gcloud auth login, then scripts/remote-check.sh --collect $head" ;;
   *) scripts/notify.sh "Weekly proof did not pass" "main at $head, status $status: $log" ;;
esac
exit "$status"
