#!/bin/bash
#  The proof on demand on the project's proving machine (ADR 0060, 0062).
#
#  scripts/remote-check.sh
#     Runs make check on the Google Cloud VM prove-runner for the commit
#     checked out here, and posts the result on that commit as the
#     status `prove`, which branch protection requires. The working tree
#     must be clean and the commit pushed: the VM fetches it from GitHub
#     into its own clone and starts only once scripts/clean-checkout.sh
#     has put the clone at that commit with every tracked file restored
#     and the untracked ones removed (for a commit older than that
#     script, the same check written inline), so what is checked is
#     exactly that commit.
#     The run is detached on the VM: the laptop may sleep or lose the
#     network. The VM keeps the log and the result on its disk and shuts
#     itself down when done. This script checks once a minute, starting
#     the VM again only to read the result if it has already stopped,
#     then posts the status and stops the VM, unless another run holds
#     it. The status is success only for a run whose log was read back
#     and whose kind (~/runs/<commit>.targets) is known; a missing or
#     unknown kind, a log not read, a run lost, or a run that could not
#     start (fetch or checkout failed) posts error
#     (scripts/remote-check-result.sh). Each launch has an identifier,
#     written with its result, and accepts only its own result: when a
#     launch is not confirmed, an earlier run's result of the same
#     commit left on the VM posts error, not that run's status. The log starts with the tools'
#     versions (scripts/tool-versions.sh).
#
#  scripts/remote-check.sh --collect [commit]
#     Picks up a run started earlier whose script did not stay to the
#     end (the terminal was closed), and posts its status. The commit
#     defaults to HEAD.
#
#  scripts/remote-check.sh [--full] [commit]
#     Before starting, the commit mode lists the proof inputs of the
#     commit for each prover (ADR 0088), each file by its git object
#     hash, and digests each list:
#     - the SPARK proof: the project file and the source directories it
#       names, the toolchain pins alire.toml and alire.lock, the
#       partition list, every configuration pragma file, the
#       gnatprove command lines of scripts/check.sh and the Makefile,
#       and the steps of the proof: the functions of check.sh that run
#       the SPARK proof and its audit, the steps of all and of the reuse
#       targets in their order, and the Makefile's rules of those targets;
#     - the Lean proofs: the tree of lean/, the vectors the step lean
#       compares with the model's output, and the text of the step.
#     For each prover, if an ancestor, along every parent, has the same
#     digest and its status `prove` is success, that proof is reused.
#     The VM runs make check-reuse when both are (build, partitions,
#     test, cli with the cross-check, vectors, lint; about twenty
#     minutes), make check-reuse-spark when only the SPARK proof is
#     (the step lean runs too), make check-reuse-lean when only the
#     Lean proofs are (the SPARK proof runs too), and the status names
#     each proved commit and digest. Otherwise, or with --full, the VM
#     runs make check and proves both from scratch; so it does when the
#     commit's own Makefile lacks the target chosen. The reuse of the
#     SPARK proof is refused, and that proof runs, when the project file
#     names a source, a file or an attribute the list does not cover.
#     The commit defaults to HEAD, which must be clean and pushed; with
#     a commit given (origin/main for the weekly proof), only pushed.
#
#  scripts/remote-check.sh --digest [commit]
#     Prints, for each prover, the proof inputs and the digest of the
#     commit (HEAD by default) and the proved ancestor with the same
#     digest, if any. Starts nothing; needs no gcloud.
#
#  scripts/remote-check.sh --tree [make target...]
#     Copies the working tree as it is, committed or not, and runs the
#     make target (default check) there. What .gitignore ignores (the
#     build, the toolchain state, lean/.lake) is neither sent nor
#     deleted: the machine keeps its own between tree runs. Posts nothing: it is for a
#     result before a push. The run is detached on the VM, as in the
#     commit mode: the laptop may sleep or lose the network, the VM
#     keeps the log and powers itself off when done, and this script
#     checks once a minute, fetches the log and stops the VM.
#
#  scripts/remote-check.sh --tree-collect [run]
#     Picks up a tree run whose script did not stay to the end: the
#     latest, or the one named (tree-<date>-<time>-<pid>, printed at the
#     start of the run).
#
#  REMOTE_CHECK_CACHE=1 scripts/remote-check.sh --tree [target...]
#     The same, with the results cache of development runs: GNATprove
#     keeps its results in ~/proof-cache on the VM and proves again only
#     the subprograms and goals whose generated text changed
#     (scripts/check.sh, prove-partition only; docs/process.md). The
#     cache is emptied when the prover settings or the toolchain change.
#     The log says "proof cache: on". Not a proof that counts: a slice is
#     proved by a run from scratch or by the gate. The commit modes never
#     use the cache.
#
#  The free space (#276): every run, of either mode, starts only with
#  MIN_FREE_MB free on the VM's disk, read by scripts/space-guard.sh
#  after the run's own cleaning; below it the run does not start, and a
#  commit's status is error. Each run's log gives the free space at the
#  start, the least free space and the peak of /tmp (docs/process.md).
#
#  One run at a time: a run started while another is in progress on the
#  VM is refused. Both modes take the VM under one lock on the VM
#  (~/runs/launch.lock), so that two launches cannot both find it free. The VM is stopped at the end unless REMOTE_CHECK_KEEP
#  is set. A host that is always on (kind ssh, below) is never started
#  or stopped. The log is written to remote-check.log here.
#  Needs, for the VM, gcloud authenticated on the developer's account (OS
#  Login) and the key that gcloud compute ssh created
#  (~/.ssh/google_compute_engine); for a host of kind ssh, its key and
#  its entry in ~/.ssh/known_hosts. Both need rsync, and gh
#  authenticated with the right to post commit statuses.
#  The machine keeps a clone of upstream at ~/upstream and cargo under
#  ~/.cargo, for the measurement series and for the cross-check of the
#  mDoc proofs with upstream's verifier, which every run gets through
#  LONGFELLOW_UPSTREAM (scripts/cross-check-upstream.sh, ADR 0087).
#  The status is posted from this machine, with the developer's gh
#  account; the VM holds no GitHub credential beyond its read-only
#  deploy key, and a host of kind ssh none.
set -eu
cd "$(dirname "$0")/.."
# shellcheck source=scripts/remote-check-result.sh
. scripts/remote-check-result.sh
CONTEXT=prove
#  The proving host (#285), read from a local configuration outside the
#  repository: the file named by REMOTE_CHECK_CONFIG, by default
#  ~/.config/longfellow-spark/remote-check.conf. Without that file, the
#  host is the Google Cloud VM prove-runner, of kind gcloud: it is
#  started for a run, powers itself off at the end, and needs gcloud's
#  session. A host of kind ssh is always on and reached by ssh with a
#  key: nothing is started or stopped, and no cloud session is checked.
#  The file has one KEY=value per line, and # for comments:
#     kind=ssh
#     host=<the name or address ssh connects to, without a colon>
#     user=<the account the runs use>
#     key=<the private key, ~ allowed>
#     label=<the host's name in statuses and messages>
#  The label is the only name of the host that leaves this machine, in
#  the status `prove` on GitHub: letters, digits and hyphens, so that a
#  host name with its domain cannot be given as the label, and at most
#  12 characters, so that every description fits GitHub's 140. The host's
#  key must be in ~/.ssh/known_hosts: it is checked.
KIND=gcloud
HOST=""
HOST_USER=""
HOST_KEY=""
LABEL=""
CONFIG="${REMOTE_CHECK_CONFIG:-$HOME/.config/longfellow-spark/remote-check.conf}"
if [ -e "$CONFIG" ]; then
   while IFS= read -r line || [ -n "$line" ]; do
      case "$line" in
         ""|"#"*) continue ;;
         *=*) ;;
         *) echo "remote-check: $CONFIG: a line that is not KEY=value: $line" >&2; exit 2 ;;
      esac
      value="${line#*=}"
      case "${line%%=*}" in
         kind)  KIND="$value" ;;
         host)  HOST="$value" ;;
         user)  HOST_USER="$value" ;;
         key)   HOST_KEY="${value/#\~/$HOME}" ;;
         label) LABEL="$value" ;;
         *) echo "remote-check: $CONFIG: an unknown key: ${line%%=*}" >&2; exit 2 ;;
      esac
   done < "$CONFIG"
fi
case "$KIND" in
   gcloud)
      if [ -n "$HOST$HOST_USER$HOST_KEY$LABEL" ]; then
         echo "remote-check: $CONFIG: host, user, key and label are for a host of kind ssh" >&2
         exit 2
      fi ;;
   ssh)
      if [ -z "$HOST" ] || [ -z "$HOST_USER" ] || [ -z "$HOST_KEY" ] || [ -z "$LABEL" ]; then
         echo "remote-check: $CONFIG: a host of kind ssh needs host, user, key and label" >&2
         exit 2
      fi
      if ! [[ "$LABEL" =~ ^[A-Za-z0-9-]+$ ]]; then
         echo "remote-check: $CONFIG: the label may hold letters, digits and hyphens only" >&2
         exit 2
      fi
      #  rsync's destination is user@host:path, which an IPv6 address
      #  would break: a name, or an alias of ~/.ssh/config, instead.
      if [[ "$HOST" == *:* ]]; then
         echo "remote-check: $CONFIG: the host may not contain a colon; give a name, or an alias of ~/.ssh/config" >&2
         exit 2
      fi
      #  No longer than prove-runner: the statuses' descriptions are made
      #  to fit GitHub's 140 characters with that name.
      if [ "${#LABEL}" -gt 12 ]; then
         echo "remote-check: $CONFIG: the label may have 12 characters at most" >&2
         exit 2
      fi ;;
   *)
      echo "remote-check: $CONFIG: an unknown kind of host: $KIND (gcloud or ssh)" >&2
      exit 2 ;;
esac
PROJECT=longfellow-512114
ZONE=europe-west4-c
if [ "$KIND" = gcloud ]; then
   VM=prove-runner
   HOST="$VM"
else
   VM="$LABEL"
fi
#  The least free space, in MB of 1,048,576 bytes, with which a run
#  starts on the VM (#276): scripts/space-guard.sh, sent with every
#  launch, reads it after the run's own cleaning and refuses the run
#  below it, and writes in the run's log the free space at the start,
#  the least free space and the peak of /tmp. One threshold for every
#  kind of run: a partition or a subprogram proved alone can need as
#  much as the whole proof. The proof from scratch of 22 December 2026
#  needed 29,375 MB above its start, up to 19,206 MB of it in /tmp at
#  once; that of 24 to 25 December 2026 (02c7412) needed 35,331 MB, up
#  to 25,247 MB in /tmp. From 50,000 MB that run would have ended with
#  about 14,700 MB free at its least (docs/process.md, #279).
MIN_FREE_MB=50000
#  REMOTE_CHECK_POLL, for the tests only (scripts/proof-scripts-test.sh).
POLL="${REMOTE_CHECK_POLL:-60}"

#  ForwardAgent=no: the developer's keys never reach the machine, which
#  fetches with its own read-only deploy key (core.sshCommand of the
#  VM's clone names that key and no agent), or anonymously over https.
if [ "$KIND" = gcloud ]; then
   PROXY="gcloud compute start-iap-tunnel $VM 22 --listen-on-stdin --zone $ZONE --project $PROJECT --quiet"
   KEY="$HOME/.ssh/google_compute_engine"
   SSH_OPTS=(-i "$KEY" -o IdentitiesOnly=yes -o BatchMode=yes -o ForwardAgent=no
             -o ConnectTimeout=30 -o "ProxyCommand=$PROXY"
             -o StrictHostKeyChecking=no -o UserKnownHostsFile=/dev/null
             -o LogLevel=ERROR)
   #  The same options as one string, for rsync -e, which honours quotes.
   SSH_STRING="ssh -i '$KEY' -o IdentitiesOnly=yes -o BatchMode=yes -o ForwardAgent=no -o 'ProxyCommand=$PROXY' -o StrictHostKeyChecking=no -o UserKnownHostsFile=/dev/null -o LogLevel=ERROR"
else
   #  The host's key is checked against ~/.ssh/known_hosts.
   KEY="$HOST_KEY"
   SSH_OPTS=(-i "$KEY" -o IdentitiesOnly=yes -o BatchMode=yes -o ForwardAgent=no
             -o ConnectTimeout=30 -o StrictHostKeyChecking=yes -o LogLevel=ERROR)
   SSH_STRING="ssh -i '$KEY' -o IdentitiesOnly=yes -o BatchMode=yes -o ForwardAgent=no -o ConnectTimeout=30 -o StrictHostKeyChecking=yes -o LogLevel=ERROR"
fi
#  The machine powers itself off five minutes after a run unless
#  REMOTE_CHECK_KEEP is set; a host of kind ssh never does.
if [ -n "${REMOTE_CHECK_KEEP:-}" ] || [ "$KIND" = ssh ]; then KEEP=yes; else KEEP=""; fi

repo() { gh repo view --json nameWithOwner --jq .nameWithOwner; }

post_status() {  # state, description (at most 140 characters)
   local i
   for i in 1 2 3 4 5; do
      if gh api --silent -X POST "repos/$(repo)/statuses/$SHA" \
            -f state="$1" -f context="$CONTEXT" -f description="$2"; then
         echo "remote-check: status $CONTEXT = $1 on ${SHA:0:12}: $2"
         return 0
      fi
      sleep 30
   done
   echo "remote-check: could not post the status $1; post it again with --collect" >&2
   return 1
}

#  The commit modes need a clean tree whose HEAD is on GitHub.
commit_preconditions() {
   if [ -n "$(git status --porcelain)" ]; then
      echo "remote-check: the working tree has changes; commit them, or use --tree" >&2
      exit 2
   fi
   SHA="$(git rev-parse HEAD)"
   if ! gh api --silent "repos/$(repo)/commits/$SHA" 2> /dev/null; then
      echo "remote-check: ${SHA:0:12} is not on GitHub; push it first" >&2
      exit 2
   fi
}

#  gcloud's session on the developer's account expires some hours after
#  each login (the organisation's session control; 16 hours by default).
#  gcloud then refuses every command and asks for gcloud auth login,
#  which no script can do. An expired session is told apart from a
#  network or a token service that is down by the reason in gcloud's
#  message, "Reauthentication failed", or Google's error invalid_grant
#  or invalid_rapt (a failure to reach the token service also asks for
#  gcloud auth login, and is retried like any other), and ends
#  the script with a status of its own instead of retrying forever:
#  - 3 before the run is launched: nothing started, nothing posted;
#  - 4 while waiting for a run, or in --collect and --tree-collect: the
#    run goes on and the machine stops
#    itself at its end, the status posted at the launch (pending) stays,
#    and the run is picked up with gcloud auth login and --collect, or
#    --tree-collect.
#  EXPIRED_STATUS is 3 until the wait starts, and the recovery that the
#  message names is set with it.
EXPIRED_STATUS=3
RECOVER="run gcloud auth login, then this command again"
GCLOUD_ERR="$(mktemp)"
cleanup() { rm -f "$GCLOUD_ERR"; }
trap cleanup EXIT
gcloud_expired() {
   grep -Eq 'Reauthentication failed|invalid_grant|invalid_rapt' "$GCLOUD_ERR" 2> /dev/null
}
session_expired() {
   if [ "$EXPIRED_STATUS" -eq 3 ]; then
      echo "remote-check: gcloud's session has expired; nothing was started: $RECOVER" >&2
   else
      echo "remote-check: gcloud's session has expired before the run was collected; the run goes on on $VM: $RECOVER" >&2
   fi
   exit "$EXPIRED_STATUS"
}
#  The state of the VM, or UNKNOWN when gcloud did not answer, or
#  EXPIRED when its session has expired.
vm_status() {
   local state
   if [ "$KIND" = ssh ]; then
      echo RUNNING
      return
   fi
   if state="$(gcloud compute instances describe "$VM" --zone "$ZONE" --project "$PROJECT" \
                  --format='value(status)' 2> "$GCLOUD_ERR")"; then
      echo "$state"
   elif gcloud_expired; then
      echo EXPIRED
   else
      echo UNKNOWN
   fi
}
#  Waiting for a run from now on: an expired session leaves it running.
waiting() {  # the command that picks the run up
   EXPIRED_STATUS=4
   RECOVER="run gcloud auth login, then scripts/remote-check.sh $1; the status stays as posted at the launch"
}

vm_start() {
   local state
   if [ "$KIND" = ssh ]; then
      return
   fi
   state="$(vm_status)"
   if [ "$state" = EXPIRED ]; then
      session_expired
   fi
   if [ "$state" != "RUNNING" ]; then
      echo "remote-check: starting $VM"
      gcloud compute instances start "$VM" --zone "$ZONE" --project "$PROJECT" --quiet
      sleep 30
   fi
}

vm_stop() {
   if [ -z "$KEEP" ]; then
      echo "remote-check: stopping $VM"
      gcloud compute instances stop "$VM" --zone "$ZONE" --project "$PROJECT" --quiet > /dev/null || true
   fi
}

#  The shell test, run on the VM, that a run of either mode holds it:
#  a tree run reserved the VM in the last 30 minutes and has not started
#  yet (~/runs/tree.reserved, made while its tree is copied); or
#  ~/runs/current is set, by a run that is starting (written in the last
#  30 minutes) or whose make is alive (make check for a commit, the
#  process in ~/runs/commit.pid or ~/runs/tree.pid, on the same boot). Each
#  run removes ~/runs/current when it ends; one left by a lost run
#  expires. A launch of either mode tests BUSY and takes the VM while it
#  holds the lock on ~/runs/launch.lock (LOCK below, flock), so that two
#  launches cannot both find the VM free.
#  A commit run's worker, alive on this boot (~/runs/commit.pid): it
#  holds the VM from its start, before make, while the tools' versions
#  are read.
# shellcheck disable=SC2016  # expanded on the VM
COMMIT_ALIVE='{ [ -e ~/runs/commit.pid ] && read -r p b < ~/runs/commit.pid && [ "$b" = "$(cat /proc/sys/kernel/random/boot_id)" ] && kill -0 "$p" 2> /dev/null; }'
BUSY='{ [ -n "$(find ~/runs -maxdepth 1 -name tree.reserved -mmin -30 2> /dev/null)" ] || { [ -e ~/runs/current ] && { [ -n "$(find ~/runs -maxdepth 1 -name current -mmin -30 2> /dev/null)" ] || pgrep -f "[m]ake check" > /dev/null || '"$COMMIT_ALIVE"' || { [ -e ~/runs/tree.pid ] && read -r p b < ~/runs/tree.pid && [ "$b" = "$(cat /proc/sys/kernel/random/boot_id)" ] && kill -0 "$p" 2> /dev/null; }; }; }; }'

#  Taken before BUSY is tested, released once the run holds the VM
#  (~/runs/current or ~/runs/tree.reserved written): flock on file
#  descriptor 9 of the launch's shell. The lock belongs to that shell,
#  so a launch that dies releases it, and none is ever stale. The
#  descriptor is closed before the detached worker starts, so that the
#  worker does not hold it.
LOCK='exec 9> ~/runs/launch.lock && flock -n 9'
UNLOCK='flock -u 9; exec 9>&-'

USER_NAME=""
need_user() {
   if [ "$KIND" = ssh ]; then
      USER_NAME="$HOST_USER"
      return
   fi
   if ! USER_NAME="$(gcloud compute os-login describe-profile --project "$PROJECT" \
                        --format='value(posixAccounts[0].username)' 2> "$GCLOUD_ERR")"; then
      if gcloud_expired; then
         session_expired
      fi
      cat "$GCLOUD_ERR" >&2
      exit 1
   fi
}
remote() { ssh "${SSH_OPTS[@]}" "$USER_NAME@$HOST" "$1"; }

#  Stop the VM unless another run holds it: collecting an old result
#  must not stop someone else's run.
stop_if_idle() {
   local held
   if [ "$KIND" = ssh ]; then
      return
   fi
   held="$(remote "if $BUSY; then echo busy; fi" 2> /dev/null || echo unreachable)"
   if [ -z "$held" ]; then
      vm_stop
   else
      echo "remote-check: $VM is ${held}; not stopped"
   fi
}

#  The log of the run of $SHA, with retries over a network that may come
#  and go.
fetch_log() {
   local i
   for i in 1 2 3 4 5; do
      remote "cat ~/runs/$SHA.log" > remote-check.log 2> /dev/null && return 0
      sleep 20
   done
   echo "remote-check: could not read the log from $VM" >&2
   return 1
}

#  The kind of the run of $SHA (~/runs/$SHA.targets), "none" when the VM
#  has no such file; false after five failures to reach the VM.
fetch_targets() {
   local i t
   for i in 1 2 3 4 5; do
      if t="$(remote "if [ -e ~/runs/$SHA.targets ]; then cat ~/runs/$SHA.targets; else echo none; fi" 2> /dev/null)"; then
         printf '%s\n' "$t"
         return 0
      fi
      sleep 20
   done
   return 1
}

#  The check of the free space (#276) to the VM, for this launch: the
#  launcher's own copy, so that a commit older than it is checked too,
#  under a name of this launch's own (~/runs/$GUARD), which no other
#  launch can overwrite while this run reads it; the run removes it when
#  it ends. A launch that cannot send it does not start.
send_space_guard() {
   if ! remote "mkdir -p ~/runs && cat > ~/runs/$GUARD" < scripts/space-guard.sh 2> /dev/null; then
      echo "remote-check: could not send scripts/space-guard.sh to $VM; nothing was started" >&2
      stop_if_idle
      exit 1
   fi
}

#  The run's use of the disk, from its log, on the terminal.
space_lines() {
   grep '^space: ' remote-check.log 2> /dev/null | sed 's/^/remote-check: /'
}

#  Wait for the detached run of $SHA and post its result. Every failure
#  to reach the VM (the laptop asleep, the network gone) is retried.
collect() {
   echo "remote-check: waiting for the run of ${SHA:0:12} (checked every $POLL s)"
   waiting "--collect ${SHA:0:12}"
   local state result targets
   while true; do
      state="$(vm_status)"
      if [ "$state" = EXPIRED ]; then
         session_expired
      fi
      if [ "$state" = "TERMINATED" ]; then
         #  The run ended and the VM shut itself down, or the VM was
         #  stopped under it: start it to read what is on its disk.
         vm_start
      fi
      if [ "$state" = "RUNNING" ] || [ "$state" = "TERMINATED" ]; then
         #  The worker writes the result, then removes ~/runs/current:
         #  the result is read again after the test of the worker, so
         #  that a run that ends between the two is not taken for lost
         #  (#286). The launch answers once the worker has written
         #  ~/runs/commit.pid.
         result="$(remote "if [ -e ~/runs/$SHA.done ]; then cat ~/runs/$SHA.done;
                           elif [ \"\$(cat ~/runs/current 2> /dev/null)\" = $SHA ] && { pgrep -f '[m]ake check' > /dev/null || $COMMIT_ALIVE; }; then echo running;
                           elif [ -e ~/runs/$SHA.done ]; then cat ~/runs/$SHA.done;
                           else echo lost; fi" 2> /dev/null || echo unreachable)"
         case "$result" in
            running|unreachable) ;;
            lost)
               fetch_log || true
               remote "if [ \"\$(cat ~/runs/current 2> /dev/null)\" = $SHA ]; then rm -f ~/runs/current ~/runs/commit.pid; fi" 2> /dev/null || true
               post_status error "make check of this commit was lost on $VM; run remote-check.sh again"
               stop_if_idle
               exit 1 ;;
            [0-9]*\ [0-9]*)
               local code minutes rid
               read -r code minutes rid <<< "$result"
               if [ -n "$LAUNCH_ID" ] && [ "${rid:-}" != "$LAUNCH_ID" ]; then
                  #  Identifiers begin with the date and time of the
                  #  launch in UTC, so they sort in the order of the
                  #  launches.
                  if [[ "${rid:-}" > "$LAUNCH_ID" ]]; then
                     #  A later launch of the same commit replaced this
                     #  one; its own collector posts the status.
                     #  The VM may have been started again to read the
                     #  result: it is stopped if nothing runs on it.
                     echo "remote-check: a later launch ($rid) replaced this one on $VM; its collector posts the status" >&2
                     stop_if_idle
                     exit 1
                  fi
                  #  An earlier run's result: this launch was not
                  #  confirmed and did not replace it.
                  post_status error "the launch on $VM was not confirmed and its result there is an earlier run's; run remote-check.sh again"
                  stop_if_idle
                  exit 1
               fi
               local logged=yes
               fetch_log || logged=no
               #  What the run was (ADR 0088), from ~/runs/<commit>.targets;
               #  "none" when the VM has no such file, which is an error
               #  (describe_result). A VM that cannot be reached is not a
               #  missing file: nothing is posted.
               if ! targets="$(fetch_targets)"; then
                  if [ "$(vm_status)" = EXPIRED ]; then
                     session_expired
                  fi
                  echo "remote-check: the run of ${SHA:0:12} ended with status $code but its kind could not be read from $VM; run --collect again" >&2
                  exit 1
               fi
               stop_if_idle
               local step=""
               if [ "$logged" = yes ]; then
                  step="$(grep '^=== ' remote-check.log | tail -1 | sed 's/^=== \([a-z-]*\).*/\1/')"
               fi
               describe_result "$code" "$minutes" "$targets" "$logged" "$step" "$VM"
               space_lines
               post_status "$RESULT_STATE" "$RESULT_DESC"
               if [ "$RESULT_STATE" = success ]; then
                  echo "remote-check: make ${targets%% *} passed (remote-check.log)"
                  exit 0
               fi
               echo "remote-check: the run did not pass: $RESULT_DESC (remote-check.log)" >&2
               exit 1 ;;
            *) ;;   # an answer cut short: ask again
         esac
      fi
      sleep "$POLL"
   done
}

MODE=commit
FULL=""
#  Set by a commit launch; empty for --collect, which takes the result
#  on the VM whatever launch made it.
LAUNCH_ID=""
case "${1:-}" in
   --full)      FULL=yes; shift ;;
   --digest)    MODE=digest; shift ;;
   --collect)   MODE=collect; shift ;;
   --tree)      MODE=tree; shift ;;
   --tree-collect) MODE=tree-collect; shift ;;
   "")          ;;
   -*)          echo "usage: scripts/remote-check.sh [--full] [commit] | --digest [commit] | --collect [commit] | --tree [target...] | --tree-collect [run]" >&2
                exit 2 ;;
   *)           ;;
esac

#  The collectors pick up a run that exists: an expired session there
#  is status 4 from the first call of gcloud on, not "nothing started".
case "$MODE" in
   collect)      waiting "--collect${1:+ $1}" ;;
   tree-collect) waiting "--tree-collect${1:+ $1}" ;;
esac
if [ "$MODE" != digest ]; then
   need_user
fi

#  The inputs of the SPARK proof of a commit (ADR 0088): every file gnatprove reads,
#  each with its git object hash, one per line. The source directories
#  are read from the project file, so that a new one cannot be missed;
#  config/ is generated by Alire from alire.toml and alire.lock and is
#  not in the repository, which the line "generated" records. The other
#  project files of the repository are the known ones below, which the
#  proof does not read; any other makes the listing fail. Fails, with
#  the reason on stderr, when the project file uses an attribute or a
#  form the list does not cover: then the proof runs.
KNOWN_OTHER_GPR="cli/longfellow_verify.gpr tests/longfellow_spark_tests.gpr tests/relation/relation_cases.gpr tests/checker/checker_census.gpr"

#  The Source_Dirs of the project file on stdin, one per line without
#  the trailing slash. Every entry must be a string literal without a
#  wildcard: a variable, a concatenation or a pattern is a form the
#  list cannot follow, and the function fails with the reason.
gpr_source_dirs() {
   local raw entry n=0
   local text
   text="$(grep -v '^ *--')"
   n="$(printf '%s\n' "$text" | grep -c 'for Source_Dirs use')"
   if [ "$n" -ne 1 ]; then
      echo "longfellow_spark.gpr has $n Source_Dirs declarations; the list follows exactly one" >&2
      return 1
   fi
   if printf '%s\n' "$text" | grep -q -E '^[[:space:]]*case[[:space:]]'; then
      echo "longfellow_spark.gpr has a case statement; the list cannot follow a conditional project" >&2
      return 1
   fi
   raw="$(printf '%s\n' "$text" | tr '\n' ' ' \
      | sed -n 's/.*for Source_Dirs use (\([^)]*\)).*/\1/p')"
   if [ -z "$raw" ]; then
      echo "no Source_Dirs in longfellow_spark.gpr" >&2; return 1
   fi
   printf '%s\n' "$raw" | tr ',' '\n' | while read -r entry; do
      case "$entry" in
         '"'*'"') entry="${entry#\"}"; entry="${entry%\"}" ;;
         *) echo "a Source_Dirs entry that is not a string literal: $entry" >&2; exit 1 ;;
      esac
      case "$entry" in
         *'*'*|'') echo "a Source_Dirs entry the list cannot follow: \"$entry\"" >&2; exit 1 ;;
      esac
      echo "${entry%/}"
   done
}

spark_inputs() {  # commit
   local c="$1" gpr dirs d f steps
   gpr="$(git show "$c:longfellow_spark.gpr" 2> /dev/null)" || {
      echo "no longfellow_spark.gpr in $c" >&2; return 1; }
   echo "longfellow_spark.gpr $(git rev-parse "$c:longfellow_spark.gpr")"
   if printf '%s\n' "$gpr" | grep -v '^ *--' \
         | grep -q -E 'Source_Files|Excluded_Source|Source_List_File|Configuration_Pragmas'; then
      echo "longfellow_spark.gpr uses an attribute the proof inputs do not cover" >&2
      return 1
   fi
   #  The projects it withs: Alire crates by name (pinned by alire.lock),
   #  or the project Alire generates under config/ (from alire.toml and
   #  alire.lock); any other path is a project the list does not follow.
   for f in $(printf '%s\n' "$gpr" | grep -v '^ *--' | sed -n 's/^ *with *"\([^"]*\)".*/\1/p'); do
      case "$f" in
         config/*) ;;
         */*|*.gpr) echo "longfellow_spark.gpr withs a project the proof inputs do not follow: $f" >&2; return 1 ;;
         *) ;;
      esac
   done
   dirs="$(printf '%s\n' "$gpr" | gpr_source_dirs)" || return 1
   for d in $dirs; do
      if [ "$d" = config ]; then
         echo "config/ generated"
      elif git cat-file -e "$c:$d" 2> /dev/null; then
         echo "$d/ $(git rev-parse "$c:$d")"
      else
         echo "a source directory not in the repository: $d" >&2; return 1
      fi
   done
   for f in alire.toml scripts/prove-partitions.txt; do
      git cat-file -e "$c:$f" 2> /dev/null || { echo "no $f in $c" >&2; return 1; }
      echo "$f $(git rev-parse "$c:$f")"
   done
   #  The lockfile is not in the repository today (the pins are exact in
   #  alire.toml); it counts if it ever is, at either place Alire has
   #  kept it (alire/alire.lock since Alire 2, alire.lock before).
   for f in alire/alire.lock alire.lock; do
      if git cat-file -e "$c:$f" 2> /dev/null; then
         echo "$f $(git rev-parse "$c:$f")"
      fi
   done
   for f in $(git ls-tree -r --name-only "$c" | grep -E '\.(adc|gpr)$'); do
      case "$f" in
         longfellow_spark.gpr) ;;
         *.adc) echo "$f $(git rev-parse "$c:$f")" ;;
         *) case " $KNOWN_OTHER_GPR " in
               *" $f "*) ;;
               *) echo "a project file the proof inputs do not know: $f" >&2; return 1 ;;
            esac ;;
      esac
   done
   echo "gnatprove-lines $( { git show "$c:scripts/check.sh"; git show "$c:Makefile"; } \
      | gnatprove_lines | shasum -a 256 | cut -d' ' -f1)"
   steps="$(proof_steps "$c")" || return 1
   echo "proof-steps $steps"
}

#  The steps of the proof of a commit (#238): a change to them can change
#  what a gate proves without changing a gnatprove line. The text, comment
#  lines dropped, of the functions of scripts/check.sh that run the SPARK
#  proof and its audit; of the branches all and reuse of its dispatch,
#  which give the order of the steps; and of the Makefile's rules of
#  check and of the check-reuse targets. Fails when one is not found, so
#  that the proof runs.
PROOF_FUNCTIONS="clean_session prove_summary do_prove do_audit"
PROOF_BRANCHES="all) reuse|reuse-spark|reuse-lean)"
PROOF_RULES="check check-reuse check-reuse-spark check-reuse-lean"
proof_steps() {  # commit
   local c="$1" check make x part text=""
   check="$(git show "$c:scripts/check.sh" 2> /dev/null)" \
      || { echo "no scripts/check.sh in $c" >&2; return 1; }
   make="$(git show "$c:Makefile" 2> /dev/null)" \
      || { echo "no Makefile in $c" >&2; return 1; }
   for x in $PROOF_FUNCTIONS; do
      part="$(printf '%s\n' "$check" | sed -n "/^$x() {\$/,/^}\$/p")"
      [ -n "$part" ] || { echo "no function $x in scripts/check.sh of $c" >&2; return 1; }
      text+="$part"$'\n'
   done
   for x in $PROOF_BRANCHES; do
      part="$(printf '%s\n' "$check" \
         | awk -v h="   $x" '$0 == h { p = 1 } p { print } p && /^      ;;$/ { exit }')"
      [ -n "$part" ] || { echo "no branch $x in scripts/check.sh of $c" >&2; return 1; }
      text+="$part"$'\n'
   done
   if printf '%s\n' "$make" | grep -q -E 'RECIPEPREFIX|^[[:space:]]*(-?include|sinclude|ifeq|ifneq|ifdef|ifndef|else|endif|define|endef)([[:space:]]|$)'; then
      echo "the Makefile of $c uses a directive whose rules are not read" >&2; return 1
   fi
   for x in $PROOF_RULES; do
      part="$(printf '%s\n' "$make" | make_rules "$x")" \
         || { echo "no rule $x in the Makefile of $c" >&2; return 1; }
      text+="$part"$'\n'
   done
   printf '%s' "$text" | grep -v -E '^[[:space:]]*#' | shasum -a 256 | cut -d' ' -f1
}

#  Every rule of a Makefile, on standard input, whose target list holds
#  the target given, with its recipe, as make reads it: a recipe goes on
#  across blank lines and comment lines, and a line ending in a
#  backslash goes on into the next one. Blank and comment lines after
#  the last line of a recipe are left out. Fails when there is no rule.
make_rules() {  # target
   awk -v t="$1" '
      p && (c || /^\t/) { printf "%s", b; b = ""; print; c = /\\$/; next }
      p && (/^[[:space:]]*$/ || /^[[:space:]]*#/) { b = b $0 "\n"; next }
      { p = 0; b = "" }
      !/^\t/ && (i = index($0, ":")) > 0 && substr($0, i + 1, 1) != "=" \
         && substr($0, i + 1, 2) != ":=" && substr($0, i + 1, 3) != "::=" {
         k = split(substr($0, 1, i - 1), w, /[[:space:]]+/); h = 0
         for (j = 1; j <= k; j++) if (w[j] == t) h = 1
         if (h && index(substr($0, 1, i - 1), "=") == 0) { p = 1; n++; print; c = /\\$/ }
      }
      END { if (!n) exit 1 }'
}

#  The inputs of the Lean proofs of a commit (ADR 0091): the tree of
#  lean/ (the Lake project, its pinned toolchain and Mathlib, the
#  sources and the scripts the step runs), the committed vectors the
#  step compares with the model's output, and the text of the step, the
#  function do_lean of scripts/check.sh without its comment lines: the
#  step takes minutes, so any change to it runs it again. Fails for a
#  commit without lean/ or without the step: there is nothing to reuse.
LEAN_VECTORS=tests/vectors/lean_gf2_128.txt
lean_inputs() {  # commit
   local c="$1" step
   git cat-file -e "$c:lean" 2> /dev/null || { echo "no lean/ in $c" >&2; return 1; }
   echo "lean/ $(git rev-parse "$c:lean")"
   if git cat-file -e "$c:$LEAN_VECTORS" 2> /dev/null; then
      echo "$LEAN_VECTORS $(git rev-parse "$c:$LEAN_VECTORS")"
   else
      echo "$LEAN_VECTORS absent"
   fi
   step="$(git show "$c:scripts/check.sh" 2> /dev/null \
      | sed -n '/^do_lean() {$/,/^}$/p' | grep -v -E '^[[:space:]]*#')"
   if [ -z "$step" ]; then
      echo "no step lean (do_lean) in scripts/check.sh of $c" >&2; return 1
   fi
   echo "lean-step $(printf '%s\n' "$step" | shasum -a 256 | cut -d' ' -f1)"
}

#  The gnatprove command lines of the text on stdin: continuation lines
#  (a backslash at the end) joined first, so that an option on a line of
#  its own counts, comment lines dropped. The assignments of the arrays
#  of flags that a gnatprove line expands (partition_flags, cache_flags
#  in scripts/check.sh) count too: their options are on another line.
gnatprove_lines() {
   sed -e ':a' -e '/\\$/N; s/\\\n//; ta' | grep -v -E '^[[:space:]]*#' \
      | grep -E 'gnatprove|^[[:space:]]*[a-z_]+_flags='
}

#  The digest of the inputs of one prover (spark or lean) of a commit;
#  fails as spark_inputs or lean_inputs.
digest_of() {  # spark|lean, commit
   local l
   l="$("$1_inputs" "$2")" || return 1
   printf '%s\n' "$l" | shasum -a 256 | cut -d' ' -f1
}

#  The proved ancestors of $SHA, one per prover: the first commit of the
#  walk whose SPARK digest is $SPARK_DIGEST, and the first whose Lean
#  digest is $LEAN_DIGEST, each with its status `prove` success; "-"
#  for none within 200 commits, or when the digest is empty (the inputs
#  could not be listed). Prints "<SPARK base> <Lean base>".
#  The walk is topological (children before parents) over every parent
#  of a merge, not the first parents only: the proved head of a branch
#  is the second parent of its merge into main, and a walk along the
#  first parents would miss every one of them. The walk starts from
#  every parent of $SHA ($SHA^@), since $SHA may itself be a merge whose
#  proved head is its second parent. A status `prove` that is success
#  means both proofs of that commit hold, proved there or reused: a
#  reused status names the commit it rests on, and each chain ends at a
#  proof from scratch.
proved_bases() {
   local c sd ld sb=- lb=-
   for c in $(git rev-list --topo-order --max-count=200 "$SHA^@" 2> /dev/null); do
      if { [ "$sb" != - ] || [ -z "$SPARK_DIGEST" ]; } && { [ "$lb" != - ] || [ -z "$LEAN_DIGEST" ]; }; then
         break
      fi
      sd=""; ld=""
      if [ "$sb" = - ] && [ -n "$SPARK_DIGEST" ]; then
         sd="$(digest_of spark "$c" 2> /dev/null)" || sd=""
         [ "$sd" = "$SPARK_DIGEST" ] || sd=""
      fi
      if [ "$lb" = - ] && [ -n "$LEAN_DIGEST" ]; then
         ld="$(digest_of lean "$c" 2> /dev/null)" || ld=""
         [ "$ld" = "$LEAN_DIGEST" ] || ld=""
      fi
      [ -n "$sd" ] || [ -n "$ld" ] || continue
      #  The combined status gives the latest state of each context,
      #  whatever the number of statuses; the list of statuses comes in
      #  pages of 30, newest first, and a later page would be missed.
      if [ "$(gh api "repos/$(repo)/commits/$c/status" \
                --jq "[.statuses[] | select(.context == \"$CONTEXT\")][0].state" 2> /dev/null)" = success ]; then
         if [ -n "$sd" ]; then sb="$c"; fi
         if [ -n "$ld" ]; then lb="$c"; fi
      fi
   done
   echo "$sb $lb"
}

#  The digests of $SHA in SPARK_DIGEST and LEAN_DIGEST, each empty when
#  its inputs cannot be listed (the reason on stderr), and, unless
#  QUIET is set, each list printed under its name.
SPARK_DIGEST=""
LEAN_DIGEST=""
digests() {
   local kind inputs d
   for kind in spark lean; do
      d=""
      if inputs="$("${kind}_inputs" "$SHA")"; then
         d="$(printf '%s\n' "$inputs" | shasum -a 256 | cut -d' ' -f1)"
         if [ -z "${QUIET:-}" ]; then
            echo "$kind inputs:"
            printf '%s\n' "$inputs" | sed 's/^/   /'
            echo "$kind digest $d"
         fi
      fi
      if [ "$kind" = spark ]; then SPARK_DIGEST="$d"; else LEAN_DIGEST="$d"; fi
   done
}

#  What the bases mean, one line per prover; reads SPARK_DIGEST,
#  LEAN_DIGEST, SPARK_BASE, LEAN_BASE. $1 is "would run" or "runs".
report_bases() {
   if [ -z "$SPARK_DIGEST" ]; then
      echo "SPARK: the inputs cannot be listed: the SPARK proof $1"
   elif [ "$SPARK_BASE" != - ]; then
      echo "SPARK: inputs ${SPARK_DIGEST:0:12} proved at $SPARK_BASE: reused"
   else
      echo "SPARK: no proved ancestor with inputs ${SPARK_DIGEST:0:12} within 200 commits: the SPARK proof $1"
   fi
   if ! git cat-file -e "$SHA:lean" 2> /dev/null; then
      echo "Lean: no lean/ in this commit: no Lean proofs"
   elif [ -z "$LEAN_DIGEST" ]; then
      echo "Lean: the inputs cannot be listed: the Lean proofs $1"
   elif [ "$LEAN_BASE" != - ]; then
      echo "Lean: inputs ${LEAN_DIGEST:0:12} proved at $LEAN_BASE: reused"
   else
      echo "Lean: no proved ancestor with inputs ${LEAN_DIGEST:0:12} within 200 commits: the Lean proofs $1"
   fi
}

#  The target the machine runs for $SHA, in TARGET, and what it reuses,
#  in REUSE (the proved commit and the digest of each proof reused):
#  check, check-reuse (both reused), check-reuse-spark or
#  check-reuse-lean. A commit without lean/ has no Lean proofs, so the
#  reuse of its SPARK proof is check-reuse with one pair, as before the
#  two digests. The target must be one the commit's own Makefile has: a
#  commit older than the partial targets runs make check instead.
choose_target() {
   TARGET=check
   REUSE=""
   if [ "$SPARK_BASE" != - ] && ! git cat-file -e "$SHA:lean" 2> /dev/null; then
      TARGET=check-reuse
      REUSE="$SPARK_BASE $SPARK_DIGEST"
   elif [ "$SPARK_BASE" != - ] && [ "$LEAN_BASE" != - ]; then
      TARGET=check-reuse
      REUSE="$SPARK_BASE $SPARK_DIGEST $LEAN_BASE $LEAN_DIGEST"
   elif [ "$SPARK_BASE" != - ]; then
      TARGET=check-reuse-spark
      REUSE="$SPARK_BASE $SPARK_DIGEST"
   elif [ "$LEAN_BASE" != - ]; then
      TARGET=check-reuse-lean
      REUSE="$LEAN_BASE $LEAN_DIGEST"
   fi
   if [ "$TARGET" != check ] \
         && ! git show "$SHA:Makefile" 2> /dev/null | grep -q -E "^$TARGET:"; then
      echo "${SAY:-}the Makefile of ${SHA:0:12} has no target $TARGET: make check runs instead"
      TARGET=check
      REUSE=""
   fi
}

if [ "$MODE" = digest ]; then
   SHA="$(git rev-parse "${1:-HEAD}")"
   digests
   read -r SPARK_BASE LEAN_BASE <<< "$(proved_bases)"
   report_bases "would run"
   choose_target
   echo "make $TARGET would run"
   exit 0
fi

if [ "$MODE" = collect ]; then
   SHA="$(git rev-parse "${1:-HEAD}")"
   collect
fi

if [ "$MODE" = commit ]; then
   if [ -n "${1:-}" ]; then
      SHA="$(git rev-parse "$1")"
      if ! gh api --silent "repos/$(repo)/commits/$SHA" 2> /dev/null; then
         echo "remote-check: ${SHA:0:12} is not on GitHub; push it first" >&2
         exit 2
      fi
   else
      commit_preconditions
   fi
   #  What the VM runs (ADR 0088): make check, or, when an ancestor
   #  proved the same inputs of one prover or of both, make
   #  check-reuse-spark, check-reuse-lean or check-reuse. The choice
   #  travels to the VM in ~/runs/<commit>.targets, with the proved
   #  commit and the digest of each proof reused, so that --collect
   #  reads it back.
   TARGET=check
   REUSE=""
   if [ -n "$FULL" ]; then
      echo "remote-check: --full: the SPARK and Lean proofs run from scratch"
   else
      QUIET=yes digests
      git fetch -q origin main 2> /dev/null || true
      read -r SPARK_BASE LEAN_BASE <<< "$(proved_bases)"
      report_bases runs | sed 's/^/remote-check: /'
      SAY="remote-check: " choose_target
      echo "remote-check: make $TARGET runs"
   fi
   #  Every target is spelt make "chec"k... so that no command line but
   #  the one of make itself matches the pattern [m]ake check of BUSY.
   MAKE_CMD='make "chec"k'"${TARGET#check}"
   #  This launch's identifier, written with the result: the collector
   #  of this launch accepts only its own result, never an earlier
   #  run's of the same commit left on the VM.
   LAUNCH_ID="launch-$(date -u +%Y%m%d-%H%M%S)-$$"
   vm_start
   GUARD="space-guard-$LAUNCH_ID.sh"
   send_space_guard
   #  The run, detached from this connection: the VM's own clone at
   #  exactly this commit (untracked files go, ignored ones such as the
   #  toolchain state of alire/ and the build stay), make check, the
   #  exit code and the minutes in ~/runs/<commit>.done, then the VM
   #  powers itself off five minutes later unless REMOTE_CHECK_KEEP is
   #  set here. A plain wait then poweroff, not shutdown -h +N, which
   #  refuses ssh logins in its last minutes: the script reads the
   #  result within a minute and stops the VM itself. A run started in
   #  those five minutes first cancels the pending poweroff. The log
   #  starts with the tools' versions (scripts/tool-versions.sh, when the
   #  commit has it).
   if [ -n "$KEEP" ]; then OFF=true; else OFF='echo $$ > ~/runs/off.pid; sleep 300 && sudo poweroff'; fi
   launched="$(remote "mkdir -p ~/runs
      $LOCK || { echo busy launching; exit 0; }
      if $BUSY; then $UNLOCK; echo busy \$(cat ~/runs/current 2> /dev/null); exit 0; fi
      if [ -e ~/runs/off.pid ]; then kill \$(cat ~/runs/off.pid) 2> /dev/null; rm -f ~/runs/off.pid; fi
      echo $SHA > ~/runs/current
      $UNLOCK
      rm -f ~/runs/$SHA.done ~/runs/$SHA.log
      echo '$TARGET $REUSE' > ~/runs/$SHA.targets
      cd ~/longfellow-spark && git fetch -q origin && git checkout -q -f --detach $SHA || { rm -f ~/runs/current; echo fetch-failed; exit 0; }
      if [ -x scripts/clean-checkout.sh ]; then scripts/clean-checkout.sh . $SHA > /dev/null 2>&1; else git clean -q -fd && [ \"\$(git rev-parse HEAD)\" = $SHA ] && git diff --quiet HEAD && [ -z \"\$(git ls-files --others --exclude-standard)\" ]; fi || { rm -f ~/runs/current; echo not-clean; exit 0; }
      nohup setsid bash -c 'echo \$\$ \$(cat /proc/sys/kernel/random/boot_id) > ~/runs/commit.pid; start=\$(date +%s); ([ -x scripts/tool-versions.sh ] && LONGFELLOW_UPSTREAM=\$HOME/upstream scripts/tool-versions.sh; bash ~/runs/$GUARD start $MIN_FREE_MB ~/runs/$SHA.space \$\$ $TARGET && { time env LONGFELLOW_UPSTREAM=\$HOME/upstream $MAKE_CMD; c=\$?; bash ~/runs/$GUARD end ~/runs/$SHA.space; exit \$c; }) > ~/runs/$SHA.log 2>&1; code=\$?; rm -f ~/runs/$GUARD; echo \"\$code \$(( (\$(date +%s) - start + 59) / 60 )) $LAUNCH_ID\" > ~/runs/$SHA.done; rm -f ~/runs/current ~/runs/commit.pid; $OFF' > /dev/null 2>&1 < /dev/null &
      for i in \$(seq 50); do [ -s ~/runs/commit.pid ] && break; sleep 0.1; done
      echo started" 2> /dev/null || echo unreachable)"
   case "$launched" in
      started)
         case "$TARGET" in
            check)             post_status pending "make check running on $VM" ;;
            check-reuse)
               if [ "$LEAN_BASE" != - ] && git cat-file -e "$SHA:lean" 2> /dev/null; then
                  post_status pending "make check-reuse running on $VM, SPARK reused from ${SPARK_BASE:0:7}, Lean from ${LEAN_BASE:0:7}"
               else
                  post_status pending "make check-reuse running on $VM, the proof reused from ${SPARK_BASE:0:7}"
               fi ;;
            check-reuse-spark) post_status pending "make check-reuse-spark running on $VM, SPARK reused from ${SPARK_BASE:0:7}" ;;
            check-reuse-lean)  post_status pending "make check-reuse-lean running on $VM, Lean reused from ${LEAN_BASE:0:7}" ;;
         esac ;;
      busy*)
         echo "remote-check: $VM is already checking ${launched#busy }; wait for it, or --collect it" >&2
         exit 2 ;;
      *started*|unreachable)
         #  The answer was lost, not necessarily the run: the collector
         #  reads the state, and posts error if the run is not there.
         echo "remote-check: no answer from the launch; reading the state of $VM" >&2 ;;
      *)
         #  fetch-failed or not-clean: the run did not start.
         post_status error "make $TARGET could not start on $VM (${launched:0:40}); run remote-check.sh again" || true
         echo "remote-check: could not start the run on $VM: $launched" >&2
         stop_if_idle
         exit 1 ;;
   esac
   collect
fi

#  Every tree run has its own identifier, $RUN: its log, result and
#  targets are ~/runs/$RUN.log, .done and .targets on the VM, so that a
#  collector reads its own run and no later one. ~/runs/tree.last names
#  the latest run for --tree-collect.
#
#  The results of each run are kept (#264): when the run ends, the
#  .spark files and gnatprove.out that it wrote (newer than its
#  .targets) are copied to ~/runs/$RUN.gnatprove/, which no later run's
#  gnatprove --clean reaches; the latest 20 such copies stay. The
#  collector fetches them to remote-check-results.tgz.
#
#  A run is marked ~/runs/$RUN.uncollected when it ends, and the
#  collector removes the mark once it has read the log (or reported the
#  run lost). --tree does not start while the latest tree run carries
#  the mark: a sequence of tree runs stops at the first collection that
#  fails, and the results of the run not collected stay to be read with
#  --tree-collect. The commit runs of the gate are not held back.

#  The log of the tree run, with retries; false if it cannot be read.
fetch_tree_log() {
   local i
   for i in 1 2 3 4 5; do
      remote "cat ~/runs/$RUN.log" > remote-check.log 2> /dev/null && return 0
      sleep 20
   done
   echo "remote-check: could not read the log of $RUN from $VM" >&2
   return 1
}

#  The results kept for the tree run, if it has any, to
#  remote-check-results.tgz; an earlier run's file goes first. True when
#  they were fetched or the run kept none; false when they could not be
#  fetched, so that the run is not counted as collected.
fetch_tree_results() {
   local kept
   rm -f remote-check-results.tgz
   kept="$(remote "if [ -e ~/runs/$RUN.keep-failed ]; then echo failed; elif [ -d ~/runs/$RUN.gnatprove ]; then echo yes; else echo no; fi" 2> /dev/null || true)"
   if [ "$kept" = failed ]; then
      echo "remote-check: the machine could not keep the proof results of $RUN; they are in ~/remote-check/obj on $VM until the next tree run" >&2
      return 1
   fi
   case "$kept" in
      no)
         return 0 ;;
      yes)
         if remote "cd ~/runs && tar czf - $RUN.gnatprove" > remote-check-results.tgz 2> /dev/null \
               && tar tzf remote-check-results.tgz > /dev/null 2>&1; then
            echo "remote-check: the proof results of $RUN in remote-check-results.tgz, and on $VM in ~/runs/$RUN.gnatprove"
            return 0
         fi ;;
   esac
   rm -f remote-check-results.tgz
   echo "remote-check: could not fetch the proof results of $RUN; they stay on $VM in ~/runs/$RUN.gnatprove: scripts/remote-check.sh --tree-collect $RUN" >&2
   return 1
}

#  Wait for the detached tree run $RUN, fetch its log and report. Every
#  failure to reach the VM is retried, as in collect.
collect_tree() {
   echo "remote-check: waiting for the tree run $RUN (checked every $POLL s)"
   waiting "--tree-collect $RUN"
   local state result logged targets
   while true; do
      state="$(vm_status)"
      if [ "$state" = EXPIRED ]; then
         session_expired
      fi
      if [ "$state" = "TERMINATED" ]; then
         vm_start
      fi
      if [ "$state" = "RUNNING" ] || [ "$state" = "TERMINATED" ]; then
         #  The tests follow the worker's steps in its order (#286): it
         #  writes ~/runs/tree.pid, then removes the reservation; it
         #  writes the result, then removes ~/runs/current and
         #  ~/runs/tree.pid. A step taken between two tests is seen by
         #  the next one, so a run that is starting, running or ending
         #  is never taken for lost.
         result="$(remote "if [ -e ~/runs/$RUN.done ]; then cat ~/runs/$RUN.done;
                           elif [ -n \"\$(find ~/runs/tree.reserved -maxdepth 1 -name $RUN -mmin -30 2> /dev/null)\" ]; then echo running;
                           elif [ \"\$(cat ~/runs/current 2> /dev/null)\" = $RUN ] && read -r p b < ~/runs/tree.pid && [ \"\$b\" = \"\$(cat /proc/sys/kernel/random/boot_id)\" ] && kill -0 \$p 2> /dev/null; then echo running;
                           elif [ -e ~/runs/$RUN.done ]; then cat ~/runs/$RUN.done;
                           else echo lost; fi" 2> /dev/null || echo unreachable)"
         case "$result" in
            running|unreachable) ;;
            lost)
               fetch_tree_log || true
               #  Its own markers only: another run's stay.
               remote "if [ \"\$(cat ~/runs/current 2> /dev/null)\" = $RUN ]; then rm -f ~/runs/current ~/runs/tree.pid; fi
                       if [ -e ~/runs/tree.reserved/$RUN ]; then rm -rf ~/runs/tree.reserved; fi
                       rm -f ~/runs/$RUN.uncollected" 2> /dev/null || true
               stop_if_idle
               echo "remote-check: the tree run $RUN was lost on $VM (remote-check.log)" >&2
               exit 1 ;;
            [0-9]*\ [0-9]*)
               logged=yes
               fetch_tree_log || logged=no
               targets="$(remote "cat ~/runs/$RUN.targets 2> /dev/null" || true)"
               local fetched=yes
               fetch_tree_results || fetched=no
               local cleared=no i
               if [ "$logged" = yes ] && [ "$fetched" = yes ]; then
                  for i in 1 2 3 4 5; do
                     if [ "$(remote "rm -f ~/runs/$RUN.uncollected && [ ! -e ~/runs/$RUN.uncollected ] && echo cleared" 2> /dev/null)" = cleared ]; then
                        cleared=yes
                        break
                     fi
                     sleep "$POLL"
                  done
               fi
               stop_if_idle
               if [ "$logged" = no ]; then
                  echo "remote-check: make $targets ended with status ${result%% *}, log not read" >&2
                  exit 1
               fi
               if [ "$fetched" = no ]; then
                  echo "remote-check: make $targets ended with status ${result%% *}, its proof results not fetched" >&2
                  exit 1
               fi
               if [ "$cleared" = no ]; then
                  echo "remote-check: make $targets ended with status ${result%% *} and was collected, but its mark on $VM could not be cleared: scripts/remote-check.sh --tree-collect $RUN" >&2
                  exit 1
               fi
               space_lines
               if [ "${result%% *}" = 75 ] && grep -q '^space: .*the run does not start' remote-check.log; then
                  echo "remote-check: make $targets did not start: too little free space on $VM (remote-check.log)" >&2
                  exit 1
               fi
               if [ "${result%% *}" = 0 ]; then
                  echo "remote-check: make $targets passed in ${result##* } min (remote-check.log)"
                  exit 0
               fi
               echo "remote-check: make $targets FAILED after ${result##* } min (remote-check.log)" >&2
               exit 1 ;;
            *) ;;
         esac
      fi
      sleep "$POLL"
   done
}

if [ "$MODE" = tree-collect ]; then
   vm_start
   RUN="${1:-$(remote 'cat ~/runs/tree.last 2> /dev/null' || true)}"
   if [ -z "$RUN" ]; then
      echo "remote-check: no tree run to collect on $VM" >&2
      stop_if_idle
      exit 1
   fi
   collect_tree
fi

#  --tree: the working tree copied, make detached, posts nothing.
#  The rsync below reads the root .gitignore alone, with --exclude-from,
#  and a negated pattern (!) means something else to rsync: a tree with
#  another .gitignore, tracked or not (listed under the root rules alone,
#  so that one ignoring itself, as a venv's does, is found too), or a
#  negated pattern is refused here, before anything starts, rather than
#  have the rsync send or delete what it should not.
if [ -n "$(git ls-files --cached --others --exclude-from=.gitignore -- '*.gitignore' ':!.gitignore')" ] \
      || grep -q '^!' .gitignore; then
   echo "remote-check: a .gitignore other than the root one, or a negated pattern; --tree reads the root .gitignore alone" >&2
   exit 2
fi
RUN="tree-$(date +%Y%m%d-%H%M%S)-$$"
vm_start
remote "mkdir -p ~/remote-check ~/runs"
#  Reserve the VM before the copy: mkdir is atomic, and the reservation
#  counts as busy for both modes until the run starts. A pending
#  poweroff of an earlier run is cancelled here, before the copy, and
#  markers left by a lost run (BUSY is false, so they are stale) go.
reserved="$(remote "$LOCK || { echo busy launching; exit 0; }
   if $BUSY; then $UNLOCK; echo busy \$(cat ~/runs/current 2> /dev/null); exit 0; fi
   last=\$(cat ~/runs/tree.last 2> /dev/null)
   if [ -n \"\$last\" ] && [ -e ~/runs/\$last.uncollected ]; then $UNLOCK; echo uncollected \$last; exit 0; fi
   find ~/runs -maxdepth 1 -name tree.reserved -mmin +30 -exec rm -rf {} +
   if mkdir ~/runs/tree.reserved 2> /dev/null; then
      touch ~/runs/tree.reserved/$RUN
      rm -f ~/runs/current ~/runs/tree.pid
      if [ -e ~/runs/off.pid ]; then kill \$(cat ~/runs/off.pid) 2> /dev/null; rm -f ~/runs/off.pid; fi
      $UNLOCK
      echo reserved
   else $UNLOCK; echo busy; fi" 2> /dev/null || echo unreachable)"
case "$reserved" in
   uncollected\ *)
      stop_if_idle
      echo "remote-check: the tree run ${reserved#uncollected } ended but was not collected; collect it first: scripts/remote-check.sh --tree-collect ${reserved#uncollected }" >&2
      exit 2 ;;
   reserved|busy*) ;;
   *) reserved=unreachable ;;
esac
if [ "$reserved" = unreachable ]; then
   #  The reservation may have been made: release it if it is this
   #  run's, and stop the VM if nothing else holds it.
   remote "if [ -e ~/runs/tree.reserved/$RUN ]; then rm -rf ~/runs/tree.reserved; fi" 2> /dev/null || true
   stop_if_idle
   if [ "$KIND" = gcloud ]; then
      echo "remote-check: no answer from $VM while reserving it; if it is still running, stop it with gcloud compute instances stop $VM" >&2
   else
      echo "remote-check: no answer from $VM while reserving it" >&2
   fi
   exit 1
fi
if [ "$reserved" != reserved ]; then
   echo "remote-check: $VM is not free (${reserved}); wait for it" >&2
   exit 2
fi
#  Until the run starts, any exit releases the reservation and stops
#  the VM if nothing else holds it.
trap 'remote "if [ -e ~/runs/tree.reserved/$RUN ]; then rm -rf ~/runs/tree.reserved; fi" 2> /dev/null || true; stop_if_idle; cleanup' EXIT
#  What .gitignore ignores is neither sent nor deleted: the machine keeps
#  its own build, toolchain state and lean/.lake between tree runs, as
#  its clone does for the commit mode. The rules go in with
#  --exclude-from, which the receiving side applies to --delete too; a
#  dir-merge filter (:- .gitignore) keeps them from being sent only, and
#  both openrsync and rsync 3 then delete every ignored directory of the
#  destination (#218). --exclude-from reads the root .gitignore alone;
#  the check before the VM is reserved refuses a tree it cannot follow.
echo "remote-check: copying the working tree"
rsync -az --delete --exclude .git --exclude remote-check.log --exclude remote-check-results.tgz \
   --exclude-from=.gitignore -e "$SSH_STRING" ./ "$USER_NAME@$HOST:remote-check/"
#  The copy has no .git: what it was copied from, for the log of
#  prove-alone (scripts/check.sh).
if [ -n "$(git status --porcelain)" ]; then changes=", with uncommitted changes"; else changes=""; fi
printf 'tree %s, copied from commit %s%s\n' "$RUN" "$(git rev-parse HEAD)" "$changes" \
   | remote "cat > ~/remote-check/.tree-source"
TARGETS="${*:-check}"
if [ -n "${REMOTE_CHECK_CACHE:-}" ]; then
   #  Expanded on the VM, by the eval of the worker below.
   # shellcheck disable=SC2016
   CACHE_ENV='LONGFELLOW_PROOF_CACHE=$HOME/proof-cache'
   echo "remote-check: proof cache on (development run; not a proof that counts)"
else
   CACHE_ENV=''
fi
echo "remote-check: make $TARGETS on $VM, detached, as $RUN"
if [ -n "$KEEP" ]; then OFF=true; else OFF='echo $$ > ~/runs/off.pid; sleep 300 && sudo poweroff'; fi
#  The targets travel on stdin, so that their quoting reaches the VM's
#  shell as typed; the worker evaluates them as the attached mode did.
printf '%s\n' "$TARGETS" | remote "cat > ~/runs/$RUN.targets"
GUARD="space-guard-$RUN.sh"
send_space_guard
#  The reservation must still be this run's and unexpired, and no run of
#  the other mode may have started meanwhile.
launched="$(remote "{ [ -n \"\$(find ~/runs/tree.reserved -maxdepth 1 -name $RUN -mmin -30 2> /dev/null)\" ] && [ ! -e ~/runs/current ]; } || { echo reservation-lost; exit 0; }
   echo $RUN > ~/runs/current
   echo $RUN > ~/runs/tree.last
   cd ~/remote-check
   nohup setsid bash -c 'echo \$\$ \$(cat /proc/sys/kernel/random/boot_id) > ~/runs/tree.pid; rm -rf ~/runs/tree.reserved; start=\$(date +%s); ([ -x scripts/tool-versions.sh ] && LONGFELLOW_UPSTREAM=\$HOME/upstream scripts/tool-versions.sh; bash ~/runs/$GUARD start $MIN_FREE_MB ~/runs/$RUN.space \$\$ \$(cat ~/runs/$RUN.targets) && { time eval \"env LONGFELLOW_UPSTREAM=\$HOME/upstream $CACHE_ENV make \$(cat ~/runs/$RUN.targets)\"; c=\$?; bash ~/runs/$GUARD end ~/runs/$RUN.space; exit \$c; }) > ~/runs/$RUN.log 2>&1; code=\$?; rm -f ~/runs/$GUARD; echo \"exit \$code\" >> ~/runs/$RUN.log; kept=\$(find obj/development/gnatprove -maxdepth 1 \\( -name \"*.spark\" -o -name gnatprove.out \\) -newer ~/runs/$RUN.targets 2> /dev/null); if [ -n \"\$kept\" ]; then { mkdir -p ~/runs/$RUN.gnatprove && cp \$kept ~/runs/$RUN.gnatprove/; } || { touch ~/runs/$RUN.keep-failed; echo \"results not kept\" >> ~/runs/$RUN.log; }; fi; ls -dt ~/runs/tree-*.gnatprove 2> /dev/null | tail -n +21 | xargs rm -rf; touch ~/runs/$RUN.uncollected; echo \"\$code \$(( (\$(date +%s) - start + 59) / 60 ))\" > ~/runs/$RUN.done; rm -f ~/runs/current ~/runs/tree.pid; $OFF' > /dev/null 2>&1 < /dev/null &
   echo started" 2> /dev/null || echo unreachable)"
case "$launched" in
   started)
      trap cleanup EXIT ;;
   *started*|unreachable)
      #  The answer was lost, not necessarily the run: read the state.
      trap cleanup EXIT
      echo "remote-check: no answer from the launch; reading the state of $VM" >&2 ;;
   *)
      echo "remote-check: could not start the tree run on $VM: ${launched:-no answer}" >&2
      remote "if [ -e ~/runs/tree.reserved/$RUN ]; then rm -rf ~/runs/tree.reserved; fi" 2> /dev/null || true
      trap cleanup EXIT
      stop_if_idle
      exit 1 ;;
esac
collect_tree
