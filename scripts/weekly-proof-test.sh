#!/bin/bash
#  The tests of scripts/weekly-proof.sh (#254, #248), with no network and
#  no machine: a repository of its own with a local origin, and stand-ins
#  for gcloud, gh, git ls-remote, remote-check.sh and the notification.
#  The check (every item passing, with the time from which a gcloud
#  login lasts the proof, for a session of 16 hours and of 24; gcloud
#  failing, with what to do; a token without the scope repo; everything
#  failing), the choice of --scheduled by the day and the hour, and the
#  proof (the commit passed to --full, a failed proof, a run not started,
#  gcloud's session expired at the start or during the proof, a fetch
#  that fails). Run by the lint step of make check.

set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
SRC="$PWD"
T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT
fail() { echo "weekly-proof-test: $1" >&2; exit 1; }
G=(git -c user.name=test -c user.email=test@example.invalid -c commit.gpgsign=false)

#  The repository: the scripts the job runs, and remote-check.sh's
#  settings only. Its origin is a bare repository in $T.
mkdir -p "$T/src/scripts" "$T/bin" "$T/home/.ssh"
cp scripts/weekly-proof.sh scripts/upstream-watch.sh scripts/notify.sh "$T/src/scripts/"
printf '#!/bin/bash\nPROJECT=p\nZONE=z\nVM=vm\nKEY="$HOME/.ssh/key"\n' > "$T/src/scripts/remote-check.sh"
"${G[@]}" -C "$T/src" init -q -b main
"${G[@]}" -C "$T/src" add -A
"${G[@]}" -C "$T/src" commit -q -m one
"${G[@]}" clone -q --bare "$T/src" "$T/origin.git"
"${G[@]}" clone -q "$T/origin.git" "$T/clone"
R="$T/clone"
MAIN="$(git -C "$R" rev-parse HEAD)"

#  The stand-ins. gcloud records its arguments and fails when
#  $T/gcloud-fails exists; gh prints an answer with its headers, the
#  scopes of $T/gh-scopes and the JSON pretty-printed with the access of
#  $T/gh-push; git ls-remote prints a reading of upstream, or fails when
#  $T/upstream-fails exists;
#  remote-check.sh records its arguments and exits with $T/proof-status;
#  the notification appends its arguments to $T/notified.
cat > "$T/bin/gcloud" << EOF
#!/bin/bash
echo "\$*" >> "$T/gcloud-calls"
if [ -e "$T/gcloud-fails" ]; then
   echo "ERROR: (gcloud.compute.instances.describe) Reauthentication failed." >&2; exit 1
fi
echo TERMINATED
EOF
printf '#!/bin/bash\nprintf "HTTP/2.0 200 OK\\r\\nX-Oauth-Scopes: %%s\\r\\n\\r\\n{\\n  \\"permissions\\": {\\n    \\"push\\": %%s\\n  }\\n}\\n" "$(cat "%s/gh-scopes")" "$(cat "%s/gh-push")"\n' "$T" "$T" > "$T/bin/gh"
printf '#!/bin/bash\n[ -e "%s/upstream-fails" ] && exit 128\nprintf "%%s\\tHEAD\\n" %s\n' "$T" "$MAIN" > "$T/ls-remote"
# shellcheck disable=SC2016
printf '#!/bin/bash\necho "$*" > "%s/proved"\nexit "$(cat "%s/proof-status")"\n' "$T" "$T" > "$T/remote-check"
# shellcheck disable=SC2016
printf '#!/bin/bash\necho "$1 | $2" >> "%s/notified"\n' "$T" > "$T/notify"
chmod +x "$T/bin/gcloud" "$T/bin/gh" "$T/ls-remote" "$T/remote-check" "$T/notify"
printf '%s\tHEAD\n' "$MAIN" > "$T/refs.txt"
touch "$T/home/.ssh/key"
export PATH="$T/bin:$PATH" HOME="$T/home" NOTIFY_COMMAND="$T/notify" \
       UPSTREAM_WATCH_LS_REMOTE="$T/ls-remote" UPSTREAM_WATCH_REFS="$T/refs.txt" \
       WEEKLY_PROOF_REMOTE_CHECK="$T/remote-check"

reset() {
   rm -f "$T/notified" "$T/proved" "$T/gcloud-calls" "$T/gcloud-fails" "$T/upstream-fails"
   echo true > "$T/gh-push"
   echo "gist, repo, workflow" > "$T/gh-scopes"
   echo 0 > "$T/proof-status"
}
run() { out="$(cd "$R" && scripts/weekly-proof.sh "$@" 2>&1)"; status=$?; }

#  1. The check, every item passing: status 0, one notification, nothing
#  started.
reset
run --check
[ "$status" -eq 0 ] || fail "check: status $status, $out"
grep -q '^longfellow-spark: Weekly check passed' "$T/notified" || fail "check: no notification"
! grep -q FAILED <<< "$out" || fail "check: $out"
grep -q "^compute instances describe vm --zone z --project p" "$T/gcloud-calls" || fail "check: gcloud not asked to describe vm"
[ ! -e "$T/proved" ] || fail "check: a proof was started"
#  The proof ends about 700 minutes after 03:00 on Monday, at 14:40: a
#  session of 16 hours must start after 22:40 on Sunday, one of 24 after
#  14:40.
grep -q "ready; a gcloud login after Sunday 22:40 lasts the whole proof (session 16 h); otherwise the proof runs all the same and Monday's notification says how to collect it$" "$T/notified" \
   || fail "check: no login time for 16 h: $(cat "$T/notified")"
reset
WEEKLY_PROOF_SESSION_HOURS=24 run --check
grep -q "a gcloud login after Sunday 14:40 lasts the whole proof (session 24 h)" "$T/notified" \
   || fail "check: no login time for 24 h: $(cat "$T/notified")"

#  2. gcloud logged out: status 1, the notification says what to do.
reset
touch "$T/gcloud-fails"
run --check
[ "$status" -eq 1 ] || fail "gcloud: status $status"
grep -q 'Weekly check failed | gcloud: run gcloud auth login; a gcloud login after Sunday 22:40' "$T/notified" || fail "gcloud: $(cat "$T/notified")"
grep -q 'FAILED gcloud: ERROR: (gcloud.compute.instances.describe) Reauthentication failed.' <<< "$out" \
   || fail "gcloud: $out"

#  3. A token without the scope repo, on an account that may write:
#  status 1.
reset
echo "gist, read:org" > "$T/gh-scopes"
run --check
[ "$status" -eq 1 ] || fail "token: status $status"
grep -q 'Weekly check failed | gh: run gh auth login with the scope repo; ' "$T/notified" || fail "token: $(cat "$T/notified")"

#  4. Everything failing: the clone behind main, upstream not read, gh
#  without write access, no key. One notification names all five.
reset
touch "$T/gcloud-fails" "$T/upstream-fails"
echo false > "$T/gh-push"
rm "$T/home/.ssh/key"
"${G[@]}" clone -q "$T/origin.git" "$T/other"
"${G[@]}" -C "$T/other" commit -q --allow-empty -m two
git -C "$T/other" push -q origin main
run --check
[ "$status" -eq 1 ] || fail "all: status $status"
grep -q 'Weekly check failed | clone not at main (see the log); upstream not read; gcloud: run gcloud auth login; gh: run gh auth login with the scope repo; ssh key missing; ' "$T/notified" \
   || fail "all: $(cat "$T/notified")"
git -C "$R" checkout -q --detach origin/main
MAIN="$(git -C "$R" rev-parse HEAD)"
touch "$T/home/.ssh/key"

#  5. --scheduled: the check on Sunday evening and on Monday before
#  03:00; the proof on Monday at 03:00 and on a later day.
for now in "7 20" "1 02"; do
   reset
   WEEKLY_PROOF_NOW="$now" run --scheduled
   grep -q 'Weekly check passed' "$T/notified" || fail "scheduled $now: not the check"
   [ ! -e "$T/proved" ] || fail "scheduled $now: a proof was started"
done
for now in "1 03" "2 09"; do
   reset
   WEEKLY_PROOF_NOW="$now" run --scheduled
   [ -e "$T/proved" ] || fail "scheduled $now: no proof"
done

#  6. The proof: --full on the head of main, a notification naming it.
reset
run
[ "$status" -eq 0 ] || fail "proof: status $status"
[ "$(cat "$T/proved")" = "--full $MAIN" ] || fail "proof: $(cat "$T/proved")"
grep -q "Weekly proof passed | main at ${MAIN:0:12} proved from scratch" "$T/notified" || fail "proof: $(cat "$T/notified")"

#  7. A failed proof: its status is the job's, and the notification's.
reset
echo 1 > "$T/proof-status"
run
[ "$status" -eq 1 ] || fail "failed proof: status $status"
grep -q "Weekly proof did not pass | main at ${MAIN:0:12}, status 1" "$T/notified" || fail "failed proof: $(cat "$T/notified")"

#  8. The run not started, with remote-check.sh's status 2 (the machine
#  busy) or 3 (gcloud's session expired at the start); not collected,
#  with 4 (the session expired during the proof): the two commands, and
#  no "did not pass".
reset
echo 2 > "$T/proof-status"
run
[ "$status" -eq 2 ] || fail "busy: status $status"
grep -q "Weekly proof not started | main at ${MAIN:0:12}: the machine busy" "$T/notified" || fail "busy: $(cat "$T/notified")"
reset
echo 3 > "$T/proof-status"
run
[ "$status" -eq 3 ] || fail "expired at the start: status $status"
grep -q "Weekly proof not started | gcloud's session had expired: gcloud auth login, then scripts/weekly-proof.sh$" "$T/notified" \
   || fail "expired at the start: $(cat "$T/notified")"
reset
echo 4 > "$T/proof-status"
run
[ "$status" -eq 4 ] || fail "expired during the proof: status $status"
grep -q "Weekly proof not collected | main at ${MAIN:0:12}: gcloud's session expired during the proof, which goes on; status pending. gcloud auth login, then scripts/remote-check.sh --collect ${MAIN:0:12}$" "$T/notified" \
   || fail "expired during the proof: $(cat "$T/notified")"
! grep -q "did not pass" "$T/notified" || fail "expired during the proof: read as a failure"

#  9. A fetch that fails: no proof, a notification.
reset
git -C "$R" remote set-url origin "$T/nowhere.git"
run
[ "$status" -eq 1 ] || fail "fetch: status $status"
[ ! -e "$T/proved" ] || fail "fetch: a proof was started"
grep -q 'Weekly proof not started' "$T/notified" || fail "fetch: no notification"

cd "$SRC" || exit 1
echo "weekly-proof-test: 9 cases passed"
