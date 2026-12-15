#!/usr/bin/env bash
#  The cross-check of the mDoc proofs with upstream's verifier (chapter 9,
#  Section 5.1; ADR 0087), a step of `make check` through scripts/check.sh.
#
#  Builds tests/vectors/upstream/verify_mdoc.rs as an example of upstream's
#  crate (longfellow-zk, one crate since the layout change of November
#  2026) at the interop pin fde2947a (ADR 0097), on a working copy made
#  from the clone of upstream that LONGFELLOW_UPSTREAM names, one copy per
#  pin, and runs it on the mDoc proofs the cli step writes under
#  cli/out/: the two from the witness files, the two from the same
#  document (block 6), the one from
#  upstream's TEST_DATA document and the two of the session whose e2 is
#  p or above (#231), all of which must be accepted, and on the altered
#  copy of the version 6 proof, which must be refused. It also builds
#  tests/vectors/upstream/prove_mdoc.rs and makes upstream's proofs of
#  that session at both versions, which this project's verifier must
#  accept.
#
#  Environment:
#     LONGFELLOW_UPSTREAM         a clone of longfellow-zk/longfellow-zk that
#                                 contains the pin. Unset: the step is
#                                 skipped and says so; it runs on the
#                                 proving machine, which has the clone.
#     LONGFELLOW_CROSS_CHECK_DIR  where the working copy and its build
#                                 stay between runs, so that only the first
#                                 run of a pin builds upstream's crate (default
#                                 ~/.cache/longfellow-spark/cross-check).
#  cargo must be on PATH, or installed by rustup (~/.cargo/env is sourced).
#
#  Exit status: 0 when every proof is accepted and the altered copy is
#  refused, or when the step is skipped; 1 otherwise.

set -euo pipefail

PIN=fde2947ad7d3b9a7ea603711da63739faf26ae21
V7=cli/out/mdoc_v7_proof.bin
V6=cli/out/mdoc_v6_proof.bin
DOC7=cli/out/mdoc_doc_v7_proof.bin
DOC6=cli/out/mdoc_doc_v6_proof.bin
TEST_DATA=cli/out/mdoc_doc_test_data_proof.bin
ALTERED=cli/out/mdoc_v6_altered.bin
#  The session whose e2 is p or above (#231, ADR 0098): this project's
#  proofs of it, and the case upstream's prover reads.
E2_DIR=tests/vectors/e2_session
E2_V7=cli/out/mdoc_e2_v7_proof.bin
E2_V6=cli/out/mdoc_e2_v6_proof.bin
E2_ATTR=family_name:6a4d75737465726d616e6e

if [ -z "${LONGFELLOW_UPSTREAM:-}" ]; then
   echo "cross-check: skipped, LONGFELLOW_UPSTREAM is not set;" \
      "the step runs on the proving machine (docs/process.md)"
   exit 0
fi

for f in "$V7" "$V6" "$DOC7" "$DOC6" "$TEST_DATA" "$ALTERED" "$E2_V7" "$E2_V6"; do
   if [ ! -f "$f" ]; then
      echo "cross-check: $f is missing;" \
         "scripts/measure-mdoc.sh mdoc writes it" >&2
      exit 1
   fi
done

if ! command -v cargo > /dev/null 2>&1 && [ -f "$HOME/.cargo/env" ]; then
   # shellcheck disable=SC1091
   . "$HOME/.cargo/env"
fi
if ! command -v cargo > /dev/null 2>&1; then
   echo "cross-check: cargo is not on PATH" >&2
   exit 1
fi

if ! git -C "$LONGFELLOW_UPSTREAM" cat-file -e "$PIN^{commit}" 2> /dev/null
then
   echo "cross-check: $LONGFELLOW_UPSTREAM has no commit $PIN" >&2
   exit 1
fi

#  The working copy: a shared clone at the pin, never the clone itself,
#  so that nothing is built or written in a reference checkout; one per
#  pin, so that a new pin starts from a fresh copy and a fresh build.
DIR="${LONGFELLOW_CROSS_CHECK_DIR:-$HOME/.cache/longfellow-spark/cross-check}"
mkdir -p "$DIR"
DIR="$(cd "$DIR" && pwd)"   # absolute: cargo and this script agree on it
UP="$DIR/upstream-${PIN:0:12}"
if [ ! -d "$UP/.git" ]; then
   git clone -q --shared --no-checkout "$LONGFELLOW_UPSTREAM" "$UP"
fi
#  The copy is the pin and nothing else (scripts/clean-checkout.sh):
#  every tracked file restored, the untracked ones removed (the build
#  directory and Cargo.lock, which upstream's .gitignore names, stay),
#  and both checked before anything is built.
if ! git -C "$UP" cat-file -e "$PIN^{commit}" 2> /dev/null; then
   git -C "$UP" fetch -q "$LONGFELLOW_UPSTREAM" "$PIN"
fi
if ! scripts/clean-checkout.sh "$UP" "$PIN"; then
   echo "cross-check: $UP is not a clean checkout of $PIN" >&2
   exit 1
fi
EXAMPLES="$UP/rust/examples"
mkdir -p "$EXAMPLES"
cp tests/vectors/upstream/verify_mdoc.rs "$EXAMPLES/verify_mdoc.rs"
cp tests/vectors/upstream/prove_mdoc.rs "$EXAMPLES/prove_mdoc.rs"

echo "cross-check: upstream $PIN in $UP, $(cargo --version)"
#  The target directory is given, so that no CARGO_TARGET_DIR or cargo
#  configuration sends the build elsewhere, and the executable's path is
#  the one cargo reports for the example (a configured build target adds
#  a directory that a fixed path would miss).
TARGET="$UP/rust/target"
#  The executable of an example, as cargo reports it.
example() {  # name
   (cd "$UP/rust" && cargo build --release -p longfellow-zk \
      --features testonly --example "$1" --target-dir "$TARGET" \
      --message-format=json-render-diagnostics \
   | python3 -I -c '
import json, sys
path = ""
for line in sys.stdin:
    try:
        m = json.loads(line)
    except ValueError:
        continue
    if (m.get("reason") == "compiler-artifact"
            and m.get("target", {}).get("name") == sys.argv[1]
            and m.get("executable")):
        path = m["executable"]
print(path)' "$1")
}
BIN="$(example verify_mdoc)"
PROVE="$(example prove_mdoc)"
for b in "$BIN" "$PROVE"; do
   if [ -z "$b" ] || [ ! -x "$b" ]; then
      echo "cross-check: cargo did not report the executable of an example" >&2
      exit 1
   fi
done

"$BIN" 7 "$V7"
"$BIN" 6 "$V6"
"$BIN" 7 "$DOC7"
"$BIN" 6 "$DOC6"
"$BIN" 7 "$TEST_DATA" "age_over_18-website-mdoc[5].json" age_over_18:f5
#  A refusal is exactly exit status 3 of the example; anything else, a
#  verdict of acceptance or a failure of the program (a panic, a signal),
#  fails the step. The subshell of two commands keeps the shell's own
#  report of a signal out of the log; the example's output is kept for
#  the report of an unexpected status.
status=0
("$BIN" 6 "$ALTERED" > "$DIR/altered.log" 2>&1; exit $?) 2> /dev/null \
   || status=$?
if [ "$status" -ne 3 ]; then
   echo "cross-check: expected upstream's verifier to refuse $ALTERED" \
      "(exit 3), got exit $status:" >&2
   cat "$DIR/altered.log" >&2
   exit 1
fi
#  The session whose e2 is p or above, both ways at both versions: this
#  project's proofs accepted by upstream's verifier, and upstream's
#  proofs, made by its prover from the same credential, accepted by this
#  project's verifier (cli/bin, which the cli step has built).
"$BIN" 7 "$E2_V7" "$E2_DIR" "$E2_ATTR"
"$BIN" 6 "$E2_V6" "$E2_DIR" "$E2_ATTR"
for v in 7 6; do
   case $v in
      7) spec=8d079211715200ff06c5109639245502bfe94aa869908d31176aae4016182121 ;;
      6) spec=137e5a75ce72735a37c8a72da1a8a0a5df8d13365c2ae3d2c2bd6a0e7197c7c6 ;;
   esac
   "$PROVE" "$v" "$E2_DIR" "$DIR/upstream_e2_v$v.bin" "$E2_ATTR"
   cli/bin/longfellow_verify_mdoc --spec "$spec" --proof "$DIR/upstream_e2_v$v.bin" \
      --pkx "$(sed -n 's/^pkx //p' "$E2_DIR/request.txt")" \
      --pky "$(sed -n 's/^pky //p' "$E2_DIR/request.txt")" \
      --transcript-file "$E2_DIR/transcript.bin" \
      --now "$(sed -n 's/^now //p' "$E2_DIR/request.txt")" \
      --doc-type "$(sed -n 's/^doc_type //p' "$E2_DIR/request.txt")" --attr "$E2_ATTR"
done
echo "cross-check: the seven mDoc proofs accepted by upstream's run_mdoc_verifier" \
   "at ${PIN:0:7}, the altered copy refused ($(tail -c 60 "$DIR/altered.log" | tr -d '\n' | sed 's/.*: //'));" \
   "upstream's proofs of the session whose e2 is p or above accepted here, at both versions"
