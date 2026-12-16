#!/bin/bash
#  The versions of the tools of a run, printed at the start of its log
#  on the proving machine (scripts/remote-check.sh, both modes): the
#  system, Alire, GNAT, the prover and its provers, Lean, Rust, Python,
#  and the commit checked out in upstream's clone. Run
#  from the checkout's root. A tool that is missing is named as such;
#  the script always ends with status 0, so that it never stops a run.

cd "${BASH_SOURCE[0]%/*}/.." || exit 0
echo "=== versions: the tools of this run ==="
#  Found as the steps find them: lake on PATH, else in ~/.elan/bin
#  (check.sh, step lean); cargo on PATH, else through ~/.cargo/env
#  (cross-check-upstream.sh).
if ! command -v lake > /dev/null 2>&1 && [ -x "$HOME/.elan/bin/lake" ]; then
   PATH="$HOME/.elan/bin:$PATH"
fi
if ! command -v cargo > /dev/null 2>&1 && [ -f "$HOME/.cargo/env" ]; then
   # shellcheck source=/dev/null
   . "$HOME/.cargo/env"
fi
v() {  # label, command...
   local label="$1"; shift
   if command -v "$1" > /dev/null 2>&1; then
      local out
      out="$("$@" 2>&1)"
      printf '%s: %s\n' "$label" "${out%%$'\n'*}"
   else
      printf '%s: not found\n' "$label"
   fi
}
v system uname -srm
v alr alr --version
if command -v alr > /dev/null 2>&1; then
   #  Alire's own messages (a workspace synchronised, nothing to
   #  update) come first: the version is the line that names GNAT.
   echo "gnat: $(alr -n exec -- gnat --version 2>&1 | grep -m 1 '^GNAT')"
   #  The prover's version, then Why3's and each prover's, one per line.
   alr -n exec -- gnatprove --version 2>&1 | grep -v '^Note:\|^Nothing to update' | sed 's/^/prover: /'
fi
if [ -d lean ] && command -v lean > /dev/null 2>&1; then
   #  In lean/, so that elan picks the toolchain of lean/lean-toolchain.
   v lean bash -c 'cd lean && lean --version'
elif [ -d lean ]; then
   echo "lean: not found"
fi
v cargo cargo --version
v rustc rustc --version
v python3 python3 --version
if [ -n "${LONGFELLOW_UPSTREAM:-}" ] && [ -d "$LONGFELLOW_UPSTREAM/.git" ]; then
   #  The clone's checkout, which the measurement series build; the
   #  cross-check builds its own copy at its pin (ADR 0097).
   echo "upstream clone, checked out: $(git -C "$LONGFELLOW_UPSTREAM" rev-parse HEAD 2>&1)"
fi
exit 0
