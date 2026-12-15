#!/bin/bash
#  The versions of the tools of a run, printed at the start of its log
#  on the proving machine (scripts/remote-check.sh, both modes): the
#  system, Alire, GNAT, the prover and its provers, Lean, Rust, Python,
#  and the commit of upstream's clone that the cross-check copies. Run
#  from the checkout's root. A tool that is missing is named as such;
#  the script always ends with status 0, so that it never stops a run.

cd "${BASH_SOURCE[0]%/*}/.." || exit 0
echo "=== versions: the tools of this run ==="
v() {  # label, command...
   local label="$1"; shift
   if command -v "$1" > /dev/null 2>&1; then
      printf '%s: %s\n' "$label" "$("$@" 2>&1 | head -1)"
   else
      printf '%s: not found\n' "$label"
   fi
}
v system uname -srm
v alr alr --version
if command -v alr > /dev/null 2>&1; then
   #  Alire's own notes (a workspace synchronised) are not versions.
   echo "gnat: $(alr -n exec -- gnat --version 2>&1 | grep -v '^Note:' | head -1)"
   #  The prover's version, then Why3's and each prover's, one per line.
   alr -n exec -- gnatprove --version 2>&1 | grep -v '^Note:' | sed 's/^/prover: /'
fi
if [ -d lean ] && command -v lean > /dev/null 2>&1; then
   #  In lean/, so that elan picks the toolchain of lean/lean-toolchain.
   echo "lean: $(cd lean && lean --version 2>&1 | head -1)"
elif [ -d lean ]; then
   echo "lean: not found"
fi
v cargo cargo --version
v rustc rustc --version
v python3 python3 --version
if [ -n "${LONGFELLOW_UPSTREAM:-}" ] && [ -d "$LONGFELLOW_UPSTREAM/.git" ]; then
   echo "upstream clone: $(git -C "$LONGFELLOW_UPSTREAM" rev-parse HEAD 2>&1)"
fi
exit 0
