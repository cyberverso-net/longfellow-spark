#!/usr/bin/env python3
"""The tests of scripts/check-runtime-count.py, on temporary trees.

Each case writes a page with the stated count and its list, and Ada
sources with parts at Runtime, runs the checker, and compares its exit
status with the one expected: a true count accepted, a stated count
or a list that differs from the sources refused. Run by the lint step
of make check; needs only Python 3.
"""

import os
import subprocess
import sys
import tempfile

CHECKER = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "check-runtime-count.py")

SRC = {"src/a.ads": "Post => (Runtime => X, Proof_Only => Y);\n",
       "src/b.adb": "Pre => (Runtime    =>\n  Z);\nPost => (Runtime => W);\n",
       "src/c.txt": "Runtime => not Ada\n"}


def page(stated, items):
    return ("The project uses it in %d contract parts under `src/` "
            "(the grep), where a check is worth keeping. Unit by unit:\n\n"
            "%s\n\nEach is on a public datum.\n" % (stated, items))


CASES = [
    ("a true count, listed unit by unit",
     page(3, "- the bounds of `A` 1 and `B`, 2;"), 0),
    ("a stated count the sources do not have",
     page(4, "- the bounds of `A` 1 and `B`, 3;"), 1),
    ("a list that does not add up to the count",
     page(3, "- the bounds of `A` 1 and `B`, 1;"), 1),
]


def run(case):
    name, text, want = case
    with tempfile.TemporaryDirectory() as root:
        for path, body in SRC.items():
            os.makedirs(os.path.join(root, os.path.dirname(path)), exist_ok=True)
            with open(os.path.join(root, path), "w", encoding="utf-8") as h:
                h.write(body)
        guide = os.path.join(root, "docs", "guide")
        os.makedirs(guide)
        with open(os.path.join(guide, "04-transcript.md"), "w",
                  encoding="utf-8") as h:
            h.write(text)
        got = subprocess.run([sys.executable, "-I", CHECKER, root],
                             capture_output=True, text=True).returncode
    if got != want:
        print(f"check-runtime-count-test: {name}: exit {got}, expected {want}")
        return False
    return True


ok = all([run(c) for c in CASES])
print(f"check-runtime-count-test: {len(CASES)} cases, "
      + ("each count checked as expected" if ok else "FAILED"))
sys.exit(0 if ok else 1)
