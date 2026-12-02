#!/usr/bin/env python3
"""Check the count of contract parts at the level Runtime (make lint).

Chapter 4 Section 3.2 of the guide ("Assertion levels") states how many
contract parts under src/ are at the level Runtime, which every build
compiles and runs, and lists them unit by unit. This script keeps both
true to the sources:

- the number the guide states equals the number of matches of
  'Runtime[[:space:]]*=>' in the Ada sources under src/, the grep the
  lesson of docs/guide/verification-approach.md gives;
- the numbers of the list that follows add up to it.

A mismatch is printed and the exit status is 1.

Run from the repository root:  python3 -I scripts/check-runtime-count.py [ROOT]
"""

import os
import re
import sys

PAGE = os.path.join("docs", "guide", "04-transcript.md")
STATED = re.compile(r"The project uses it in (\d+) contract parts under `src/`")
PART = re.compile(r"Runtime\s*=>")
ITEM = re.compile(r"`[^`]+`,? (\d+)")


def count_sources(root):
    n = 0
    for d, _, files in os.walk(os.path.join(root, "src")):
        for f in files:
            if f.endswith((".ads", ".adb")):
                with open(os.path.join(d, f), encoding="utf-8") as h:
                    n += len(PART.findall(h.read()))
    return n


def main(argv):
    root = argv[1] if len(argv) > 1 else "."
    with open(os.path.join(root, PAGE), encoding="utf-8") as h:
        text = h.read()
    m = STATED.search(text)
    if not m:
        print(f"{PAGE}: the sentence stating the count was not found")
        return 1
    stated = int(m.group(1))
    # The list: the lines starting with "- " right after the paragraph.
    rest = text[m.end():].split("\n\n", 2)
    items = rest[1] if len(rest) > 1 else ""
    listed = sum(int(x) for line in items.splitlines()
                 if line.startswith("- ") for x in ITEM.findall(line))
    found = count_sources(root)
    ok = True
    if stated != found:
        print(f"{PAGE}: states {stated} parts at Runtime, the sources have {found}")
        ok = False
    if listed != stated:
        print(f"{PAGE}: the list adds up to {listed}, the text states {stated}")
        ok = False
    if ok:
        print(f"runtime parts: {found}, as the guide states and lists")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
