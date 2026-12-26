#!/usr/bin/env python3
"""Fail when the compiler drops a call that is not ghost code (#291).

GNAT 16.1.0 removes a call statement to an ordinary procedure, without a
message, when the homonym it meets first is a ghost entity at an
assertion level the build disables. That homonym can come from a later
use clause, a local declaration, or the later of two declarations in one
package. The levels that depend on Static (Proof_Only, SPARKlib_Full,
SPARKlib_Logic) are disabled in every build, and the default ghost level
is disabled without -gnata.

The method, for each project below:

1. Compile every unit twice, in a temporary build tree, so that no
   object directory of the repository changes. Once with -gnatDL, which
   writes each unit's expanded code (file.adb.dg) with each source line
   interleaved as a comment ("-- N: text"). Once plainly, for the
   cross-reference files (.ali), which -gnatD leaves out.
2. Take every source line whose whole expansion is "null;" lines and
   whose text starts as a call or an assignment.
3. Look in the .ali for a reference at the position of its name: the
   last identifier of a call's name, the first of an assignment's
   target. The compiler leaves ignored ghost code out of the cross-
   references, so no reference there means the statement was ghost code
   and its removal is right. A reference means the name resolves to an
   entity that is not ignored ghost code: the statement was dropped by
   the defect, and the check fails.

What it does not see: generic bodies, which are expanded inside each
instance's file without their own source lines; a dropped call that
shares its source line with other code; the compiler's runtime and
SPARKlib's bodies, which are compiled elsewhere. The calls in generic
bodies were checked once, on 26 December 2026, by reading the expanded
code of every instance in the release build; the check that repeats it
at every release is tracked by #297.

What it rests on: a reader of the .ali format and of the markers of
-gnatDL, written from observation of what GNAT 16.1.0 writes, not from
a specification. The review of this step found two defects in it: the
records that continue a long list of references (". "), and the name
of an entity that is not exported, in a token of its own. Both are
fixed, and the tests (check-dropped-calls-test.py) pin the reader's
behaviour on a reproducer: a dropped call, the same call named in full,
a ghost call, a reference on a continuation record, a local procedure,
a line of comment before the call. When the compiler changes, those
tests are run first, before the step's verdict is trusted.

Usage, from the root of the repository:
  check-dropped-calls.py               every project below
  check-dropped-calls.py --classify DG XREF
                                       classify two build trees already
                                       compiled (used by the test)
Exit status: 0 nothing dropped, 1 a call dropped, 2 the check could not
classify a statement or a compilation failed.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile

#  The projects and builds: the library in its default profile and the
#  shipped build of the tools, without -gnata; the three test projects,
#  whose switches hold -gnata. The front end decides what is dropped, so
#  one build per assertion setting covers every optimisation level.
PROJECTS = [
    ("library", "longfellow_spark.gpr", []),
    ("tools (proved)", "cli/longfellow_verify.gpr",
     ["-XLONGFELLOW_CLI_BUILD=proved"]),
    ("tests", "tests/longfellow_spark_tests.gpr", []),
    ("relation", "tests/relation/relation_cases.gpr", []),
    ("checker census", "tests/checker/checker_census.gpr", []),
]

MARKER = re.compile(r"^-- (\d+): ?(.*)$")
KEYWORDS = set("""null return raise pragma exit goto begin end else elsif
when then loop declare exception if case for while select accept delay
abort requeue or is do procedure function package type subtype with use
generic private separate overriding not task protected entry record
renames others new""".split())
STATEMENT = re.compile(r"^(\s*)([A-Za-z]\w*(?:\s*\.\s*[A-Za-z]\w*)*)")
REF = re.compile(r"(?:(\d+)\|)?(\d+)([A-Za-z<>=^*])(\d+)")


def reduced_to_null(dg_path):
    """The source lines whose whole expansion is null statements: a list
    of (line, text). A statement over several lines has its expansion
    after its first line."""
    found = []
    cur = None
    body = []

    def flush():
        if cur is None:
            return
        lines = [x.strip() for x in body if x.strip()]
        if lines and all(x == "null;" for x in lines):
            found.append(cur)

    with open(dg_path, errors="replace") as f:
        for line in f.read().split("\n"):
            m = MARKER.match(line)
            if m and m.group(2).lstrip().startswith("--"):
                #  A line of comment only: no statement of its own, and
                #  the expansion that follows is not its.
                continue
            if m:
                if body or cur is None:
                    flush()
                    cur = (int(m.group(1)), m.group(2))
                    body = []
                elif cur[1].rstrip().endswith(";") or not cur[1].strip():
                    cur = (int(m.group(1)), m.group(2))
                continue
            if cur is not None:
                body.append(line)
    flush()
    return found


def references(ali_path):
    """Every reference of the .ali: (line, column) of the referencing
    file to a list of (entity name, referencing file)."""
    pos = {}
    deps = []
    xfile = None
    name = None
    cur = None
    with open(ali_path, errors="replace") as f:
        for line in f:
            if line.startswith("D "):
                deps.append(line.split()[1])
            elif line.startswith("X "):
                xfile = deps[int(line.split()[1]) - 1]
                name = None
            elif xfile and (line[:1].isdigit() or line.startswith(". ")):
                #  A long list of references goes on in records that
                #  start with ". ", for the same entity and from the
                #  same referencing file as the record before.
                parts = line.split()
                if parts[0] == ".":
                    if name is None:
                        continue
                else:
                    m = re.match(r"(\d+)(.)(\d+)(\S*)", parts[0])
                    name = (re.sub(r'[*{}<>\[\]()"]', "", m.group(4))
                            if m else "")
                    if not name and len(parts) > 1:
                        #  An entity that is not exported (local to a
                        #  body) has its name in a token of its own:
                        #  "5U14 Bump 12s4", not "5U14*Bump 12s4".
                        name = re.sub(r'[*{}<>\[\]()"]', "", parts[1])
                    cur = xfile
                for token in parts[1:]:
                    for fi, ln, _, col in REF.findall(token):
                        if fi:
                            cur = deps[int(fi) - 1]
                        pos.setdefault((int(ln), int(col)), []).append(
                            (name.lower(), cur))
    return pos


def ali_for(dg_dir, xref_dir, source):
    """The .ali of a source file: its unit's, or for a subunit its
    parent's (the subunit is compiled with it)."""
    unit = os.path.splitext(source)[0]
    while True:
        p = os.path.join(xref_dir, unit + ".ali")
        if os.path.exists(p):
            return p
        if "-" not in unit:
            return None
        unit = unit.rsplit("-", 1)[0]


def classify(dg_root, xref_root):
    """Returns (dropped, unclassified, counts): dropped and unclassified
    are lists of (source, line, text, detail)."""
    dropped, unclassified = [], []
    reduced = ghost = 0
    for d, _, files in os.walk(dg_root):
        for f in sorted(files):
            if not f.endswith(".dg"):
                continue
            source = f[:-3]
            xdir = os.path.join(xref_root, os.path.relpath(d, dg_root))
            ali = ali_for(d, xdir, source)
            refs = references(ali) if ali else None
            for ln, text in reduced_to_null(os.path.join(d, f)):
                m = STATEMENT.match(text)
                if not m:
                    continue
                ids = [x.strip() for x in m.group(2).split(".")]
                if ids[0].lower() in KEYWORDS:
                    continue
                reduced += 1
                if ":=" in text:
                    name, col = ids[0], len(m.group(1)) + 1
                else:
                    name = ids[-1]
                    col = len(m.group(1)) + m.group(2).rfind(name) + 1
                if refs is None:
                    unclassified.append(
                        (source, ln, text.strip(), "no cross-reference file"))
                    continue
                hits = [h for h in refs.get((ln, col), [])
                        if h[0] == name.lower() and h[1] == source]
                if hits:
                    dropped.append((source, ln, text.strip(), name))
                else:
                    ghost += 1
    return dropped, unclassified, (reduced, ghost)


def compile_tree(root, gpr, xargs, tree, expanded):
    cargs = ["-gnatws", "-gnatyN"] + (["-gnatDL"] if expanded else [])
    cmd = (["alr", "-n", "exec", "--", "gprbuild", "-P", gpr, "-c",
            "-j0", "-q", "--relocate-build-tree=" + tree,
            "--root-dir=" + root] + xargs + ["-cargs:Ada"] + cargs)
    r = subprocess.run(cmd, cwd=root, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    if r.returncode != 0:
        sys.stdout.write(r.stdout[-4000:])
    return r.returncode == 0


def report(label, dropped, unclassified, counts):
    reduced, ghost = counts
    print("check-dropped-calls: %s: %d statements reduced to null, "
          "%d ghost, %d dropped" % (label, reduced, ghost, len(dropped)))
    for source, ln, text, name in dropped:
        print("  %s:%d: %s  (%s resolves to code that is not ghost, "
              "and the compiler dropped the call)" % (source, ln, text, name))
    for source, ln, text, why in unclassified:
        print("  %s:%d: %s  (not classified: %s)" % (source, ln, text, why))


def main(argv):
    if len(argv) == 4 and argv[1] == "--classify":
        dropped, unclassified, counts = classify(argv[2], argv[3])
        report(argv[2], dropped, unclassified, counts)
        return 2 if unclassified else (1 if dropped else 0)
    if len(argv) != 1:
        sys.stderr.write(__doc__)
        return 2
    root = os.getcwd()
    status = 0
    work = tempfile.mkdtemp(prefix="dropped-calls-")
    try:
        for label, gpr, xargs in PROJECTS:
            #  gprbuild places the object directory of a project outside
            #  the repository (SPARKlib's) by its path relative to the
            #  root: the trees sit as deep below the work directory as the
            #  root is below /, so that such a path stays inside it.
            depth = ["d"] * len(os.path.normpath(root).strip("/").split("/"))
            dg = os.path.join(work, "dg", *depth)
            xref = os.path.join(work, "xref", *depth)
            for t in (dg, xref):
                shutil.rmtree(t, ignore_errors=True)
            if not (compile_tree(root, gpr, xargs, dg, True)
                    and compile_tree(root, gpr, xargs, xref, False)):
                print("check-dropped-calls: %s: the compilation failed" % label)
                status = 2
                continue
            dropped, unclassified, counts = classify(dg, xref)
            report(label, dropped, unclassified, counts)
            if counts[0] == 0:
                #  A tree with nothing reduced to null was not read: every
                #  build of this repository removes some ghost code.
                print("check-dropped-calls: %s: no expanded code read" % label)
                status = 2
                continue
            if unclassified:
                status = 2
            elif dropped and status == 0:
                status = 1
    finally:
        shutil.rmtree(work, ignore_errors=True)
    if status == 0:
        print("check-dropped-calls: no call dropped")
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv))
