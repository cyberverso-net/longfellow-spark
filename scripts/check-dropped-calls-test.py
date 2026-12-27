#!/usr/bin/env python3
"""The tests of scripts/check-dropped-calls.py, on a small reproducer.

Each case writes five units into a temporary directory, compiles the
main twice with the project's compiler (once with -gnatDL, once for the
cross-references), classifies the two with the checker's --classify and
compares its exit status with what is expected:
- a call to a procedure whose ghost homonym, at a level that is never
  enabled, comes later in the use clauses: dropped, reported (#291);
- the same call named in full: kept, nothing reported;
- a call to a ghost procedure at that level: removed by the compiler,
  as it must be, and not reported;
- the dropped call after thirty calls named in full to the same
  procedure: its reference is on a continuation record of the .ali,
  and it is reported;
- a dropped call to a procedure local to the main, whose ghost
  homonym is declared after it: the .ali gives the name of a local
  entity in a token of its own, and the call is reported;
- a dropped call after a line of comment only: reported.
Run by the lint step of make check, from the root of the repository;
needs the toolchain (alr exec).
"""

import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CHECKER = os.path.join(HERE, "check-dropped-calls.py")
ROOT = os.path.dirname(HERE)

LEVELS = ("pragma Assertion_Level (Off_Level, Depends => [Static]);\n"
          "package Levels is\nend Levels;\n")
GHOSTS = ("with Levels;\npackage Ghosts is\n"
          "   type T is null record;\n"
          "   function Push (X : T) return T with Ghost => Off_Level, Import;\n"
          "   procedure Mark (X : in out T) with Ghost => Off_Level, Import;\n"
          "end Ghosts;\n")
OPS = "package Ops is\n   procedure Push (S : in out Integer);\nend Ops;\n"
OPS_BODY = ("package body Ops is\n"
            "   procedure Push (S : in out Integer) is\n   begin\n"
            "      S := S + 1;\n   end Push;\nend Ops;\n")


LOCAL = ("   procedure Bump (S : in out Integer) is\n   begin\n"
         "      S := S + 1;\n   end Bump;\n"
         "   function Bump (X : Ghosts.T) return Ghosts.T\n"
         "     with Ghost => Off_Level, Import;\n")


def main_unit(statement, ghost_object=False, local=False):
    decl = ("   G : Ghosts.T := (null record) with Ghost => Off_Level;\n"
            if ghost_object else "") + (LOCAL if local else "")
    return ("with Levels;\n"
            "with Ops;    use Ops;\n"
            "with Ghosts; use Ghosts;\n"
            "procedure Rep (A : in out Integer) is\n" + decl +
            "begin\n"
            "   " + statement + "\n"
            "end Rep;\n")


CASES = [
    ("a dropped call is reported", main_unit("Push (A);"), 1, "rep.adb:6"),
    ("the call named in full is kept", main_unit("Ops.Push (A);"), 0, None),
    ("a ghost call removed is not reported",
     main_unit("Mark (G);", ghost_object=True), 0,
     "2 statements reduced to null, 2 ghost, 0 dropped"),
    ("a dropped call on a continuation record is reported",
     main_unit("Ops.Push (A);\n   " * 30 + "Push (A);"), 1, "rep.adb:36"),
    ("a dropped call to a local procedure is reported",
     main_unit("Bump (A);", local=True), 1, "rep.adb:12"),
    ("a dropped call after a comment is reported",
     main_unit("--  a comment\n   Push (A);"), 1, "rep.adb:7"),
]


def compile_case(tmp, rep):
    files = {"levels.ads": LEVELS, "ghosts.ads": GHOSTS, "ops.ads": OPS,
             "ops.adb": OPS_BODY, "rep.adb": rep}
    for sub, extra in (("dg", "-gnatDL"), ("xref", "")):
        d = os.path.join(tmp, sub)
        os.makedirs(d)
        for name, text in files.items():
            with open(os.path.join(d, name), "w") as f:
                f.write(text)
        script = "cd '%s' && gcc -c -gnat2022 -gnatws %s rep.adb" % (d, extra)
        r = subprocess.run(["alr", "-n", "exec", "--", "sh", "-c", script],
                           cwd=ROOT, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True)
        if r.returncode != 0:
            print(r.stdout)
            return False
    return True


def main():
    failures = 0
    for label, rep, expected, needle in CASES:
        with tempfile.TemporaryDirectory() as tmp:
            if not compile_case(tmp, rep):
                print("FAIL %s: the case does not compile" % label)
                failures += 1
                continue
            r = subprocess.run([sys.executable, "-I", CHECKER, "--classify",
                                os.path.join(tmp, "dg"),
                                os.path.join(tmp, "xref")],
                               stdout=subprocess.PIPE, text=True)
            ok = r.returncode == expected and (needle is None
                                               or needle in r.stdout)
            print("%s %s (exit %d, expected %d)"
                  % ("ok  " if ok else "FAIL", label, r.returncode, expected))
            if not ok:
                print(r.stdout)
                failures += 1
    print("check-dropped-calls-test: %d cases, %d failures"
          % (len(CASES), failures))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
