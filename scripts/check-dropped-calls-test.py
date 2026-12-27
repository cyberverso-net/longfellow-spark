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

Three more cases on a small generic (#297), whose body calls a procedure
that has a ghost homonym, and one instance:
- the call, present in the instance's expanded code: the checker's
  --generics-classify compares the instance with the generic's own
  expansion and reports nothing;
- the same, with the call taken out of the instance's expanded code by
  hand: reported. No case is known where the compiler drops a call in an
  instance and not in the generic's own expansion; this case pins what
  the checker does if one occurs;
- the ghost homonym's use clause last in the generic body's context: the
  generic's own expansion has the call dropped, and --classify reports
  it there, though the instance keeps it (GNAT 16.1.0); the check errs
  on the side of failing.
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


GEN_SPEC = ("with Ops; use Ops;\ngeneric\n   Step : Integer;\n"
            "package Gen is\n   procedure Run (A : in out Integer);\n"
            "end Gen;\n")
GEN_BODY = ("package body Gen is\n"
            "   procedure Run (A : in out Integer) is\n   begin\n"
            "      Push (A);\n      A := A + Step;\n   end Run;\nend Gen;\n")
GEN_SPEC_PLAIN = ("generic\n   Step : Integer;\n"
                  "package Gen is\n   procedure Run (A : in out Integer);\n"
                  "end Gen;\n")
GEN_BODY_USE = ("with Levels;\nwith Ops;    use Ops;\n"
                "with Ghosts; use Ghosts;\n" + GEN_BODY)
INST = "with Gen;\npackage Inst is new Gen (Step => 10);\n"
GEN_MAIN = ("with Levels; with Ghosts; with Inst;\n"
            "procedure Rep (A : in out Integer) is\n"
            "begin\n   Inst.Run (A);\nend Rep;\n")
GEN_UNITS = ["levels.ads", "ghosts.ads", "gen.adb", "inst.ads", "rep.adb"]


def drop_in_instance(dg):
    """Takes the call to Push out of the instance's expanded code."""
    path = os.path.join(dg, "inst.ads.dg")
    with open(path) as f:
        text = f.read()
    with open(path, "w") as f:
        f.write(text.replace("ops__push (a);", "null;", 1))


GENERIC_CASES = [
    ("a call in a generic body, present in its instance, is not reported",
     "--generics-classify", GEN_SPEC, GEN_BODY, None, 0,
     "1 generics, 1 instances, 1 bodies and names compared, 0 with fewer"),
    ("a call dropped in an instance is reported",
     "--generics-classify", GEN_SPEC, GEN_BODY, drop_in_instance, 1,
     "gen, instance inst, body run: 1 call(s) to push in the generic, "
     "0 in the instance"),
    ("a call dropped in a generic's own expansion is reported",
     "--classify", GEN_SPEC_PLAIN, GEN_BODY_USE, None, 1, "gen.adb:7"),
]


def compile_generic(tmp, spec, body):
    files = {"levels.ads": LEVELS, "ghosts.ads": GHOSTS, "ops.ads": OPS,
             "ops.adb": OPS_BODY, "gen.ads": spec, "gen.adb": body,
             "inst.ads": INST, "rep.adb": GEN_MAIN}
    for sub, extra in (("dg", "-gnatDL"), ("xref", "")):
        d = os.path.join(tmp, sub)
        os.makedirs(d)
        for name, text in files.items():
            with open(os.path.join(d, name), "w") as f:
                f.write(text)
        script = "cd '%s' && for u in %s; do gcc -c -gnat2022 -gnatws %s $u " \
                 "|| exit 1; done" % (d, " ".join(GEN_UNITS), extra)
        r = subprocess.run(["alr", "-n", "exec", "--", "sh", "-c", script],
                           cwd=ROOT, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True)
        if r.returncode != 0:
            print(r.stdout)
            return False
    return True


def main():
    failures = 0
    for label, mode, spec, body, edit, expected, needle in GENERIC_CASES:
        with tempfile.TemporaryDirectory() as tmp:
            if not compile_generic(tmp, spec, body):
                print("FAIL %s: the case does not compile" % label)
                failures += 1
                continue
            dg = os.path.join(tmp, "dg")
            if edit:
                edit(dg)
            args = [dg] if mode == "--generics-classify" else [
                dg, os.path.join(tmp, "xref")]
            r = subprocess.run([sys.executable, "-I", CHECKER, mode] + args,
                               cwd=ROOT, stdout=subprocess.PIPE, text=True)
            ok = r.returncode == expected and needle in r.stdout
            print("%s %s (exit %d, expected %d)"
                  % ("ok  " if ok else "FAIL", label, r.returncode, expected))
            if not ok:
                print(r.stdout)
                failures += 1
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
          % (len(GENERIC_CASES) + len(CASES), failures))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
