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
  on the safe side;
- a call taken out of the expansion of an instance of a generic
  procedure: reported;
- a call taken out of an instance declared inside a generic, in the
  copy that an instance of that generic holds: reported;
- one call of two taken out, the other broken after a dot as GNAT
  breaks a long line: reported (the broken call is counted once);
- a call taken out of an instance of a generic declared inside another
  unit's package, named through that package: reported;
- a call taken out of a procedure of a package nested, not generic, in
  a generic: reported.
And two on the collection of names: a procedure's body beside a ghost
function, or a ghost procedure of another profile, of the same name
makes the name a homonym.
Run by the lint step of make check, from the root of the repository;
needs the toolchain (alr exec).
"""

import importlib.util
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

GEN_PROC_SPEC = ("with Ops; use Ops;\ngeneric\n   Step : Integer;\n"
                 "procedure Gen (A : in out Integer);\n")
GEN_PROC_BODY = ("procedure Gen (A : in out Integer) is\nbegin\n"
                 "   Push (A);\n   A := A + Step;\nend Gen;\n")
GEN_PROC = {"gen.ads": GEN_PROC_SPEC, "gen.adb": GEN_PROC_BODY,
            "inst.ads": "with Gen;\nprocedure Inst is new Gen (Step => 10);\n",
            "rep.adb": "with Inst;\nprocedure Rep (A : in out Integer) is\n"
                       "begin\n   Inst (A);\nend Rep;\n"}
GEN_NESTED = {"gen.ads": GEN_SPEC, "gen.adb": GEN_BODY,
              "outer.ads": "with Gen;\ngeneric\npackage Outer is\n"
                           "   package I is new Gen (Step => 1);\nend Outer;\n",
              "inst.ads": "with Outer;\npackage Inst is new Outer;\n",
              "rep.adb": "with Inst;\nprocedure Rep (A : in out Integer) is\n"
                         "begin\n   Inst.I.Run (A);\nend Rep;\n"}
GEN_HELD = {"holder.ads": "with Ops; use Ops;\npackage Holder is\n"
                         "   generic\n      Step : Integer;\n"
                         "   package Gen is\n"
                         "      procedure Run (A : in out Integer);\n"
                         "   end Gen;\nend Holder;\n",
            "holder.adb": "package body Holder is\n   package body Gen is\n"
                          "      procedure Run (A : in out Integer) is\n"
                          "      begin\n         Push (A);\n"
                          "         A := A + Step;\n      end Run;\n"
                          "   end Gen;\nend Holder;\n",
            "inst.ads": "with Holder;\n"
                        "package Inst is new Holder.Gen (Step => 10);\n"}
GEN_INNER = {"gen.ads": "with Ops; use Ops;\ngeneric\n   Step : Integer;\n"
                        "package Gen is\n   package Inner is\n"
                        "      procedure Run (A : in out Integer);\n"
                        "   end Inner;\nend Gen;\n",
             "gen.adb": "package body Gen is\n   package body Inner is\n"
                        "      procedure Run (A : in out Integer) is\n"
                        "      begin\n         Push (A);\n"
                        "         A := A + Step;\n      end Run;\n"
                        "   end Inner;\nend Gen;\n",
             "rep.adb": "with Inst;\nprocedure Rep (A : in out Integer) is\n"
                        "begin\n   Inst.Inner.Run (A);\nend Rep;\n"}
GEN_TWICE = {"gen.ads": GEN_SPEC,
             "gen.adb": GEN_BODY.replace("      Push (A);\n",
                                         "      Push (A);\n      Push (A);\n")}


def drop_in_instance(dg):
    """Takes the call to Push out of the instance's expanded code."""
    path = os.path.join(dg, "inst.ads.dg")
    with open(path) as f:
        text = f.read()
    if "ops__push (a);" not in text:
        return False
    with open(path, "w") as f:
        f.write(text.replace("ops__push (a);", "null;", 1))
    return True


def wrap_and_drop(dg):
    """Breaks the first call to Push after a dot, as GNAT breaks a long
    line, and takes the second out."""
    path = os.path.join(dg, "inst.ads.dg")
    with open(path) as f:
        text = f.read()
    if text.count("ops__push (a);") != 2:
        return False
    text = text.replace("ops__push (a);", "ops.\n           ops__push (a);", 1)
    i = text.rindex("ops__push (a);")
    with open(path, "w") as f:
        f.write(text[:i] + "null;" + text[i + len("ops__push (a);"):])
    return True


#  Each case: its label, the checker's mode, the units that differ from
#  the plain generic, the units compiled, the edit of the instance's
#  expanded code, the exit status expected, and a line of the output.
GENERIC_CASES = [
    ("a call in a generic body, present in its instance, is not reported",
     "--generics-classify", {}, GEN_UNITS, None, 0,
     "1 generics, 1 instances, 1 bodies and names compared, 0 with fewer"),
    ("a call dropped in an instance is reported",
     "--generics-classify", {}, GEN_UNITS, drop_in_instance, 1,
     "gen, instance inst, body run: 1 call(s) to push in the generic, "
     "0 in the instance"),
    ("a call dropped in a generic's own expansion is reported",
     "--classify", {"gen.ads": GEN_SPEC_PLAIN, "gen.adb": GEN_BODY_USE},
     GEN_UNITS, None, 1, "gen.adb:7"),
    ("a call dropped in an instance of a generic procedure is reported",
     "--generics-classify", GEN_PROC, GEN_UNITS, drop_in_instance, 1,
     "gen, instance inst, body inst: 1 call(s) to push in the generic, "
     "0 in the instance"),
    ("a call dropped in an instance inside a generic's instance is reported",
     "--generics-classify", GEN_NESTED, GEN_UNITS + ["outer.ads"],
     drop_in_instance, 1,
     "gen, instance inst__i, body run: 1 call(s) to push in the generic, "
     "0 in the instance"),
    ("a call dropped in an instance of a generic held by another unit "
     "is reported",
     "--generics-classify", GEN_HELD,
     ["levels.ads", "ghosts.ads", "holder.adb", "inst.ads", "rep.adb"],
     drop_in_instance, 1,
     "holder.gen, instance inst, body run: 1 call(s) to push in the "
     "generic, 0 in the instance"),
    ("a call dropped in a package nested in a generic's instance is "
     "reported",
     "--generics-classify", GEN_INNER, GEN_UNITS, drop_in_instance, 1,
     "gen, instance inst, body inner__run: 1 call(s) to push in the "
     "generic, 0 in the instance"),
    ("a call dropped beside a call broken after a dot is reported",
     "--generics-classify", GEN_TWICE, GEN_UNITS, wrap_and_drop, 1,
     "gen, instance inst, body run: 2 call(s) to push in the generic, "
     "1 in the instance"),
]


def homonym_cases():
    """A procedure's body beside a ghost function, or a ghost procedure
    of another profile, of the same name."""
    spec = importlib.util.spec_from_file_location("checker", CHECKER)
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    failures = 0
    overload = LOCAL.replace("function Bump (X : Ghosts.T) return Ghosts.T",
                             "procedure Bump (X : in out Ghosts.T)")
    for label, text in (
            ("a ghost function", main_unit("Bump (A);", local=True)),
            ("a ghost procedure of another profile",
             main_unit("Bump (A);").replace("is\nbegin", "is\n" + overload
                                            + "begin"))):
        names = checker.ghost_homonyms([text])
        ok = names == {"bump"}
        print("%s a procedure's body beside %s of its name is a homonym "
              "(%s)" % ("ok  " if ok else "FAIL", label, sorted(names)))
        failures += 0 if ok else 1
    return failures


def compile_generic(tmp, units, compiled):
    files = {"levels.ads": LEVELS, "ghosts.ads": GHOSTS, "ops.ads": OPS,
             "ops.adb": OPS_BODY, "gen.ads": GEN_SPEC, "gen.adb": GEN_BODY,
             "inst.ads": INST, "rep.adb": GEN_MAIN}
    files.update(units)
    for sub, extra in (("dg", "-gnatDL"), ("xref", "")):
        d = os.path.join(tmp, sub)
        os.makedirs(d)
        for name, text in files.items():
            with open(os.path.join(d, name), "w") as f:
                f.write(text)
        script = "cd '%s' && for u in %s; do gcc -c -gnat2022 -gnatws %s $u " \
                 "|| exit 1; done" % (d, " ".join(compiled), extra)
        r = subprocess.run(["alr", "-n", "exec", "--", "sh", "-c", script],
                           cwd=ROOT, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True)
        if r.returncode != 0:
            print(r.stdout)
            return False
    return True


def main():
    failures = homonym_cases()
    for label, mode, units, compiled, edit, expected, needle in GENERIC_CASES:
        with tempfile.TemporaryDirectory() as tmp:
            if not compile_generic(tmp, units, compiled):
                print("FAIL %s: the case does not compile" % label)
                failures += 1
                continue
            dg = os.path.join(tmp, "dg")
            if edit and not edit(dg):
                print("FAIL %s: the instance's expanded code is not as "
                      "expected" % label)
                failures += 1
                continue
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
          % (2 + len(GENERIC_CASES) + len(CASES), failures))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
