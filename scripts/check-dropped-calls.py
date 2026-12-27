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

Generic bodies (#297). A generic body is compiled on its own, and its
expanded code has source lines: steps 2 and 3 read it as they read any
unit. On GNAT 16.1.0 a call the defect drops in an instance is dropped
there too; the converse does not hold, and a call dropped in the
generic's own expansion fails the step even when every instance keeps
it: a failure that errs on the safe side. Each instance has its own
expansion of the body, without source lines, in the file of the unit
that instantiates it. So, in each tree:

4. Collect the names that are both a procedure that is not ghost and a
   ghost entity, from the source text of every unit compiled and of the
   compiler's runtime. A subprogram is taken for ghost when its
   declaration, up to its first semicolon, names Ghost, and so is
   everything in a file that declares a ghost package; a procedure's
   body is ghost only beside a ghost procedure's spec of its name and
   profile: on the side of more names.
5. Find the instances of each generic, package or subprogram, named in
   full, through the package that holds it, or by its own name when
   one generic has it (a name that several have leaves the instance
   unclassified). One declared outside every generic is expanded in
   its own unit. One declared inside a generic is expanded again in
   each instance of that generic, under that instance's name: it is
   followed there, through any depth of nesting.
6. For each subprogram body of each generic, those of the packages
   nested in it included, count the statements that call each such name
   or assign to it, in the generic's expansion and in the same body of
   every instance. The bodies of a formal package are left out: in an
   instance it is the actual package, expanded where it is declared. A statement is a line at parenthesis
   and bracket depth 0, so that the text of a pragma or a check is not
   one; a name broken after a dot is joined and counted once. An
   instance with fewer than the generic fails the step; an instance or a
   body that cannot be found makes it unclassified.

What it does not see: a dropped call that shares its source line with
other code; the bodies of the compiler's runtime, compiled elsewhere;
the statements of a generic package's own body, outside its
subprograms (none of the repository's generics has any).

What it rests on: a reader of the .ali format and of the expanded code
of -gnatDL (its markers, the names GNAT gives the bodies of generics
and instances, the way it wraps a long line), written from observation
of what GNAT 16.1.0 writes, not from a specification. The review of
this step found two defects in it: the records that continue a long
list of references (". "), and the name of an entity that is not
exported, in a token of its own. The reviews of the comparison of
instances (#297) found seven: instances declared inside a generic, the
instances of generic subprograms, a procedure's body beside a ghost
function or a ghost procedure of another profile of its name, a call
broken after a dot counted twice, a generic declared in another unit's
package, and the bodies of packages nested in a generic. All are fixed,
and the tests
(check-dropped-calls-test.py) pin the reader's behaviour on a
reproducer: a dropped call, the same call named in full, a ghost call,
a reference on a continuation record, a local procedure, a line of
comment before the call; and on a small generic, a call present in its
instance, the same call taken out of the instance's expansion, a call
dropped in the generic's own expansion, a call taken out of an instance
of a generic procedure, of an instance inside a generic's instance,
beside a call broken after a dot, of an instance of a generic held by
another unit, and of a package nested in a generic; and the collection
of names, on a procedure's body beside a ghost function and beside a
ghost procedure of another profile. No compiled program has
produced a call kept in a generic and dropped in an instance: the cases
that take a call out of an instance's expansion by hand pin what the
reader does if one occurs. When the compiler changes,
those tests are run first, before the step's verdict is trusted.

Usage, from the root of the repository:
  check-dropped-calls.py               every project below
  check-dropped-calls.py --classify DG XREF
                                       classify two build trees already
                                       compiled (used by the test)
  check-dropped-calls.py --generics-classify DG
                                       compare the instances of a build
                                       tree already compiled with their
                                       generics (used by the test)
Exit status: 0 nothing dropped, 1 a call dropped or an instance with
fewer calls than its generic, 2 the check could not classify a
statement or find an instance's body, or a compilation failed.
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


#  The calls in generic bodies, instance by instance (#297).
#
#  A generic body is compiled on its own, and its expanded code (its
#  template) has source lines: classify() reads it like any other unit.
#  Each instance has its own expansion of the body, inside the file of
#  the unit that instantiates it, without source lines of its own. The
#  defect could remove a call there and not in the template. So for each
#  name that is both a procedure that is not ghost and a ghost entity,
#  the calls in each subprogram body of the template are counted, and
#  so are the calls in the same body of every instance: an instance with
#  fewer fails the step.

def expanded_lines(path):
    """The lines of a .dg file, with "end", "procedure" and "function"
    alone on a line joined to the name on the next, as GNAT wraps a long
    name."""
    lines = []
    with open(path, errors="replace") as f:
        for x in f.read().split("\n"):
            if (lines and not x.startswith("--")
                    and re.fullmatch(r"\s*(end|procedure|function)", lines[-1])):
                lines[-1] = lines[-1] + " " + x.strip()
            else:
                lines.append(x)
    return lines


def unit_of(path):
    """The unit of a .dg file, as GNAT names it in the expanded code."""
    return os.path.basename(path).rsplit(".", 2)[0].replace("-", "__").lower()


def upto_semicolon(text, i):
    depth, j = 0, i
    while j < len(text):
        c = text[j]
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
        elif c == ";" and depth == 0:
            break
        j += 1
    return text[i:j]


SUBPROGRAM = re.compile(r"\b(procedure|function)\s+([A-Za-z]\w*)", re.I)
GHOST_OBJECT = re.compile(
    r"^\s*([A-Za-z]\w*)\s*:[^;:=]*?(?::=[^;]*)?\bwith\b[^;]*\bGhost\b[^;]*;",
    re.I | re.M)


def ghost_homonyms(texts):
    """The names that are both a procedure that is not ghost and a ghost
    entity, in the source texts given. On the side of caution: a
    subprogram is taken for ghost when its declaration, up to its first
    semicolon (into its body), names Ghost, and everything in a file that
    declares a ghost package is."""
    ghost, procedure = set(), set()
    for text in texts:
        t = re.sub(r"--[^\n]*", "", text)
        ghost_file = re.search(r"\bpackage\s+[\w.]+\s+with\s+Ghost\b",
                               t, re.I) is not None
        ghost_here, plain = set(), []
        for m in SUBPROGRAM.finditer(t):
            decl = upto_semicolon(t, m.end())
            name = m.group(2).lower()
            parts = re.split(r"\bis\b", decl, maxsplit=1, flags=re.I)
            if ghost_file or re.search(r"\bGhost\b", decl):
                ghost.add(name)
            kind = m.group(1).lower()
            profile = " ".join(re.split(r"\bwith\b", parts[0], maxsplit=1,
                                        flags=re.I)[0].lower().split())
            if ghost_file or re.search(r"\bGhost\b", parts[0]):
                ghost_here.add((kind, name, profile))
            elif kind == "procedure":
                #  A body completes its spec: ghost if a ghost procedure's
                #  spec of the same name and profile is in the file. Any
                #  other homonym, a function or an overload, leaves it a
                #  procedure that is not ghost.
                body = len(parts) > 1 and not re.match(
                    r"\s*(new|separate)\b", parts[1], re.I)
                plain.append((name, profile, body))
        for name, profile, body in plain:
            if not (body and ("procedure", name, profile) in ghost_here):
                procedure.add(name)
        for m in GHOST_OBJECT.finditer(t):
            ghost.add(m.group(1).lower())
    return ghost & procedure


def runtime_sources(root):
    """The source files of the compiler's runtime (adainclude)."""
    r = subprocess.run(["alr", "-n", "exec", "--", "gnatls", "-v"], cwd=root,
                       stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                       text=True)
    for line in r.stdout.split("\n"):
        d = line.strip()
        if d.endswith("adainclude") and os.path.isdir(d):
            return [os.path.join(d, f) for f in sorted(os.listdir(d))
                    if f.endswith((".ads", ".adb"))]
    return None


CALL_TARGET = re.compile(r"^\s*([A-Za-z_][\w.]*?)(?:\.all)?\s*(?:\(|;|$|:=)")


def statement_names(lines):
    """How many statements of the expanded code start with each name: a
    call, or an assignment to it. A statement is a line at parenthesis
    and bracket depth 0, so that a line inside an expression (a pragma's,
    a check's) is not one; a name broken after a dot is joined. The base
    name is the last identifier, without GNAT's prefixes ("unit__") and
    overload suffix ("__2")."""
    counts = {}
    depth = 0
    consumed = -1
    for k, x in enumerate(lines):
        if x.startswith("--") or not x.strip():
            continue
        if depth == 0 and k > consumed:
            text, j = x, k
            while text.rstrip().endswith(".") and j + 1 < len(lines):
                j += 1
                text = text.rstrip() + lines[j].strip()
            consumed = j
            m = CALL_TARGET.match(text)
            if m:
                last = re.sub(r"__\d+$", "", m.group(1).lower().split(".")[-1])
                base = last.split("__")[-1]
                if base not in KEYWORDS:
                    counts[base] = counts.get(base, 0) + 1
        s = re.sub(r"'.'", "''", re.sub(r'"[^"]*"', '""', x))
        depth += s.count("(") + s.count("[") - s.count(")") - s.count("]")
    return counts


END_NAME = re.compile(r"^(\s*)end\s+(\w+)\s*;\s*$")


SUBPROGRAM_BODIES = {}


def subprogram_bodies(lines):
    """Every subprogram body of the expanded code: (its expanded name,
    its first line, its last line). In a generic's own code, a body in a
    nested package keeps its bare name: it is qualified by the package
    body around it. Computed once for each file."""
    key = id(lines)
    if key in SUBPROGRAM_BODIES:
        return SUBPROGRAM_BODIES[key][1]
    out, packages = [], []
    for k, x in enumerate(lines):
        pm = re.match(r"^(\s*)package\s+body\s+(\w+)\s+is\b", x)
        if pm:
            packages.append((len(pm.group(1)), pm.group(2).lower()))
            continue
        m = END_NAME.match(x)
        if not m:
            continue
        full, ind = m.group(2).lower(), m.group(1)
        if full in ("if", "loop", "case", "record", "select", "do"):
            continue
        while packages and packages[-1][0] >= len(ind):
            if packages[-1][1] == full and packages[-1][0] == len(ind):
                break
            packages.pop()
        if packages and packages[-1] == (len(ind), full):
            packages.pop()
            continue
        for j in range(k - 1, -1, -1):
            if re.match(r"^%s(procedure|function)\s+\w+" % ind, lines[j]):
                #  Not the package body that GNAT wraps around an
                #  instance of a generic subprogram at library level,
                #  which has the instance's name.
                if ("__" not in full and packages
                        and packages[-1][1] != full):
                    full = packages[-1][1] + "__" + full
                out.append((full, j, k))
                break
            if re.match(r"^%s(package|end)\b" % ind, lines[j]):
                break
    SUBPROGRAM_BODIES[key] = (lines, out)
    return out


def bodies(lines, prefix):
    """The subprogram bodies whose expanded name is prefix__name, and the
    body named prefix itself under "": name to the statement names of its
    body, nested bodies included. A body inside another one found is
    counted there only; name keeps the path through nested packages
    (inner__run)."""
    found = []
    for full, j, k in subprogram_bodies(lines):
        if full == prefix:
            found.append(("", j, k))
        elif full.startswith(prefix + "__"):
            found.append((full[len(prefix) + 2:], j, k))
    out = {}
    for name, j, k in found:
        if any(a < j and k < b for _, a, b in found):
            continue
        total = out.setdefault(name, {})
        for n, c in statement_names(lines[j:k + 1]).items():
            total[n] = total.get(n, 0) + c
    return out



def prefixes(lines, name, subprogram=False):
    """The expanded prefixes of the bodies of name, a package's or a
    subprogram's: name itself, or a longer one ending in __name. A bare
    name that a longer one ends with is the same entity."""
    found = set()
    for x in lines:
        m = END_NAME.match(x)
        if not m:
            continue
        full = m.group(2).lower()
        if full.startswith(name + "__") or full == name:
            found.add(name)
        if subprogram and full.endswith("__" + name):
            #  A generic subprogram's or its instance's own body.
            found.add(full)
        i = full.find("__" + name + "__")
        if i >= 0:
            found.add(full[:i + 2 + len(name)])
    return {p for p in found
            if not any(q != p and q.endswith("__" + p) for q in found)}


NEW_INSTANCE = re.compile(
    r"^-- \d+:\s*(package|procedure|function)\s+(\w+)\s+is\s+new\s+([\w.]+)",
    re.I)


def check_instances(dg_root, runtime):
    """Returns (fewer, unchecked, counts): fewer lists (generic, instance,
    body, name, template's calls, instance's calls); unchecked lists
    (generic, instance, why) for an instance whose bodies were not found;
    counts is (generics, instances, comparisons)."""
    files = {}
    for d, _, fs in os.walk(dg_root):
        for f in fs:
            if f.endswith(".dg"):
                files[os.path.join(d, f)] = expanded_lines(os.path.join(d, f))
    texts = ["\n".join(re.sub(r"^-- \d+: ?", "", x) for x in lines
                       if MARKER.match(x)) for lines in files.values()]
    for p in runtime:
        with open(p, errors="replace") as f:
            texts.append(f.read())
    names = ghost_homonyms(texts)

    #  The generics: a library unit whose spec starts with "generic"
    #  (its template is its body and subunits), and a generic declared
    #  inside a unit (its template is in that unit's files).
    specs = {unit_of(p): p for p in files if p.endswith(".ads.dg")}
    generics, subprograms, formals = {}, set(), {}
    FORMAL = re.compile(r"\bwith\s+package\s+(\w+)\s+is\s+new\b", re.I)
    for u, p in specs.items():
        lines = [x for x in files[p] if not x.startswith("--") and x.strip()]
        heads = [i for i, x in enumerate(lines) if re.match(
            r"^(private\s+)?(package|procedure|function|generic)\b", x)]
        if not heads or not re.match(r"^generic\s*$", lines[heads[0]]):
            continue
        ufiles = [q for q in files if unit_of(q) == u or (
            unit_of(q).startswith(u + "__") and unit_of(q) not in specs)]
        tfiles = [q for q in ufiles if q.endswith(".adb.dg")]
        generics[u] = (u.split("__")[-1], tfiles, {u}, ufiles)
        part = lines[heads[0]:heads[1]] if len(heads) > 1 else []
        formals[u] = {f.lower() for x in part for f in FORMAL.findall(x)}
        if len(heads) > 1 and re.match(r"^(procedure|function)\b",
                                       lines[heads[1]]):
            subprograms.add(u)
    for p, lines in files.items():
        for k, x in enumerate(lines):
            m = re.match(r"^(\s+)generic\s*$", x)
            if not m:
                continue
            for i, y in enumerate(lines[k + 1:]):
                mm = re.match(r"^%s(package|procedure|function)\s+(\w+)"
                              % m.group(1), y)
                if mm:
                    formals[unit_of(p) + "." + mm.group(2).lower()] = {
                        f.lower() for x in lines[k:k + 1 + i]
                        for f in FORMAL.findall(x)}
                    n, u = mm.group(2).lower(), unit_of(p)
                    n = n[len(u) + 2:] if n.startswith(u + "__") else n
                    sub = mm.group(1).lower() != "package"
                    tfiles = [q for q in files if unit_of(q) == u
                              or unit_of(q).startswith(u + "__")]
                    pres = set()
                    for q in tfiles:
                        pres |= prefixes(files[q], n, sub)
                    #  Not the name of an instance's copy of the body.
                    pres = {q for q in pres if not re.search(r"gp\d+__", q)}
                    generics.setdefault(u + "." + n,
                                        (n, tfiles, pres, tfiles))
                    if sub:
                        subprograms.add(u + "." + n)
                    break

    fewer, unchecked = [], []

    #  Where each generic's template lies: every line of a library
    #  generic's files, the body of a generic declared inside a unit.
    regions = {}
    for G, (n, tfiles, tpres, ufiles) in generics.items():
        if "." not in G:
            for q in ufiles:
                regions.setdefault(q, []).append((G, 0, len(files[q])))
            continue
        for q in tfiles:
            lines = files[q]
            for k, x in enumerate(lines):
                m = END_NAME.match(x)
                if not m or m.group(2).lower() not in tpres:
                    continue
                lo = 0
                for j in range(k - 1, -1, -1):
                    if re.match(r"^%s(procedure|function|package\s+body)\s"
                                % m.group(1), lines[j]):
                        lo = j
                        break
                regions.setdefault(q, []).append((G, lo, k))

    def template_of(p, k):
        """The innermost generic whose template holds line k of p."""
        inside = [(lo, G) for G, lo, hi in regions.get(p, ()) if lo <= k <= hi]
        return max(inside)[1] if inside else None

    ends = {p: sorted({m.group(2).lower() for m in map(END_NAME.match, lines)
                       if m}) for p, lines in files.items()}

    def expansions(f, inst, sub, base):
        """The expanded prefixes of an instance named inst in f, under
        the prefix base if one is given. GNAT names the body of an
        instance of a generic subprogram <inst>GPnnn__<inst>R, or <inst>
        for a library unit."""
        head = re.escape(base) + "__" if base else ""
        found = set()
        #  A subprogram's instance named <inst> alone only at library
        #  level: elsewhere <unit>__<inst> names what is nested in it.
        for tail in ([r"%sgp\d+__%sr" % (inst, inst), inst] if sub
                     else [inst]):
            rx = re.compile(r"^(%s(?:\w+?__)*?%s)(?:__|$)" % (head, tail))
            found = {m.group(1) for m in map(rx.match, ends[f]) if m}
            if found:
                break
        return {q for q in found
                if not any(r != q and r.endswith("__" + q) for r in found)}

    #  The instances, from the source lines "X is new G" of every unit.
    #  One outside every template is expanded in its own unit. One inside
    #  a generic's template is expanded again, without source lines, in
    #  each instance of that generic: it is followed there.
    real, nested = {}, set()
    for p, lines in files.items():
        for k, x in enumerate(lines):
            if not x.startswith("-- "):
                continue
            joined, j = x, k + 1
            while j < len(lines) and j < k + 40 and joined.count("-- ") < 4:
                if lines[j].startswith("-- "):
                    joined += " " + re.sub(r"^-- \d+:", "", lines[j])
                j += 1
            m = NEW_INSTANCE.match(joined)
            if not m:
                continue
            inst, gname = m.group(2).lower(), m.group(3).lower()
            sub = m.group(1).lower() != "package"
            last = gname.split(".")[-1]
            keys = [g for g in {
                gname.replace(".", "__"), unit_of(p) + "." + last,
                gname.rsplit(".", 1)[0].replace(".", "__") + "." + last}
                    if g in generics]
            if not keys:
                #  A generic named through a use clause or a renaming:
                #  by its own name, if one generic has it.
                keys = [g for g in generics
                        if g.split(".")[-1].split("__")[-1] == last]
                if len(keys) > 1:
                    unchecked.append(("/".join(sorted(keys)), inst,
                                      "more than one generic named " + last))
                    continue
            for g in keys:
                G = template_of(p, k)
                if G is not None:
                    nested.add((g, G, inst, sub))
                    continue
                found = expansions(p, inst, sub, None)
                if not found:
                    unchecked.append((g, inst, "no body of the instance "
                                      "found in " + os.path.basename(p)))
                for pre in found:
                    real.setdefault(g, set()).add((p, pre))
    done, changed = set(), True
    while changed:
        changed = False
        for g, G, inst, sub in sorted(nested):
            for f, base in sorted(real.get(G, ())):
                if (g, inst, f, base) in done:
                    continue
                done.add((g, inst, f, base))
                changed = True
                #  Inside an instance of a generic subprogram, GNAT names
                #  the nested entities after the instance (<unit>__<inst>),
                #  not after its body (<inst>GPnnn__<inst>R).
                alias = re.sub(r"(\w+?)gp\d+__\1r$", r"\1", base)
                found = (expansions(f, inst, sub, base)
                         | expansions(f, inst, sub, alias))
                if not found:
                    unchecked.append((g, base + "." + inst, "no body of the "
                                      "instance found in " +
                                      os.path.basename(f)))
                for pre in found:
                    real.setdefault(g, set()).add((f, pre))

    n_generics = n_instances = n_compared = 0
    for g, (n, tfiles, pres, _) in sorted(generics.items()):
        template = {}
        for q in tfiles:
            for pre in pres:
                for s, counts in bodies(files[q], pre).items():
                    t = template.setdefault(s, {})
                    for c, k in counts.items():
                        t[c] = t.get(c, 0) + k
        if g not in real:
            continue
        #  A formal package is expanded in the generic's own code, but in
        #  an instance it is the actual package, expanded where it is
        #  declared: its bodies are not the generic's.
        template = {s2: c for s2, c in template.items()
                    if s2.split("__")[0] not in formals.get(g, ())}
        if g in subprograms and "" not in template:
            unchecked.append((g, "-", "no body of the generic found"))
            continue
        pairs = [(s, c, k) for s, counts in template.items()
                 for c, k in counts.items() if c in names]
        if not pairs:
            continue
        n_generics += 1
        for p, ipre in sorted(real[g]):
            ib = bodies(files[p], ipre)
            #  What is nested in an instance of a generic subprogram is
            #  named after the instance, not after its body.
            alias = re.sub(r"(\w+?)gp\d+__\1r$", r"\1", ipre)
            if alias != ipre:
                for s2, counts in bodies(files[p], alias).items():
                    ib.setdefault(s2, counts)
            if not ib:
                unchecked.append((g, ipre, "no body of the instance found "
                                  "in " + os.path.basename(p)))
                continue
            n_instances += 1
            for s, c, k in pairs:
                if s not in ib:
                    unchecked.append((g, ipre, "no body %s in the instance"
                                      % (s or ipre)))
                    continue
                n_compared += 1
                if ib[s].get(c, 0) < k:
                    fewer.append((g, ipre, s or ipre, c, k, ib[s].get(c, 0)))
    return fewer, unchecked, (n_generics, n_instances, n_compared)


def report_instances(label, fewer, unchecked, counts):
    print("check-dropped-calls: %s: generic bodies: %d generics, %d "
          "instances, %d bodies and names compared, %d with fewer calls"
          % ((label,) + counts + (len(fewer),)))
    for g, inst, body, name, k, i in fewer:
        print("  %s, instance %s, body %s: %d call(s) to %s in the generic, "
              "%d in the instance" % (g, inst, body, k, name, i))
    for g, inst, why in unchecked:
        print("  %s, instance %s: not checked: %s" % (g, inst, why))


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
    if len(argv) == 3 and argv[1] == "--generics-classify":
        runtime = runtime_sources(os.getcwd())
        if runtime is None:
            print("check-dropped-calls: the runtime's sources not found")
            return 2
        fewer, unchecked, counts = check_instances(argv[2], runtime)
        report_instances(argv[2], fewer, unchecked, counts)
        return 2 if unchecked else (1 if fewer else 0)
    if len(argv) != 1:
        sys.stderr.write(__doc__)
        return 2
    root = os.getcwd()
    status = 0
    runtime = runtime_sources(root)
    if runtime is None:
        print("check-dropped-calls: the runtime's sources not found")
        return 2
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
            #  The whole tree: SPARKlib's units, compiled above the
            #  repository's part, hold ghost homonyms and generics too.
            fewer, unchecked, icounts = check_instances(
                os.path.join(work, "dg"), runtime)
            report_instances(label, fewer, unchecked, icounts)
            if unchecked:
                status = 2
            elif fewer and status == 0:
                status = 1
    finally:
        shutil.rmtree(work, ignore_errors=True)
    if status == 0:
        print("check-dropped-calls: no call dropped")
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv))
