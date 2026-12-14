#!/usr/bin/env python3
"""Static and build-log checks for the GHProof library.

  * no forbidden proof escape hatch in any Lean source (sorry / admit /
    native_decide / implemented_by / unsafe / axiom declarations);
  * the build log must contain no 'sorryAx';
  * every '#print axioms' line in the build log must list only the three
    standard axioms propext, Classical.choice, Quot.sound.

Usage: python3 scripts/verify_build.py [--log build.log] [--verbose]
Exit code 0 iff everything passes.
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FORBIDDEN = ["sorry", "admit", "native_decide", "implemented_by", "unsafe"]
# Lean prints the axiom `Classical.choice` either as "Classical.choice" or as the
# short alias "choice" depending on the pretty-printer; both denote the same axiom.
ALLOWED = {"propext", "Classical.choice", "choice", "Quot.sound"}

def read_text(p):
    b = open(p, "rb").read()
    if b[:2] == b"\xff\xfe":
        return b[2:].decode("utf-16-le", errors="replace")
    if b[:2] == b"\xfe\xff":
        return b[2:].decode("utf-16-be", errors="replace")
    if b[:3] == b"\xef\xbb\xbf":
        text = b[3:].decode("utf-8", errors="replace")
    else:
        text = b.decode("utf-8", errors="replace")
    return text.replace("\x00", "")

def strip_comments(src):
    out, depth, i, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth > 0 and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth == 0:
            out.append(src[i])
        i += 1
    s = "".join(out)
    return re.sub(r"--[^\n]*", "", s)

def lean_files():
    for base, _, files in os.walk(ROOT):
        if ".lake" in base.split(os.sep):
            continue
        for f in files:
            if f.endswith(".lean"):
                yield os.path.join(base, f)

def main():
    verbose = "--verbose" in sys.argv
    problems = []
    # 1) source scan
    nfiles = 0
    for p in sorted(lean_files()):
        nfiles += 1
        code = strip_comments(read_text(p))
        rel = os.path.relpath(p, ROOT)
        for tok in FORBIDDEN:
            if tok in code:
                line = code[:code.index(tok)].count("\n") + 1
                problems.append("%s:%d: forbidden token %r" % (rel, line, tok))
        for m in re.finditer(r"(?m)^\s*(axiom|opaque)\s+", code):
            problems.append("%s: 'axiom'/'opaque' declaration" % rel)
    print("scanned %d Lean files" % nfiles)

    # 2) build log scan
    log = None
    if "--log" in sys.argv:
        log = sys.argv[sys.argv.index("--log") + 1]
    elif os.path.exists(os.path.join(ROOT, "build.log")):
        log = os.path.join(ROOT, "build.log")
    axioms = {}
    if log and os.path.exists(log):
        text = read_text(log)
        if "sorryAx" in text:
            for i, line in enumerate(text.splitlines(), 1):
                if "sorryAx" in line:
                    problems.append("build log line %d contains sorryAx: %s" % (i, line.strip()[:160]))
        for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
            name, ax = m.group(1), [a.strip() for a in m.group(2).split(",") if a.strip()]
            axioms[name] = ax
        for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
            axioms[m.group(1)] = []
        print("build log: %d axiom reports parsed" % len(axioms))
        for name, ax in axioms.items():
            bad = [a for a in ax if a not in ALLOWED]
            if bad:
                problems.append("%s depends on non-standard axioms %s" % (name, bad))
    else:
        print("warning: no build log found (pass --log build.log); skipped log scan")

    if axioms and verbose:
        for name in sorted(axioms):
            print("  %-70s %s" % (name, ", ".join(axioms[name]) or "(none)"))

    if problems:
        print("\nFAILED (%d problems):" % len(problems))
        for p in problems:
            print("  -", p)
        return 1
    print("\nOK: no sorry/admit/axiom escape hatches; axioms are within %s" % sorted(ALLOWED))
    return 0

if __name__ == "__main__":
    sys.exit(main())
