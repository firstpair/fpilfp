#!/usr/bin/env python3
"""Type-check every Lean listing in the book.

For each book/*.md (or the files given as arguments), all fenced blocks whose
info string is exactly `lean` are concatenated, in order, into
build/check/<chapter>.lean and compiled with `lean`.  Blocks tagged
`lean,nocheck` are skipped: they hold fragments, deliberate errors, and code
that belongs to a multi-file project under examples/.

Usage: scripts/check_lean.py [--show] [book/05-classes.md ...]
  --show   print the compiler's stdout (the #eval and #check results)
"""
import pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "build" / "check"
FENCE = re.compile(r"^```lean[ \t]*\n(.*?)^```[ \t]*$", re.S | re.M)


def extract(md: pathlib.Path) -> pathlib.Path:
    text = md.read_text(encoding="utf-8")
    parts = []
    for m in FENCE.finditer(text):
        line = text.count("\n", 0, m.start()) + 1
        parts.append(f"-- {md.name}:{line}\n{m.group(1)}")
    OUT.mkdir(parents=True, exist_ok=True)
    target = OUT / (md.stem.replace("-", "_") + ".lean")
    target.write_text("\n".join(parts), encoding="utf-8")
    return target


def main() -> int:
    args = [a for a in sys.argv[1:] if a != "--show"]
    show = "--show" in sys.argv
    files = [pathlib.Path(a) for a in args] or sorted((ROOT / "book").glob("[0-9][0-9]-*.md"))
    failed = 0
    for md in files:
        lean = extract(md)
        if not lean.read_text().strip():
            print(f"--   {md.name} (no checked listings)")
            continue
        r = subprocess.run(["lean", str(lean)], capture_output=True, text=True, cwd=ROOT)
        bad = r.returncode != 0 or ": error" in r.stdout
        print(f"{'FAIL' if bad else 'ok  '} {md.name}")
        if bad or show:
            sys.stdout.write(r.stdout)
            sys.stdout.write(r.stderr)
        failed += bad
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
