#!/usr/bin/env python3
"""Measure verbatim overlap between each chapter's prose and the original FPIL.

Uses litvoice's transparent lexical-overlap check (litvoice.similarity).  Code
listings are removed from both sides first: the examples are shared on purpose
and credited, while the prose is meant to be new.

Usage: uv run --with-editable ~/src/litvoice scripts/overlap.py ORIGINAL_MD_DIR
  ORIGINAL_MD_DIR holds the original converted to Markdown, one file per page
  (for instance by running pandoc over the XHTML files of original/*.epub).
"""
import pathlib, re, sys
from litvoice.similarity import check_similarity

ROOT = pathlib.Path(__file__).resolve().parent.parent
CODE = re.compile(r"^```.*?^```[ \t]*$", re.S | re.M)


# The credit line the license requires, book titles, and URLs are verbatim by
# necessity; they are not prose and are left out of the comparison.
REQUIRED = re.compile(
    r"https?://\S+|David Thrane Christiansen|Functional Programming in Lean"
    r"|Microsoft Corporation 2023|Lean FRO,? LLC 2023\S*", re.I)


def prose(path: pathlib.Path) -> str:
    text = CODE.sub("\n", path.read_text(encoding="utf-8"))
    text = re.sub(r"`[^`\n]*`", " ", text)
    return REQUIRED.sub(" | ", re.sub(r"\s+", " ", text))


def main() -> int:
    original = " \n".join(prose(p) for p in sorted(pathlib.Path(sys.argv[1]).glob("*.md")))
    worst = 0
    for md in sorted((ROOT / "book").glob("[0-9][0-9]-*.md")):
        report = check_similarity(prose(md), {"fpil": original})
        detail = "below the warning thresholds (run < 10 words, containment < 0.18)"
        if report.matches:
            m = report.matches[0]
            detail = (f"longest run {m.longest_run} words, "
                      f"8-gram containment {m.shingle_containment:.3f}")
        print(f"{report.decision:6} {md.name:28} {detail}")
        worst |= report.decision == "block"
    return int(worst)


if __name__ == "__main__":
    sys.exit(main())
