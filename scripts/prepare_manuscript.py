#!/usr/bin/env python3
"""Assemble book/*.md into the single manuscript the First Pair builder reads.

Writes book/build/manuscript.md.  Each chapter keeps its `# Title` heading and
gains the anchor `chapter-NN`; links between chapter files become links to
those anchors (the builder rejects any link to a .md file); the `lean,nocheck`
fence tag, which Pandoc does not parse, becomes `lean`.
"""
import pathlib, re

ROOT = pathlib.Path(__file__).resolve().parent.parent
UNNUMBERED = {"00", "12"}


def main() -> None:
    parts = []
    for path in sorted((ROOT / "book").glob("[0-9][0-9]-*.md")):
        nn = path.name[:2]
        text = path.read_text(encoding="utf-8").replace("```lean,nocheck", "```lean")
        head, _, rest = text.partition("\n")
        attrs = f"#chapter-{nn}" + (" .unnumbered" if nn in UNNUMBERED else "")
        text = f"{head} {{{attrs}}}\n{rest}"
        text = re.sub(r"\]\((\d\d)-[a-z-]+\.md\)", r"](#chapter-\1)", text)
        if re.search(r"\]\([^)]*\.md[)#]", text):
            raise SystemExit(f"{path.name}: a link to a Markdown file was not rewritten")
        parts.append(text.rstrip("\n"))
    out = ROOT / "book" / "build" / "manuscript.md"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text("\n\n".join(parts) + "\n", encoding="utf-8")
    print(f"manuscript: {len(parts)} chapters -> {out.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
