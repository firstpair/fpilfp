"""Check Dudley's entrances in the typeset book, including the cover in page numbers."""
from pathlib import Path
import re
import subprocess
import sys


BOOK = Path(__file__).resolve().parents[1] / "book"


def main(pdf: Path) -> None:
    titles = []
    for chapter in sorted(BOOK.glob("[0-9][0-9]-*.md")):
        text = chapter.read_text(encoding="utf-8")
        titles.extend(re.findall(r"^> \*\*(Dudley [^*]+)\*\*", text, re.M))
    if not titles or len(titles) != len(set(titles)):
        sys.exit("Expected distinct Dudley headings in the manuscript")

    result = subprocess.check_output(["pdftotext", "-layout", pdf, "-"], encoding="utf-8")
    pages = [" ".join(page.split()) for page in result.split("\f")]
    positions = []
    for title in titles:
        hits = [n for n, page in enumerate(pages, 1) if title in page]
        if len(hits) != 1:
            sys.exit(f"{title!r} should appear once, found on pages {hits}")
        positions.append(hits[0])

    gaps = [b - a for a, b in zip(positions, positions[1:])]
    errors = [f"Pages {a} to {b}, {title}" for a, b, title in
              zip(positions, positions[1:], titles[1:]) if not 3 <= b - a <= 5]
    if errors:
        sys.exit("\n".join(errors))
    print(f"{len(titles)} vignettes, pages {positions[0]}–{positions[-1]}")
    for gap in (3, 4, 5):
        print(f"{gaps.count(gap)} intervals of {gap} pages")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else BOOK / "dist" / "fpilfp.pdf")
