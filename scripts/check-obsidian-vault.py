#!/usr/bin/env python3
"""Check a built vault: scripts/check-obsidian-vault.py <vault dir>.

The First Pair publisher runs this before it accepts the vault.  It checks
that the entry notes and the chapter ledger exist, that every wikilink and
embed resolves, that no link points at a Markdown source file, that every
ledger entry has its note, and that no personal workspace state is shipped.
"""
import json, pathlib, re, sys


def outside_code(text: str) -> str:
    text = re.sub(r"^```.*?^```[ \t]*$", "", text, flags=re.S | re.M)
    return re.sub(r"`[^`\n]*`", "", text)


def main(directory: str) -> int:
    d, bad = pathlib.Path(directory), []
    notes = [p for p in d.rglob("*.md") if ".obsidian" not in p.parts]
    names = {p.stem for p in notes} | {p.name for p in d.rglob("*") if p.is_file()}
    for required in ("Home.md", "Guide.md", ".obsidian/core-plugins.json", ".obsidian/community-plugins.json"):
        if not (d / required).is_file():
            bad.append(f"missing {required}")
    for banned in (".obsidian/workspace.json", ".obsidian/workspaces.json", ".obsidian/workspace-mobile.json"):
        if (d / banned).exists():
            bad.append(f"personal state shipped: {banned}")
    ledgers = list(d.glob("*/_data/units.jsonl"))
    if len(ledgers) != 1:
        bad.append(f"expected one */_data/units.jsonl, found {len(ledgers)}")
    for ledger in ledgers:
        units = [json.loads(l) for l in ledger.read_text(encoding="utf-8").splitlines() if l.strip()]
        for u in units:
            if not (d / f"{u['note_path']}.md").is_file():
                bad.append(f"ledger entry without note: {u['note_path']}")
        chapter_notes = [p for p in ledger.parent.parent.glob("*.md")]
        if len(units) != len(chapter_notes):
            bad.append(f"{len(units)} ledger entries but {len(chapter_notes)} chapter notes")
    for p in notes:
        prose = outside_code(p.read_text(encoding="utf-8"))
        for m in re.finditer(r"!?\[\[([^\]|#]+)(?:#[^\]|]*)?(?:\|[^\]]*)?\]\]", prose):
            if m.group(1).strip() not in names:
                bad.append(f"{p.name}: link to missing note [[{m.group(1)}]]")
        for m in re.finditer(r"\]\(([^)\s]+)\)", prose):
            asset = p.parent / m[1]
            if m[1].startswith("art/") and ".." not in asset.parts and asset.is_file():
                continue
            if not re.match(r"(https?:|mailto:|#)", m.group(1)):
                bad.append(f"{p.name}: relative link {m.group(1)}")
    if json.loads((d / ".obsidian/community-plugins.json").read_text() or "[]"):
        bad.append("community plugins are enabled; this vault ships none")
    for line in bad:
        print(line)
    print(f"{len(notes)} notes, {len(bad)} problems")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]) if len(sys.argv) == 2 else __doc__)
