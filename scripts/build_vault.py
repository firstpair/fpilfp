#!/usr/bin/env python3
"""Build the Obsidian vault edition.

Output: book/dist-obsidian/<vault name>/ and build/fpilfp-vault.zip.
The vault needs core Obsidian only.  Each chapter is one note; links between
chapters are wikilinks; Home.md is the entry note.  `<Book>/_data/units.jsonl`
is the chapter ledger the First Pair publisher looks for.
"""
import json, pathlib, re, shutil, sys, zipfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
TITLE = json.loads((ROOT / "book.build.json").read_text())["title"]
AUTHOR = "Alexy Khrabrov, Compiler"
BOOK_DIR = "Book"
OUT = ROOT / "book" / "dist-obsidian" / TITLE
REPO = "https://github.com/firstpair/fpilfp"
ORIGINAL = "https://lean-lang.org/functional_programming_in_lean/"
UNNUMBERED = {"00", "12"}


def note_name(nn: str, title: str) -> str:
    plain = re.sub(r"[`*_]", "", title)
    plain = re.sub(r'[\\/:|#^\[\]?"<>]', "", plain)
    return f"{nn} {plain}"


def sections(text: str) -> list[str]:
    out, fence = [], False
    for line in text.split("\n"):
        if line.startswith("```"):
            fence = not fence
        elif line.startswith("## ") and not fence:
            out.append(line[3:].strip())
    return out


def find_cover():
    for p in sorted((ROOT / "cover").glob("fpilfp-cover.*")):
        if p.suffix.lower() in (".png", ".jpg", ".jpeg", ".webp"):
            return p
    return None


def main() -> None:
    files = sorted((ROOT / "book").glob("[0-9][0-9]-*.md"))
    chapters = []
    for p in files:
        text = p.read_text(encoding="utf-8")
        title = text.split("\n", 1)[0][2:].strip()
        chapters.append((p.stem, p.name[:2], title, note_name(p.name[:2], title), text))
    name_of = {stem: name for stem, _, _, name, _ in chapters}

    if OUT.exists():
        shutil.rmtree(OUT)
    (OUT / BOOK_DIR / "_data").mkdir(parents=True)
    shutil.copytree(ROOT / "book" / "art", OUT / BOOK_DIR / "art")
    (OUT / ".obsidian").mkdir()

    units, n = [], 0
    for i, (stem, nn, title, name, text) in enumerate(chapters):
        n += nn not in UNNUMBERED
        body = text.replace("```lean,nocheck", "```lean")
        body = re.sub(r'!\[[^\]]*\]\((art/[^)]+)\)\{width=\d+% alt="([^"]+)"\}',
                      r'![\2](\1)', body)
        body = re.sub(r"\[([^\]]+)\]\((\d\d-[a-z-]+)\.md\)",
                      lambda m: f"[[{name_of[m.group(2)]}|{m.group(1).strip('*')}]]", body)
        if re.search(r"\]\([^)]*\.md[)#]", body):
            sys.exit(f"{stem}: a link to a Markdown file was not rewritten")
        nav = []
        if i:
            nav.append(f"Previous: [[{chapters[i - 1][3]}]]")
        if i + 1 < len(chapters):
            nav.append(f"Next: [[{chapters[i + 1][3]}]]")
        front = ["---", f'title: "{title.replace(chr(34), "")}"', f'book: "{TITLE}"', f'author: "{AUTHOR}"']
        if nn not in UNNUMBERED:
            front.append(f"chapter: {n}")
        front += ["tags:", "  - fpilfp", "---", ""]
        note = "\n".join(front) + body.rstrip("\n") + "\n\n---\n\n" + " · ".join(nav + ["[[Home]]"]) + "\n"
        (OUT / BOOK_DIR / f"{name}.md").write_text(note, encoding="utf-8")
        units.append({"id": f"chapter:{BOOK_DIR}/{name}", "kind": "chapter",
                      "note_path": f"{BOOK_DIR}/{name}", "title": re.sub(r"[`*]", "", title),
                      "number": n if nn not in UNNUMBERED else None, "sections": sections(text)})
    (OUT / BOOK_DIR / "_data" / "units.jsonl").write_text(
        "".join(json.dumps(u, ensure_ascii=False) + "\n" for u in units), encoding="utf-8")

    toolchain = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    version = (ROOT / "VERSION").read_text().strip()
    cover = find_cover()
    home = [f"# {TITLE}", ""]
    if cover:
        shutil.copy(cover, OUT / f"cover{cover.suffix}")
        home += [f"![[cover{cover.suffix}|320]]", ""]
    home += [f"{AUTHOR}. Based on [*Functional Programming in Lean*]({ORIGINAL}) by David Thrane Christiansen.", "",
             "Lean 4 as a programming language, for readers who already know functional programming. "
             f"All listings are checked with Lean {toolchain}. New to this vault? Read the [[Guide]].", "",
             "## Chapters", ""]
    for u, (_, nn, title, name, _) in zip(units, chapters):
        label = f"{u['number']}. " if u["number"] else ""
        home.append(f"- {label}[[{name}|{u['title']}]]")
        if u["sections"]:
            home.append("  - " + " · ".join(re.sub(r"[`*\[\]]", "", s) for s in u["sections"]))
    home += ["", "## License", "",
             "Copyright Alexy Khrabrov 2026. Adapted from *Functional Programming in Lean*, copyright Microsoft "
             "Corporation 2023 and Lean FRO, LLC 2023–2026. Both works are licensed under "
             "[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Details are in [[12 Acknowledgments]].", ""]
    (OUT / "Home.md").write_text("\n".join(home), encoding="utf-8")

    guide = f"""# Guide to this vault

This folder is an [Obsidian](https://obsidian.md) vault holding *{TITLE}*. It uses core Obsidian only, with no community plugins, so nothing asks for Restricted mode to be turned off.

## Opening it

1. Install Obsidian from <https://obsidian.md>.
2. Unzip the vault and choose **Open folder as vault** in Obsidian, pointing at this folder.
3. Open [[Home]]. It lists the chapters in order.

On a phone or tablet, put the folder where Obsidian can see it (iCloud Drive's Obsidian folder on iOS, any folder on Android) and open it from the vault switcher.

## Reading

- Each chapter is one note in the `{BOOK_DIR}` folder. The **Outline** pane shows its sections.
- Every chapter ends with links to the previous and next chapter and back to Home.
- References between chapters are links. The **Backlinks** pane on a chapter shows where the rest of the book refers to it.
- Lean listings are fenced `lean` blocks. Compiler output follows a listing in a `text` block. Obsidian does not color Lean; the listings are the same text the compiler checked.
- Reading view (the book icon, or Cmd/Ctrl-E) is the comfortable mode for a chapter.

## Running the code

The listings are checked against Lean {toolchain}. The source repository, <{REPO}>, has the script that extracts and compiles them and the three example projects (`feline`, `doug`, `insertion-sort`).

## Your notes

Write notes beside the book, not in it: an update replaces the `{BOOK_DIR}` folder, `Home.md` and `Guide.md`. Notes you keep in your own folders and link to chapters survive an update.

## Build identity

- Book version: {version}
- Lean: {toolchain}
- Source: <{REPO}>
"""
    (OUT / "Guide.md").write_text(guide, encoding="utf-8")

    obs = OUT / ".obsidian"
    (obs / "community-plugins.json").write_text("[]\n")
    (obs / "core-plugins.json").write_text(json.dumps(
        ["file-explorer", "search", "bookmarks", "outline", "backlink", "graph", "page-preview"], indent=2) + "\n")
    (obs / "app.json").write_text(json.dumps(
        {"defaultViewMode": "preview", "readableLineLength": True, "showLineNumber": False,
         "alwaysUpdateLinks": True}, indent=2) + "\n")
    (obs / "bookmarks.json").write_text(json.dumps({"items": [
        {"type": "file", "ctime": 0, "path": "Home.md"}, {"type": "file", "ctime": 0, "path": "Guide.md"}]}, indent=2) + "\n")

    archive = ROOT / "build" / "fpilfp-vault.zip"
    archive.parent.mkdir(exist_ok=True)
    with zipfile.ZipFile(archive, "w", zipfile.ZIP_DEFLATED) as z:
        for p in sorted(OUT.rglob("*")):
            if p.is_file():
                z.write(p, pathlib.Path(TITLE) / p.relative_to(OUT))
    print(f"vault: {len(chapters)} chapter notes in {OUT.relative_to(ROOT)}; {archive.relative_to(ROOT)}"
          + ("" if cover else "; no cover"))


if __name__ == "__main__":
    main()
