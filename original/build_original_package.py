#!/usr/bin/env python3
# /// script
# dependencies = ["lxml"]
# ///
"""Package the original book for the First Pair library, beside the adaptation.

Reads original/Functional Programming in Lean.epub (built by fpil_to_epub_v3.py)
and writes book/dist-original/ with the EPUB, a single-file HTML made from the
same pages, a PDF printed from that HTML with headless Chrome, and VERSION.md.
The text is unchanged; only the container differs.

Run: uv run original/build_original_package.py
"""
import base64, datetime, pathlib, re, shutil, subprocess, sys, tempfile, zipfile
from html import escape as esc
from lxml import etree, html as lhtml

ROOT = pathlib.Path(__file__).resolve().parent.parent
EPUB = ROOT / "original" / "Functional Programming in Lean.epub"
DIST = ROOT / "book" / "dist-original"
STEM = "fpilfp"
CHROME = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
XH = "{http://www.w3.org/1999/xhtml}"
MIME = {".woff2": "font/woff2", ".ttf": "font/ttf", ".png": "image/png", ".jpg": "image/jpeg", ".svg": "image/svg+xml"}


def data_uri(z: zipfile.ZipFile, name: str) -> str:
    kind = MIME[pathlib.PurePosixPath(name).suffix.lower()]
    return f"data:{kind};base64,{base64.b64encode(z.read(name)).decode()}"


def main() -> None:
    z = zipfile.ZipFile(EPUB)
    opf = etree.fromstring(z.read("EPUB/content.opf"))
    ns = {"o": "http://www.idpf.org/2007/opf", "dc": "http://purl.org/dc/elements/1.1/"}
    items = {i.get("id"): i.get("href") for i in opf.findall(".//o:item", ns)}
    spine = [items[r.get("idref")] for r in opf.findall(".//o:itemref", ns)]
    css = z.read("EPUB/style.css").decode()
    css = re.sub(r"@font-face\s*\{[^}]*\.ttf[^}]*\}", "", css)          # keep the compact woff2 faces only
    css = re.sub(r"url\('?(fonts/[^')]+)'?\)", lambda m: f"url({data_uri(z, 'EPUB/' + m.group(1))})", css)

    chapters = DIST / f"{STEM}-chapters"
    if chapters.exists():
        shutil.rmtree(chapters)
    (chapters / "assets" / "fonts").mkdir(parents=True)
    plain_css = re.sub(r"@font-face\s*\{[^}]*\.ttf[^}]*\}", "", z.read("EPUB/style.css").decode())
    (chapters / "assets" / "style.css").write_text(
        plain_css + "\nbody{max-width:48rem;margin:0 auto;padding:0 1.25rem}"
        "\nnav.pager{display:flex;justify-content:space-between;gap:1rem;margin:1.5rem 0;font-weight:600}\n", encoding="utf-8")
    for n in z.namelist():
        if n.startswith("EPUB/fonts/") and n.endswith(".woff2"):
            (chapters / "assets" / "fonts" / pathlib.PurePosixPath(n).name).write_bytes(z.read(n))
    pages = [n for n in spine if n != "nav.xhtml"]
    titles = {}
    for i, name in enumerate(pages):
        tree = etree.fromstring(z.read(f"EPUB/{name}"))
        titles[name] = (tree.findtext(f"{XH}head/{XH}title") or name).strip()
    for i, name in enumerate(pages):
        body = etree.fromstring(z.read(f"EPUB/{name}")).find(f"{XH}body")
        for el in body.iter():
            if not isinstance(el.tag, str):
                continue
            href = el.get("href")
            if href and not re.match(r"[a-z]+:", href) and not href.startswith("#"):
                el.set("href", href.replace(".xhtml", ".html"))
            src = el.get("src")
            if src and not src.startswith("data:"):
                el.set("src", data_uri(z, "EPUB/" + src))
        inner = "".join(etree.tostring(c, encoding="unicode") for c in body)
        frag = lhtml.fromstring("<div>" + inner.replace(' xmlns="http://www.w3.org/1999/xhtml"', "").replace(' xmlns:epub="http://www.idpf.org/2007/ops"', "") + "</div>")
        content = "".join(lhtml.tostring(c, encoding="unicode") for c in frag)
        prev = f'<a href="{pages[i-1][:-6]}.html">← {esc(titles[pages[i-1]])}</a>' if i else "<span></span>"
        nxt = f'<a href="{pages[i+1][:-6]}.html">{esc(titles[pages[i+1]])} →</a>' if i + 1 < len(pages) else "<span></span>"
        pager = f'<nav class="pager">{prev}<a href="index.html">Contents</a>{nxt}</nav>'
        (chapters / f"{name[:-6]}.html").write_text(
            f'<!DOCTYPE html>\n<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">'
            f'<title>{esc(titles[name])}</title><link rel="stylesheet" href="assets/style.css"></head><body>{pager}{content}{pager}</body></html>\n', encoding="utf-8")
    listing = "".join(f'<li><a href="{n[:-6]}.html">{esc(titles[n])}</a></li>' for n in pages)
    (chapters / "index.html").write_text(
        f'<!DOCTYPE html>\n<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">'
        f'<title>Functional Programming in Lean</title><link rel="stylesheet" href="assets/style.css"></head><body><main>'
        f'<h1>Functional Programming in Lean</h1><p>David Thrane Christiansen</p><ol>{listing}</ol></main></body></html>\n', encoding="utf-8")

    parts = []
    for name in spine:
        if name == "nav.xhtml":
            continue
        page = pathlib.PurePosixPath(name).stem
        body = etree.fromstring(z.read(f"EPUB/{name}")).find(f"{XH}body")
        for el in body.iter():
            if not isinstance(el.tag, str):
                continue
            if el.get("id"):
                el.set("id", f"{page}--{el.get('id')}")
            href = el.get("href")
            if href and not re.match(r"[a-z]+:", href):
                target, _, frag = href.partition("#")
                tpage = pathlib.PurePosixPath(target).stem if target else page
                el.set("href", f"#{tpage}--{frag}" if frag else f"#{tpage}")
            src = el.get("src")
            if src and not src.startswith("data:"):
                el.set("src", data_uri(z, "EPUB/" + src))
        inner = "".join(etree.tostring(c, encoding="unicode") for c in body)
        inner = inner.replace(' xmlns="http://www.w3.org/1999/xhtml"', "").replace(' xmlns:epub="http://www.idpf.org/2007/ops"', "")
        parts.append(f'<div class="page" id="{page}">{inner}</div>')

    doc = lhtml.fromstring("<div>" + "\n".join(parts) + "</div>")           # XHTML to HTML serialization
    body = "".join(lhtml.tostring(c, encoding="unicode") for c in doc)
    title = "Functional Programming in Lean"
    extra = (".page{break-before:page} .page:first-child{break-before:auto} body{max-width:48rem;margin:0 auto;padding:0 1.25rem}"
             "@media print{body{max-width:none;padding:0} code.hl.lean.block,pre{white-space:pre-wrap;overflow-wrap:anywhere}}"
             "@page{size:letter;margin:0.9in}")
    page = (f'<!DOCTYPE html>\n<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">'
            f'<title>{title}</title><meta name="author" content="David Thrane Christiansen"><style>{css}\n{extra}</style></head><body>{body}</body></html>\n')

    DIST.mkdir(parents=True, exist_ok=True)
    (DIST / f"{STEM}.html").write_text(page, encoding="utf-8")
    (DIST / f"{STEM}.epub").write_bytes(EPUB.read_bytes())
    with tempfile.TemporaryDirectory() as profile:
        subprocess.run([CHROME, "--headless=new", "--disable-gpu", f"--user-data-dir={profile}", "--no-pdf-header-footer",
                        f"--print-to-pdf={DIST / (STEM + '.pdf')}", (DIST / f"{STEM}.html").as_uri()],
                       check=True, capture_output=True, timeout=600)
    commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    lean = re.search(r"Lean (\d+\.\d+\.\d+)", page)
    version = lean.group(1) if lean else "4.33.0"
    (DIST / "VERSION.md").write_text("\n".join(f"{k}: {v}" for k, v in [
        ("title", title), ("author", "David Thrane Christiansen"), ("title_stem", STEM), ("edition", "full"),
        ("version", version), ("version_stamp", f"{version}-{commit[:8]}"), ("source_commit", commit),
        ("built_at", datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")),
        ("pdf_file", f"{STEM}.pdf"), ("epub_file", f"{STEM}.epub"), ("html_file", f"{STEM}.html"), ("html_chapters_dir", f"{STEM}-chapters"),
        ("html_title", title)]) + "\n", encoding="utf-8")
    print(f"original package: {len(parts)} pages -> {DIST.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
