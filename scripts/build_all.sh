#!/usr/bin/env bash
# Build every edition: PDF, EPUB and reader HTML (First Pair builder), the
# Obsidian vault, and the web edition with the downloads linked from its
# title page.  Outputs: book/dist/, book/dist-obsidian/, build/site/.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
builder="${FIRSTPAIR_HOME:-$HOME/src/firstpair}/publishing/scripts/build-library-book.sh"

python3 scripts/check_lean.py
"$builder" --repo-root "$root"
python3 scripts/build_vault.py
title="$(python3 -c 'import json; print(json.load(open("book.build.json"))["title"])')"
python3 scripts/check-obsidian-vault.py "book/dist-obsidian/$title"
python3 scripts/build_site.py --downloads
mkdir -p build/site/downloads
cp book/dist/fpilfp.pdf book/dist/fpilfp.epub build/fpilfp-vault.zip build/site/downloads/
echo "done: book/dist/fpilfp.{pdf,epub,html}, build/fpilfp-vault.zip, build/site/index.html"
