#!/bin/sh
# Build build/fpilfp.epub and build/fpilfp.html from book/*.md with pandoc.
set -eu
cd "$(dirname "$0")/.."
mkdir -p build/pandoc
# pandoc reads the first word of an info string as the language; rewrite
# `lean,nocheck` and turn links between chapter files into in-book anchors.
for f in book/[0-9][0-9]-*.md; do
  sed -e 's/^```lean,nocheck/```lean/' \
      -e 's/](\([0-9][0-9]-[a-z-]*\)\.md)/](#\1)/g' "$f" |
  awk -v id="$(basename "$f" .md)" 'NR==1 && /^# / {
        un = (id ~ /^(00|12)-/) ? " .unnumbered" : ""
        print $0 " {#" id un "}"; next } { print }' \
      > "build/pandoc/$(basename "$f")"
done
common="--from=markdown+smart --resource-path=book:. --toc --toc-depth=2 --number-sections --syntax-highlighting=none
  --metadata=lang:en-US --metadata=rights:CC-BY-4.0"
title="$(python3 -c 'import json; print(json.load(open("book.build.json"))["title"])')"
cover="$(python3 -c 'import json; print(json.load(open("book.build.json"))["epub"]["coverImage"])')"
# shellcheck disable=SC2086
pandoc $common --metadata title="$title" --metadata author="Alexy Khrabrov, Compiler" \
  --metadata subtitle="Based on Functional Programming in Lean by David Thrane Christiansen" \
  --epub-cover-image="$cover" -o build/fpilfp.epub build/pandoc/*.md
# shellcheck disable=SC2086
pandoc $common --standalone --embed-resources --metadata title="$title" --metadata author="Alexy Khrabrov, Compiler" \
  -o build/fpilfp.html book/cover.md build/pandoc/*.md
ls -l build/fpilfp.epub build/fpilfp.html
