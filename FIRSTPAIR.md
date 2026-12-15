# FirstPair Library Contract

slug: fpilfp
shelf: querygraph
default_edition: full

This file is the library deployment contract read by the centralized FirstPair
publisher (`~/src/firstpair`). Keep the key-value header simple and unbulleted.

## Ownership

This repository owns the manuscript of *Functional Programming in Lean for
Functional Programmers* (`book/NN-*.md`, assembled into
`book/build/manuscript.md` by `scripts/prepare_manuscript.py`), its metadata
(`book/metadata.yaml`), the cover (`cover/fpilfp-cover.png`), `book.build.json`,
the Obsidian vault builder (`scripts/build_vault.py`) with its gate
(`scripts/check-obsidian-vault.py`), and the web edition
(`scripts/build_site.py`, `web/`). FirstPair owns the unified builder, catalog,
readers, Blob uploads, and deployment.

The web edition in `build/site/` is a multi-page static site in the format of
the original book. The FirstPair library serves its own reader pages, not
custom sites, so the web edition needs a static host of its own.

## Build

```sh
scripts/build_all.sh
```

That checks the listings, then runs the FirstPair builder
(`"$HOME/src/firstpair/publishing/scripts/build-library-book.sh" --repo-root "$(git rev-parse --show-toplevel)"`),
the vault builder and the site builder.

## Publish the second edition

The [book page](https://firstpair.org/books/fpilfp/) lists three texts.
The [first edition](https://firstpair.org/read/fpilfp/) keeps the base
routes and its published 1.0.0-eebaeb90 files. Christiansen's
[original](https://firstpair.org/read/fpilfp/original/) has the version
ID `original`. This checkout builds the
[second edition](https://firstpair.org/read/fpilfp/second-edition/).
Always include `--version second-edition` to preserve the first edition.
Select the vault by name so that an older build cannot be picked up.

Quit Obsidian before building or packaging the vault. Build from a clean,
pushed commit. Dry run first, then repeat without the last line of flags.

```sh
repo="$(git rev-parse --show-toplevel)"
vault="book/dist-obsidian/$(python3 -c 'import json; print(json.load(open("book.build.json"))["title"])')"
cd "$HOME/src/firstpair"
npm run library:publish -- "$repo" \
  --version second-edition --version-label "Second Edition" \
  --vault-dir "$vault" \
  --dry-run --no-build --no-smoke --no-deploy --no-icloud
```
