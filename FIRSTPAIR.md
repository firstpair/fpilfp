# FirstPair Library Contract

slug: fpilfp
shelf: programming, querygraph
default_edition: full

This file is the library deployment contract read by the centralized FirstPair
publisher (`~/src/firstpair`). Keep the key-value header simple and unbulleted.

## Ownership

This repository owns the manuscript of *Functional Programming in Lean for
Functional Programmers* (`book/NN-*.md`, assembled into
`book/build/manuscript.md` by `scripts/prepare_manuscript.py`), its metadata
(`book/metadata.yaml`), the 2D cover and banner (`cover/fpilfp-2d-cover.png`
and `cover/fpilfp-2d-headboard.png`), `book.build.json`,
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

## Publish Edition 2D

The [book page](https://firstpair.org/books/fpilfp/) lists four texts.
The [first edition](https://firstpair.org/read/fpilfp/) keeps the base
routes and its published 1.0.0-eebaeb90 files. Christiansen's
[original](https://firstpair.org/read/fpilfp/original/) has the version
ID `original`. The [second edition](https://firstpair.org/read/fpilfp/second-edition/)
keeps its published 2.0.0-a38a683f files under `second-edition`.
This checkout builds [2D · Dudley](https://firstpair.org/read/fpilfp/2d/).
Use `--version 2d` to keep all three earlier texts available.
Select the vault by name so that an older build cannot be picked up.

Quit Obsidian before building or packaging the vault. Build from a clean,
pushed commit. Dry run first, then repeat without the last line of flags.

```sh
repo="$(git rev-parse --show-toplevel)"
vault="book/dist-obsidian/$(python3 -c 'import json; print(json.load(open("book.build.json"))["title"])')"
cd "$HOME/src/firstpair"
npm run library:publish -- "$repo" \
  --version 2d --version-label "2D · Dudley" \
  --vault-dir "$vault" \
  --dry-run --no-build --no-smoke --no-deploy --no-icloud
```
