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

## Publish

Dry run first, then the same command without the last line of flags.

```sh
cd "$HOME/src/firstpair"
npm run library:publish -- "$HOME/icloud/Lean/FPIL" \
  --title "Functional Programming in Lean for Functional Programmers" \
  --kicker "Finished book" --tags "finished,lean,functional-programming,dependent-types,proofs" \
  --description "Lean 4 as a programming language, for readers who already program in Haskell, OCaml, Standard ML, Scala, Rust, Erlang, Elixir, Clojure or F#. An adaptation of Functional Programming in Lean by David Thrane Christiansen: totality, dependent types, propositions and proofs, tactics, and proofs about fast code." \
  --vault \
  --dry-run --no-build --no-smoke --no-deploy --no-icloud
```
