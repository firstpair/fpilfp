# Functional Programming in Lean for Functional Programmers

**[2D · Dudley](https://firstpair.org/read/fpilfp/2d/)** ·
[Second Edition](https://firstpair.org/read/fpilfp/second-edition/) ·
[First Edition](https://firstpair.org/read/fpilfp/) ·
[Original FPIL](https://firstpair.org/read/fpilfp/original/)

**Alexy Khrabrov, Compiler**, based on [*Functional Programming in
Lean*](https://lean-lang.org/functional_programming_in_lean/) by David Thrane
Christiansen.

A book on [Lean 4](https://lean-lang.org) as a programming language, for
readers who already program in Haskell, OCaml, Standard ML, Scala, Rust,
Erlang, Elixir, Clojure or F#. It assumes the REPL, immutable data, pure
functions, `map` and `fold`, and spends its pages on what Lean adds: totality,
dependent types, propositions and proofs, tactics, and proofs about the
performance-minded version of a program.

Start with [the counterfeit sum](docs/CounterfeitSum.lean). Change one
line and see if you can fool both the test and the proof. Chapter 1
guides you through the experiment. Chapter 10 settles how much mischief
you can get away with.

In the [preface](book/00-preface.md) you'll meet Dudley, a regular at a
West Side café. He knows `map` and `reduce`, distrusts monads and would
like to see the line you left out of the proof. His questions turn up
every three to five pages in the PDF.

## Read

| | Chapter |
|---|---|
| | [Preface to Edition 2D](book/00-preface.md) |
| 1 | [Lean from Where You Stand](book/01-orientation.md) |
| 2 | [The Core Language](book/02-core.md) |
| 3 | [Programs, IO, and Lake](book/03-programs.md) |
| 4 | [Propositions, Proofs, and Indexing](book/04-evidence.md) |
| 5 | [Type Classes](book/05-classes.md) |
| 6 | [Functors, Applicatives, and Monads](book/06-monads.md) |
| 7 | [Monad Transformers and Imperative `do`](book/07-transformers.md) |
| 8 | [Programming with Dependent Types](book/08-dependent.md) |
| 9 | [Tactics, Induction, and Proofs](book/09-tactics.md) |
| 10 | [Programs, Proofs, and Performance](book/10-performance.md) |
| | [Next Steps](book/11-next-steps.md) |
| | [Acknowledgments](book/12-acknowledgments.md) |

## Build and check

```sh
scripts/check_lean.py          # compile every checked Lean listing in the book
python3 scripts/check_dudley.py  # check spacing in the built PDF (needs pdftotext)
scripts/build_epub.sh          # build/fpilfp.epub and build/fpilfp.html (needs pandoc)
(cd examples/feline && lake build)   # each directory under examples/ is a Lake project
```

The toolchain is pinned in `lean-toolchain`; install
[elan](https://github.com/leanprover/elan) and it is fetched on first use.

Listings fenced as `lean` are concatenated per chapter and compiled. Listings
fenced as `lean,nocheck` are fragments, deliberate failures, or files of the
projects under `examples/`. Compiler output shown in the text was copied from
the pinned compiler.

`scripts/overlap.py` compares each chapter's prose with the original's using
the lexical-overlap guard from the litvoice toolkit. `STYLE.md` is the voice
charter the chapters were written and edited under, and `OUTLINE.md` maps each
chapter to its source in the original.

## Repository layout

```text
book/        the chapters, one Markdown file each
examples/    Lake projects for the multi-file examples
scripts/     listing checker, overlap check, EPUB build
original/    an EPUB conversion of the original book (fpil_to_epub_v3.py made it;
             v1 and v2 are earlier, defective converters kept for reference)
```

## License and attribution

© 2026 Alexy Khrabrov. Licensed under the [Creative Commons Attribution 4.0
International License](LICENSE) (CC BY 4.0).

This is an adaptation of *Functional Programming in Lean* by David Thrane
Christiansen, copyright Microsoft Corporation 2023 and Lean FRO, LLC
2023–2026, licensed under CC BY 4.0; original at
<https://lean-lang.org/functional_programming_in_lean/>, source at
<https://github.com/leanprover/fp-lean>. The text has been rewritten and
restructured for readers who already know functional programming; the
[preface](book/00-preface.md) lists the changes. The original author and
copyright holders have not reviewed or endorsed this adaptation.

## Editions and formats

[First Pair](https://firstpair.org/books/fpilfp/) offers four ways to read the book.

- David Thrane Christiansen's original teaches functional programming and Lean together.
- The [First Edition](https://github.com/firstpair/fpilfp/tree/eebaeb904ad9ddb569ecda8d915e55c2584116c3) is a concise introduction to Lean for experienced functional programmers.
- The [Second Edition](https://github.com/firstpair/fpilfp/tree/a38a683fc051917cdcba9f7841effa83beb898ef) slows down for experiments and worked proofs, beginning with the counterfeit sum.
- **2D** adds 54 conversations with Dudley to the Second Edition. This branch builds 2D.

`scripts/build_all.sh` checks the listings and builds all formats.

| Format | Output | Built by |
|---|---|---|
| PDF, EPUB, reader HTML | `book/dist/` | the First Pair builder, configured by `book.build.json` |
| Obsidian vault | `book/dist-obsidian/`, `build/fpilfp-vault.zip` | `scripts/build_vault.py` |
| Web edition | `build/site/` | `scripts/build_site.py` |

The web edition has the layout of the original book's site and uses Verso's
stylesheets; see `web/NOTICE.md`. The 2.1.1 cover revision pairs the
[Dudley cover](cover/fpilfp-2d-cover.png) with a
[Times Square banner](cover/fpilfp-2d-headboard.png). The manuscript is
unchanged from [2.1.0](https://github.com/firstpair/fpilfp/tree/734f0db7fb1c9de8548a19b91bfb0018c8bd5f82).
`FIRSTPAIR.md` holds the publishing contract for firstpair.org.

GitHub Pages serves the first edition at
<https://firstpair.github.io/fpilfp/>. The separate `scripts/publish_pages.sh` pushes
`build/site/` to the `gh-pages` branch.
