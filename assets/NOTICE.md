# Third-party material in the web edition

The files in `web/vendor/` give the web edition the appearance of the original
book's site. They are not original to this project.

- `book.css`, `verso-vars.css`, `verso-inline.css`, `toc-resize.js`: from
  [Verso](https://github.com/leanprover/verso), copyright Lean FRO, LLC and
  contributors, Apache License 2.0. `verso-inline.css` collects the style
  blocks Verso embeds in each page. Unmodified.
- `theme.css`: the theme of *Functional Programming in Lean*
  (<https://github.com/leanprover/fp-lean>), copyright Microsoft Corporation
  and Lean FRO, LLC. Unmodified.
- `fonts/`: Source Sans 3 and Source Code Pro (Adobe) and Noto Sans Mono
  (Google), each under the SIL Open Font License 1.1.

Adjustments made for this book are in the generated `site.css`, written by
`scripts/build_site.py`.
