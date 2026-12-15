// Listings and compiler messages are wide; set them small enough to fit the page.
#show raw.where(block: true): set text(size: 8pt)
#show raw.where(block: true): set par(justify: false)

// Keep the question and its answer on the same page.
#show quote.where(block: true): it => block(
  width: 100%, breakable: false,
  inset: (x: 12pt, y: 9pt), stroke: (left: 1.6pt + rgb("#625788")),
  above: 1em, below: 1em,
)[
  #set par(justify: false, first-line-indent: 0pt, spacing: 0.8em)
  #set text(size: 10pt)
  #show strong: set text(fill: rgb("#473966"))
  #show figure.where(kind: image): fig => align(center, fig.body)
  #it.body
]
