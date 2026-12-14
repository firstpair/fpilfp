# Preface

*Functional Programming in Lean* by David Thrane Christiansen is the standard
introduction to Lean as a programming language. It assumes a reader who can
program but has never programmed functionally, and so it teaches two subjects
at once: functional programming, and Lean.

You already know the first subject. You have written Haskell, OCaml, Standard
ML, Scala, Rust, Erlang, Elixir, Clojure, or F#. You know what a REPL is for.
You do not need persuading that data should be immutable or that a function
should return the same result for the same arguments, and you have reached for
`map`, `filter` and a fold more times than you could count. Pages that explain
these things cost you attention and give nothing back.

This book is the second subject alone. It follows Christiansen's book chapter
by chapter, keeps its running examples, and removes the first course in
functional programming. The space that frees up goes to the parts of Lean that
a functional programmer has not met before:

- Every function must terminate, and the compiler checks it.
- Types are ordinary values. Functions compute them, and they may mention
  data.
- A proposition is a type and a proof is a program, so the specification of a
  function can live in its signature and be checked by the compiler.
- Two expressions can be equal because they compute to the same thing or
  because someone proved it, and the type checker treats the two cases
  differently.
- `do`-notation has mutable variables, loops and early return, and stays pure.
- Arrays are updated in place when nothing else refers to them, with no
  ownership annotations.

## How the book is arranged

[*Lean from Where You Stand*](01-orientation.md) is a map. It says what
carries over from the language you know, lists what does not, and gives
side-by-side tables for Haskell, OCaml and Standard ML, Scala, and Rust, with
notes for Erlang, Elixir and Clojure. Read the section for your language and
skim the rest.

[*The Core Language*](02-core.md) and [*Programs, IO, and
Lake*](03-programs.md) cover the ground you would expect to cover in an
afternoon with any new functional language: definitions, data, pattern
matching, polymorphism, effects, and the build tool.

[*Propositions, Proofs, and Indexing*](04-evidence.md) is the first chapter
with no counterpart in a mainstream functional language. It is short, and
everything after it depends on it.

[*Type Classes*](05-classes.md), [*Functors, Applicatives, and
Monads*](06-monads.md), and [*Monad Transformers and Imperative
`do`*](07-transformers.md) revisit familiar abstractions. Each moves quickly
through what you know and slows down where Lean departs from it: literals
overloaded by value, out-params, coercions, universe levels, automatic
lifting, and the imperative features of `do`.

[*Programming with Dependent Types*](08-dependent.md), [*Tactics, Induction,
and Proofs*](09-tactics.md), and [*Programs, Proofs, and
Performance*](10-performance.md) are the reason to learn Lean instead of
another ML. They take the most care, and they are where this book is closest
in length to the original.

## Conventions

Lean code appears in blocks like this one:

```lean
def twice (f : α → α) (x : α) : α := f (f x)

#eval twice (· + 3) 10
```

The compiler's reply follows in a separate block:

```text
16
```

Every listing of this kind is compiled as part of building the book, against
the Lean release named in the repository's `lean-toolchain` file (4.36.0 at
the time of writing). Listings that are fragments, or that are shown because
they fail, are marked as unchecked in the source, and the error text beside
them is what that same compiler printed.

Lean uses Unicode freely. In an editor with Lean support you type `\a` for
`α`, `\to` or `->` for `→`, `\x` for `×`, and `\l` or `<-` for `←`. Most
symbols have an ASCII spelling, given where each first appears.

Comparisons with other languages are there to save time. Each one is a
sentence long, and the explanation around it does not depend on your knowing
the language it names.

## Credit and license

This book is a derivative work. Its structure, its examples (`Point`, `Pos`,
`feline`, `doug`, `Validate`, the typed query language, the in-place insertion
sort), and most of its technical substance come from *Functional Programming
in Lean* by David Thrane Christiansen, copyright Microsoft Corporation 2023
and Lean FRO, LLC 2023–2026, published at
<https://lean-lang.org/functional_programming_in_lean/> under the [Creative
Commons Attribution 4.0 International
License](https://creativecommons.org/licenses/by/4.0/). The original authors
have not reviewed or endorsed this adaptation.

What changed: the text was rewritten throughout for readers who already know
functional programming. The introductory material on functional programming
was removed, the chapters on monads were merged, comparisons with other
functional languages and a chapter of orientation were added, long proofs
were shortened where current automation makes them short, and all code was
re-checked against Lean 4.36.0. Errors introduced along the way are mine.

This adaptation was compiled by Alexy Khrabrov and is released under the same license,
CC BY 4.0. [*Acknowledgments*](12-acknowledgments.md) gives fuller thanks.
