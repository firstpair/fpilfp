---
title: "Functional Programming in Lean for Functional Programmers"
subtitle: "Lean 4 for people who already write Haskell, OCaml, Scala, Rust, Erlang or Clojure"
date: 2026-12-13
author: "Alexy Khrabrov"
slug: "announcing-fpilfp"
canonical_url: "https://firstpair.press/announcing-fpilfp"
header_image: "assets/fpilfp-headboard.png"
header_alt: "The Lean logo inside a glowing ring, surrounded by the logos of Haskell, OCaml, F#, Erlang, Elixir, Clojure and Rust, over mountains at dusk."
tags:
  - first-pair
  - lean
  - functional-programming
  - dependent-types
  - proofs
  - haskell
  - ocaml
  - rust
---

# Functional Programming in Lean for Functional Programmers

![The Lean logo inside a glowing ring, surrounded by the logos of Haskell, OCaml, F#, Erlang, Elixir, Clojure and Rust, over mountains at dusk.](assets/fpilfp-headboard.png)

First Pair Press is publishing *Functional Programming in Lean for Functional
Programmers*, FPILFP for short. It is an adaptation of David Thrane
Christiansen's [*Functional Programming in
Lean*](https://lean-lang.org/functional_programming_in_lean/), compiled for
readers who do not need the first half of what that book teaches.

## Two subjects in one book

Christiansen's book is the standard introduction to Lean as a programming
language, and it is a good one. It assumes a reader who can program but has
never programmed functionally. So it teaches two subjects at once: functional
programming, and Lean.

If you write Haskell, OCaml, Standard ML, Scala, Rust, Erlang, Elixir, Clojure
or F#, you already know the first subject. You know what a REPL is for. Nobody
has to persuade you that data should be immutable, and you have used `map`,
`filter` and a fold more often than you could count. The pages that explain
those things cost you attention and give nothing back. They also hide the
pages you do need, because what is new about Lean arrives mixed in with what
is new about functional programming.

FPILFP is the second subject alone. It follows the original chapter by chapter
and keeps its running examples: `Point`, `Pos`, the `feline` and `doug`
command-line tools, `Validate`, the typed query language, the in-place
insertion sort. It removes the first course in functional programming. The
result is about a third the length of the original by word count, and every
Lean listing in it is compiled against Lean 4.36.0 as part of building the
book.

## The Rosetta tables

The first chapter, *Lean from Where You Stand*, is a map. Its center is a set
of side-by-side tables that give the nearest equivalent of each construct in
Haskell, OCaml, Scala, Rust and Lean. Here is an excerpt from the table on
definitions and expressions:

| | Haskell | OCaml | Scala | Rust | Lean |
|---|---|---|---|---|---|
| Function | `add x y = x + y` | `let add x y = x + y` | `def add(x: Int, y: Int) = x + y` | `fn add(x: i64, y: i64) -> i64 { x + y }` | `def add (x y : Nat) : Nat := x + y` |
| Type of it | `Int -> Int -> Int` | `int -> int -> int` | `(Int, Int) => Int` | `fn(i64, i64) -> i64` | `Nat → Nat → Nat` |
| Application | `add 1 2` | `add 1 2` | `add(1, 2)` | `add(1, 2)` | `add 1 2` |
| Local binding | `let x = 5 in x + 1` | `let x = 5 in x + 1` | `val x = 5; x + 1` | `let x = 5; x + 1` | `let x := 5; x + 1` |
| Tuple type | `(Int, String)` | `int * string` | `(Int, String)` | `(i32, &str)` | `Nat × String` |
| Record update | `p { y = 5 }` | `{ p with y = 5. }` | `p.copy(y = 5)` | `P { y: 5.0, ..p }` | `{ p with y := 5 }` |
| Interpolation | (library) | `Printf.sprintf "%d items" n` | `s"$n items"` | `format!("{n} items")` | `s!"{n} items"` |

And from the table on types, polymorphism and classes:

| | Haskell | OCaml | Scala | Rust | Lean |
|---|---|---|---|---|---|
| Optional value | `Maybe a` | `'a option` | `Option[A]` | `Option<T>` | `Option α` |
| Its constructors | `Just x`, `Nothing` | `Some x`, `None` | `Some(x)`, `None` | `Some(x)`, `None` | `some x`, `none` |
| Success or error | `Either e a` | `('a, 'e) result` | `Either[E, A]` | `Result<T, E>` | `Except ε α` |
| Cons | `x : xs` | `x :: xs` | `x :: xs` | (none) | `x :: xs` |
| Has type | `e :: t` | `e : t` | `e: T` | `e: T` | `e : t` |
| Class | `class Show a where` | module signature | `trait Show[A]` | `trait Show` | `class Show (α : Type) where` |
| Instance | `instance Show Bool where` | module | `given Show[Boolean]` | `impl Show for bool` | `instance : Show Bool where` |
| Constraint | `Show a => …` | functor argument | `[A: Show]` | `<T: Show>` | `[Show α]` |

The chapter goes on to the same small program written five ways, to lambdas
and pipelines, and to a section for each language you might be coming from,
including Erlang, Elixir and Clojure.

## How the tables save time

Find your column and read across. One row replaces a page. A Haskell
programmer learns in a glance that Lean's cons is `::` and its type ascription
is `:`, the reverse of home. An OCaml programmer sees that a module signature
becomes a class and a functor argument becomes a constraint in square
brackets. A Rust programmer sees that `Result<T, E>` is `Except ε α`, with the
error type first.

Most of the surface of Lean maps this way, and the tables let you spend
minutes on it instead of chapters. *The Core Language* and *Programs, IO, and
Lake* then cover what you would expect to cover in an afternoon with any new
functional language: definitions, data, pattern matching, polymorphism,
effects and the build tool.

## How they add clarity

The tables give the nearest equivalent, not an exact one, and the rows where
the equivalence breaks are the valuable ones. Lean's `:=` defines, because `=`
is taken: it is the proposition that two things are equal. The Lean column
says `Nat` where the others say `Int` or `i64`, because the natural numbers
are the default and subtraction on them stops at zero. A class is a structure
and an instance is a value, so the things you do to values can be done to
instances.

Once the familiar part is out of the way, what is left stands out. The book
spends its pages there:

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

A small example from the chapter on propositions and proofs shows the change
of ground. Index a three-element list at position 3:

```lean
def woodlandCritters : List String :=
  ["hedgehog", "deer", "snail"]

def oops := woodlandCritters[3]
```

With the list or vector type of the other languages in the table, the same
lookup compiles and fails when it runs. Lean rejects the definition. Its message ends with the statement it
tried and failed to prove:

```text
⊢ 3 < woodlandCritters.length
```

Lean did not evaluate the lookup. It formed a statement about the index, went
looking for a proof, and found none. That statement is an ordinary expression
of type `Prop`, and from this point the book is about a language in which such
statements are types and their proofs are programs. The chapters on dependent
types, on tactics and induction, and on proving things about fast code take
the most care, and they are where FPILFP is closest in length to the original.

## Where to read it

- [The First Pair library entry](https://firstpair.org/read/fpilfp/), with the
  [PDF](https://firstpair.org/fpilfp/pdf/),
  [EPUB](https://firstpair.org/fpilfp/epub/) and an
  [Obsidian vault](https://firstpair.org/fpilfp/vault/).
- [The web edition](https://firstpair.github.io/fpilfp/), in the layout of the
  original book's site.
- [The source](https://github.com/firstpair/fpilfp), with the script that
  compiles the listings and the three example projects.

The original is in the same library entry, as an
[EPUB](https://firstpair.org/fpilfp/original/epub/) converted from the online
edition, for readers who want both side by side.

## Credit

The structure, the examples and most of the technical substance of FPILFP come
from *Functional Programming in Lean* by David Thrane Christiansen, copyright
Microsoft Corporation 2023 and Lean FRO, LLC 2023–2026, published under the
[Creative Commons Attribution 4.0 International
License](https://creativecommons.org/licenses/by/4.0/). FPILFP is released
under the same license. The comparisons with other languages, the tables and
the reordering are new, and so are any errors. No endorsement by the original
author or copyright holders is implied.
