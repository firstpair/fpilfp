# Next Steps

You can now read Lean code, write programs that compile to native binaries,
state properties of those programs, and prove the easy ones. That is the
foundation. Which direction to take from here depends on why you came.

## The language itself

[The Lean Language Reference](https://lean-lang.org/doc/reference/latest/) is
the authoritative description of the language, the elaborator, the type
theory, the standard library, and Lake. This book skipped or abbreviated a
good deal that the reference covers properly: the module system, `mutual`
recursion, quotient types, `structure` defaults and auto-params, the `Std`
data structures (`HashMap`, `TreeMap`), iterators, `Task`s and concurrency,
the FFI.

*Functional Programming in Lean* itself remains worth reading even now. It is
the original of this book, at
<https://lean-lang.org/functional_programming_in_lean/>. Its long proofs
about inequalities and its step-by-step treatment of the typed query language
show the working that this book compressed.

## Proving

[*Theorem Proving in Lean 4*](https://lean-lang.org/theorem_proving_in_lean4/)
is the companion on the logic side. It covers dependent type theory from the
beginning, quantifiers, the full tactic language, inductive types and their
recursors, and structural and well-founded recursion as the kernel sees them.
If [*Tactics, Induction, and Proofs*](09-tactics.md) left you wanting the
rules behind the tactics, read it next.

For verifying software specifically, the *Software Foundations* series
(<https://softwarefoundations.cis.upenn.edu/>) uses Rocq, a close relative of
Lean. The ideas move across with little friction: operational semantics, type
soundness, Hoare logic, verified data structures. Lean's own facilities for
reasoning about imperative `do` code are developing quickly; the reference
manual tracks them.

## Mathematics

Mathlib is the library of formalized mathematics in Lean and the largest Lean
code base by a wide margin. The community site,
<https://leanprover-community.github.io/learn.html>, lists the ways in,
including *Mathematics in Lean*. Even if you never prove a theorem of
analysis, Mathlib's algebraic hierarchy is the most thorough stress test of
type classes anywhere, and its tactics (`ring`, `linarith`, `aesop`) are
useful in program proofs too.

## Extending Lean

Lean's syntax, elaborator and tactic framework are written in Lean and open to
extension by user code. A notation, a macro, a `deriving` handler, a tactic,
and an embedded language with its own type checker are all ordinary
libraries. [*Metaprogramming in Lean
4*](https://leanprover-community.github.io/lean4-metaprogramming-book/)
explains the layers: `Syntax`, macros, `Expr`, the `MetaM` and `TacticM`
monads. Readers from Clojure and other Lisps, and from Scala's or Rust's macro
systems, will find it familiar territory with stricter types.

## Dependent types as a programming discipline

Edwin Brady's *Type-Driven Development with Idris* is the best book-length
argument for writing programs by refining types first, in a language close
enough to Lean that the techniques carry over. *The Little Typer*, by Daniel
P. Friedman and David Thrane Christiansen, builds dependent type theory from
nothing in the question-and-answer style of *The Little Schemer*, and is the
gentlest way to understand why the rules are what they are.

## People

The Lean Zulip, <https://leanprover.zulipchat.com/>, is where the community
answers questions, and it does so quickly and kindly. Search before asking;
ask anyway if the search fails.

Then write something. Port a small library you know well from the language you
came from, give its central function the type you always wished you could
write down, and see how far the compiler lets you take it.
