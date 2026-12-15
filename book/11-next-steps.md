# Next Steps

Pick a function you like from a library you use. Give it the type
you always wished you could write down. Think of one promise its
callers rely on. Now see if you can write a thoroughly unhelpful
implementation that keeps the promise.

If you'd like a little company getting started, here's mine.

## One last counterfeit

I'm writing a very fast list reversal. It preserves the length of
every list. Reversing twice gets you back where you started. I've
proved both theorems and I'm particularly pleased with the running
time.

```lean
def reverseFast (xs : List α) := xs

example (xs : List α) : (reverseFast xs).length = xs.length := rfl
example (xs : List α) : reverseFast (reverseFast xs) = xs := rfl
```

Find the shortest list on which you can catch me. If your first
attempt has two identical elements, I'd like to thank you for your
business.

Our old rule for singletons doesn't help. Reversing `[x]` really
should give `[x]`. Try cutting a list in two instead. If you reverse
each piece separately, which piece should go first when you put
them back together?

Write that as an equation. Try it on a pair of one-element lists
with different entries. If it rules out my function, see whether
it holds for the slow reversal in [*Programs, Proofs, and
Performance*](10-performance.md). You might even be able to adapt
`onlySum` to show that your rules leave no room for cheating.

You can put the book down here and go work on your own function.
The rest of this chapter is a list of places to look when something
interesting goes wrong.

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

When you ask for help, include the smallest example you can get to
misbehave, the message Lean gave you and the result you expected.
Sometimes getting a program down to that size is enough to see the
answer. If it isn't, you've given the next person a place to put
their cursor.

> **Dudley leaves a forwarding address**
>
> A note arrives at the café. Someone has tried the reversal puzzle with
> two sevens. “Does my function work?” she asks. “I reversed the list
> twice and got back exactly what I started with.”
>
> Dudley reaches behind his ear and takes out my pencil.
>
> “You chose a particularly interesting list,” he writes. “I’d like to
> see what happens halfway through. Would you mind trying a four and a
> seven, and writing down the list after *one* reversal?”
>
> He puts his address at the bottom in case she’d like to write again.
>
> “Did you ever come round to monads?” I ask.
>
> “I still object to the way people explain them.”
>
> He reads his note again. Then he slides it across the table to me.
>
> “Have I left out a step?”

Keep that first scratch file. It's fun to go back a little later
and see how far past `by` you can read.
