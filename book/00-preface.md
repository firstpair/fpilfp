# Preface to Edition 2D

Suppose you've sped up a function. The tests pass. The new version takes a
quarter of the time, and you can still read the old one. Which do you keep?

In Lean you can keep both. Write down what it would mean for them to agree,
prove it once, and have the compiler run the fast one whenever you call the
clear one. We'll do that with a function small enough to fit on a postcard.
The part that takes some thought is deciding what to promise in the first
place. In the opening pages you'll get a chance to cheat.

David Thrane Christiansen's *Functional Programming in Lean* teaches
functional programming and Lean together. This book is for people who
already reach for `map` and a fold. Perhaps you write Haskell, OCaml,
Standard ML, Scala, Rust, Erlang, Elixir, Clojure or F#. You can bring the
habits you like best. A few of them will get you into interesting trouble.

You can start here without ever having written a proof. If your editor
lights up halfway through one, leave it that way for a moment. Lean is
often showing you exactly what remains to be done. Reading that message
is a skill we'll practice together.

> **Dudley takes the table by the window**
>
> ![Dudley has come prepared.](art/dudley.png){width=58% alt="Dudley searches his suit pockets for the pencil behind his ear."}
>
> At a café on West Seventy-Second Street a gentleman in pinstripes is
> going through his pockets. He’s twenty minutes early, as usual, and
> terribly afraid he’s kept us waiting. His pencil has disappeared.
>
> “I know `map`,” he says. “I know `reduce`. How the rest of it hangs
> together I couldn’t tell you. I knew what a monad was for almost the
> whole of a train ride. I thought very little of it.”
>
> The D in 2D is for Dudley. He can spot a mistake in a column of
> figures from the next table. What worries him is the distance between
> two consecutive lines of a proof.
>
> “Would you mind putting in the line you left out? I’ve read those two
> six times. I can recite them.”
>
> I point to the pencil behind his ear.
>
> “Exactly,” he says. “That sort of thing.”

If you read the first edition, try the new opening puzzle even if you
can already write the proof from memory. Keep your best counterfeit
in a file. In Chapter 10 we'll see whether it can survive one more
question. Along the way we've slowed down at some of the places where
it's easy to lose the thread. In Chapter 9, for instance, we'll spend
some time with a proof while it still has a hole in it. That's when
Lean has the most interesting things to tell us.

## Finding your way

Start with the experiment in [*Lean from Where You Stand*](01-orientation.md).
Then pick your language section. The ML section is a good starting point
for F# readers too. Keep the tables handy for the day you want to look up
which of `:`, `::` and `:=` means what. You can skip the tour of the
other languages.

In [*The Core Language*](02-core.md) try the arithmetic even if you skim
the syntax. In [*Programs, IO, and Lake*](03-programs.md) you'll have a
little command-line tool of your own by the time you're done.

Give [*Propositions, Proofs, and Indexing*](04-evidence.md) a file of its
own and some room to experiment. Getting the third animal out of a list
will take us surprisingly far into logic. If you can explain what the
caller of `third` has to supply, you have enough to go on. The tables of
logical symbols will be there when you need them.

[*Type Classes*](05-classes.md) helps you work out what Lean inferred
and where it got stuck. [*Functors, Applicatives, and Monads*](06-monads.md)
has a good stopping place after the little arithmetic evaluator. Come
back for the application form, especially if you have strong opinions
about the way software treats people who make two mistakes at once.
[*Monad Transformers and Imperative `do`*](07-transformers.md) puts
several effects to work in one program.

In [*Programming with Dependent Types*](08-dependent.md) you'll build a
query language that catches misspelled column names before it runs.
[*Tactics, Induction, and Proofs*](09-tactics.md) is best read with the
cursor moving through a proof. In [*Programs, Proofs, and
Performance*](10-performance.md) we'll settle the question we left open
on the first page and put that fast function to work.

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

Each chapter starts a fresh file. Within a chapter, keep earlier definitions
around. Later examples often use them. When a listing is meant to fail,
try it, read the reply, then undo the edit or comment it out with `--`.
If two versions of a function share a name, replace the old one.

The book's build checks the complete Lean listings in order against the
release in the repository's `lean-toolchain` file (4.36.0). Fragments,
deliberate failures and files from separate projects are marked in the
source. The compiler messages come from the same release.

Lean uses Unicode freely. In an editor with Lean support you type `\a` for
`α`, `\to` or `->` for `→`, `\x` for `×`, and `\l` or `<-` for `←`. Most
symbols have an ASCII spelling, given where each first appears.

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

The text was rewritten for readers who already program functionally.
The introductory course in functional programming gave way to a tour
of Lean from several languages. The two chapters on monads were merged,
and some long proofs were shortened using current automation. The
counterfeit sum, the experiments along the way and the parting puzzle
about reversal are additions to this adaptation. Errors introduced
along the way are mine.

This adaptation was compiled by Alexy Khrabrov and is released under the same license,
CC BY 4.0. [*Acknowledgments*](12-acknowledgments.md) gives fuller thanks.
