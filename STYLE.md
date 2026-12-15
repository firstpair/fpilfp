# Voice charter and conventions

This file governs every chapter of *Functional Programming in Lean for
Functional Programmers*. It follows the charter pattern from
the litvoice toolkit (`docs/TRANSLATION_REFINEMENT.md`):
a register described by craft properties, a forbidden list, a shared glossary,
mechanical conventions, and a three-pass refinement.

## The reader

The reader already programs in at least one of Haskell, OCaml, Standard ML,
Scala, Rust, Erlang, Elixir, Clojure, or F#. They know what a REPL is, why
data is immutable, what a pure function is, and how `map`, `filter` and
`fold` work. Most have met algebraic data types, pattern matching, parametric
polymorphism, and some form of type class, trait, or module signature. Many
have used monads; none should have to be told what one is "like".

They have **not** necessarily used a dependently typed language or a proof
assistant. That is where the book spends its words.

Consequences:

- Never explain what functional programming is, what immutability buys, what
  a higher-order function is, or why recursion replaces loops.
- Introduce a familiar feature by showing Lean's syntax once and then stating
  precisely where Lean *differs* from what the reader knows. The difference is
  the content.
- Give real space to what is new: totality and termination checking,
  propositions as types, proofs as arguments, definitional versus
  propositional equality, universes, indexed families, tactics, `simp`,
  instance search with out-params, the auto-lifting `do` with `let mut` and
  `for`, reference-counted in-place mutation.
- Compare with other languages by name when it shortens the explanation:
  "Rust's `Option`, with `some`/`none`", "like a GADT in Haskell or OCaml",
  "Scala's `given` instances". One sentence, then on. Do not assume the reader
  knows all of them: a comparison is an aid, and the Lean explanation must
  stand without it. Erlang and Clojure readers come without static types;
  the chapters on types must not leave them behind, so a type-level idea gets
  one plain sentence of what it is before the comparisons.
- Get the comparisons right. If unsure whether a claim about another language
  is exactly true, weaken it or drop it.

## Register

Plain, exact, working-programmer prose; the voice of a colleague who has used
the language and tells you what you need in the order you need it.

- Say the thing first. Reasons and caveats follow.
- Present tense, active voice, second person ("you") for the reader, "we"
  only for steps taken together in a worked example.
- Concrete before abstract: a listing, then the rule it illustrates.
- Sentences vary in length; a long one that carries a chain of reasoning is
  welcome if a short one lands after it.
- A paragraph can earn its place by teaching a fact, giving the reader
  a chance to make a guess, helping them recognize progress, or showing
  how to recover from a reasonable mistake. Let readers finish thinking
  before you show them the answer.
- Respect experience by letting readers skim. Avoid announcing what
  everyone already knows, how easy a proof is, or how quickly a reader
  ought to finish. When a topic is new, give a concrete sign that the
  reader has enough to continue.
- Work through a first failure together. Name the part of the diagnostic
  to read, try one edit, and show what changes. In a first proof, let
  the reader see the unfinished goal before the finished script.
- Dry humor works best when the program supplies it. The reader who
  catches a counterfeit sum has also learned something about specifications.
  Let a familiar example return when a new skill changes what we can do
  with it.

### Dudley's questions

Dudley is a sharp, anxious New Yorker who knows more functional programming
than he can put together on a good day. Give him a specific reason to stop
the lesson. Let him try a smaller input, ask where a value went, or spot a
promise the type never made. Sometimes he has the better explanation.
His doubts about monads deserve a fair hearing. He can forget a name and
still recognize a pattern from three chapters ago.

Use a Markdown block quote headed by a short bold line beginning with
`Dudley`. Keep each exchange together, clear of listings and their output.
Space the openings three to five pages apart in the typeset PDF. Keep the
main lesson readable for someone skimming past the conversations.

### Forbidden

- Filler and throat-clearing: "It's worth noting", "It is important to
  remember", "As we will see", "Let's dive in", "In this section we will",
  "simply", "just", "of course", "basically", "essentially", "powerful",
  "elegant", "leverage", "delve", "robust", "seamless".
- Rhetorical set-ups: "X isn't just A — it's B"; "Not only … but also";
  questions used as filler without time to try an answer; lists of exactly three for rhythm.
- Em-dashes as an all-purpose joint. Use a comma, a colon, a full stop, or
  parentheses. At most one em-dash pair per section, and prefer none.
- Summaries that repeat the section just read, and "In summary"/"In
  conclusion" paragraphs. Chapters end with a short "What to keep" list of
  the Lean-specific facts, not a recap of the narrative.
- Hedging stacks ("may potentially sometimes"). Hedge once, where the doubt is.
- Copying sentences from the original book. Examples, names of running
  examples, and facts are shared and credited; the prose is new.

## Shared terms

| Use | Not |
|---|---|
| type class, instance | typeclass, implementation |
| structure, field, projection | record, member, accessor (except when comparing) |
| inductive type, constructor | algebraic data type (except when comparing), variant |
| pattern matching, `match`, arm | case analysis (for programs), branch |
| implicit argument, instance-implicit argument | hidden parameter |
| proposition, proof, evidence | claim, certificate |
| definitional equality, propositional equality | judgmental equality |
| universe, universe level | sort level |
| indexed family, index, parameter | GADT (except when comparing) |
| tactic, goal, hypothesis | command (for tactics), assumption (for hypotheses) |
| elaborator, kernel, compiler | type checker (when the distinction matters) |
| structural recursion, well-founded recursion | primitive recursion |
| `do`-notation, action | do-block syntax, computation (for `IO` values) |
| Lake, package, library, executable | build tool (unqualified) |

Lean's own names are written as Lean writes them: `Option`/`some`/`none`,
`Except`/`ok`/`error`, `List`, `Array`, `Nat`, `Prop`, `Type`, `Unit`/`()`.

Spelling is American (behavior, color) to match the Lean documentation.

## Mechanics

- One Markdown file per chapter in `book/`, named `NN-slug.md`, starting with
  a single `# Title` line. Sections are `##`, subsections `###`. No deeper.
- Do not number headings by hand.
- Lean listings:
  - ` ```lean ` blocks are **checked**. All such blocks in a chapter are
    concatenated in order and compiled by `scripts/check_lean.py` with the
    toolchain in `lean-toolchain`. They must compile with no errors. Each
    chapter is compiled alone, so it must define or import what it uses. Wrap
    redefinitions of library names in a `namespace` or prime them.
  - ` ```lean,nocheck ` blocks are highlighted but not compiled: fragments,
    code that is *meant* to fail, and files from multi-file projects.
  - Output from `#eval`, `#check`, `#print`, and error messages go in a
    ` ```text ` block directly after the listing, copied from the real
    compiler (`scripts/check_lean.py --show book/NN-slug.md`). Never invent
    or paraphrase compiler output. Long messages may be trimmed with `…`.
  - Code in other languages uses its own tag (`haskell`, `ocaml`, `scala`,
    `rust`, `erlang`, `clojure`, `sml`) and stays short: a few lines for
    orientation, never a parallel tutorial.
- Shell sessions use ` ```sh `; file trees and tool output use ` ```text `.
- Cross-references name the chapter by title in italics ("see *Type
  Classes*"), with a relative link: `[*Type Classes*](05-classes.md)`.
- Exercises: each chapter ends its main sections with a short `### Exercises`
  list where the original had them or where the new material invites them.
  Give the reader a small experiment inside the lesson before asking
  for a longer exercise. Focus exercises on a Lean-specific skill.
- Unicode in Lean code follows Lean practice (`→`, `×`, `∀`, `λ` avoided in
  favor of `fun`, `α β γ` for type variables). Mention the ASCII spelling and
  the `\`-abbreviation on first use of each symbol.

## Three passes

1. **Draft** each chapter under this charter from the corresponding chapters
   of the original, restructured for this reader; all checked listings
   compile.
2. **Copy-edit** each chapter against the original for technical fidelity
   (nothing true lost, nothing false added) and then for its own sake as
   English: forbidden list, sentence stress, paragraph endings.
3. **Diagnostics** on the assembled book: `scripts/check_lean.py` for the
   code, `scripts/overlap.py` (litvoice's lexical-overlap guard) for
   verbatim reuse of the original's prose, and a scan for forbidden phrases.
   Findings are fixed in the chapter, not waived.
