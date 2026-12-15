# Propositions, Proofs, and Indexing

There are three animals on our list, and we're going to ask for
a fourth. Keep a fresh file open. If the first bit of logic feels
unfamiliar, keep an eye on the snail. Our first job is to write a
function that can return the third animal without asking the caller
to unwrap an `Option`.

## The index problem

```lean
def woodlandCritters : List String :=
  ["hedgehog", "deer", "snail"]

def hedgehog := woodlandCritters[0]
def deer := woodlandCritters[1]
def snail := woodlandCritters[2]

#eval snail
```

```text
"snail"
```

Notice the absence of `some`. The type of `snail` is `String`. Try a
fourth lookup with the same spelling. Where would you expect to hear
about the problem? Here we haven't even asked Lean to run it.

```lean,nocheck
def oops := woodlandCritters[3]
```

```text
error: failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
⊢ 3 < woodlandCritters.length
```

### Lean wanted a proof here

Read the message from the bottom. The line beginning with `⊢` (a turnstile) is the statement Lean tried and failed to prove: `3 < woodlandCritters.length`. Lean did not evaluate the lookup and watch it fail. It formed a statement about the index, went looking for a proof, and reported that it found none. The four bullet points are the ways out. We'll use the last three. The first, `have`, waits for [*Tactics, Induction, and Proofs*](09-tactics.md).

Comment out `oops`. If coming home empty-handed is a possibility,
there's an extra character for that.

```lean
#eval woodlandCritters[3]?
```

```text
none
```

Or we could bring a rabbit.

```lean
#eval (woodlandCritters ++ ["rabbit"])[3]
```

```text
"rabbit"
```

Same index. This time Lean could see four animals. Take a moment to
try both spellings on the *same* four animals. Which one gives you
`some "rabbit"`?

### A list in the mail

Now imagine the list arrives in the mail. You can no longer count the
animals while you're writing the program. Try wrapping the successful
snail lookup in a function. The third element is at index `2`.

```lean,nocheck
def third (xs : List α) : α := xs[2]
```

```text
error: failed to prove index is valid, possible solutions:
  …
α : Type ?u.3
xs : List α
⊢ 2 < xs.length
```

Read the two goals side by side.

| What Lean needs | What we know |
|---|---|
| `3 < woodlandCritters.length` | We can count the animals. There are three. This is false. |
| `2 < xs.length` | We know the type of `xs`. We have no idea how long it is. |

These are different problems, though Lean opens both messages the same
way. Adding a rabbit changed the answer to the first question. For the
second, the caller might already know something useful. We'd like to
ask for that information as an argument. What type would it have?

> **Dudley checks the mail**
>
> “I see the same red underline twice. Am I wrong twice?”
>
> For the list on the desk, try to make position 3 valid without
> changing a single animal or adding one. You can’t. There are only
> three positions, beginning at zero.
>
> For `third`, fill in the unknown `xs` twice. Send an empty list on
> Monday and four animals on Tuesday. The very same request for position
> 2 fails on Monday and succeeds on Tuesday.
>
> “So on Tuesday I could send you something with the list.”
>
> Yes. Write down exactly what Tuesday’s list has going for it. How
> little could you get away with promising?

Copy the expression after the first turnstile and ask Lean.

```lean
#check 3 < woodlandCritters.length
```

```text
3 < woodlandCritters.length : Prop
```

`Prop` is where Lean keeps statements, including false ones. The
expression we asked about makes sense even though the fourth animal
was missing.

## Propositions are types

A *proposition* is a statement that could be true or false: `1 + 1 = 2`, `1 + 1 = 15`, "every list has the same length as its reverse". A *proof* is what establishes that a proposition is true. In Lean both are first-class. Propositions are expressions of type `Prop`, and you can name them, pass them to functions and return them:

```lean
def OnePlusOneIsTwo : Prop := 1 + 1 = 2

def InBounds (xs : List α) (i : Nat) : Prop := i < xs.length
```

The second definition is a function that returns a statement. Nothing has been proved yet; `InBounds woodlandCritters 3` is a well-formed proposition that happens to be false.

Here's the step that makes the whole trick work. A proposition
is itself a type. The values of that type are proofs. If a statement
is false, the type has no values.

You may have heard this connection called the *Curry–Howard
correspondence*. You can try it out right now using the same trick
you'd use to get a file handle into a function. Add a parameter.

### Asking the caller

Now we have a type we can use. Replace the failed definition of
`third` with this one. The new parameter is the statement Lean wanted
us to prove, written with the sides swapped.

```lean
def third (xs : List α) (ok : xs.length > 2) : α := xs[2]
```

`ok` is an argument like any other, whose type is a proposition that mentions the earlier argument `xs`. It is not a test that runs. It is a requirement that the caller hand over a proof. Inside the body, `ok` is in the context, and the indexing notation uses it (`xs.length > 2` and `2 < xs.length` are the same proposition, since `a > b` is notation for `b < a`).

Try the old list. For the moment you can read `by decide` as
"work out whether this is true and give me the proof if it is."
We'll look inside that request shortly.

```lean
#eval third woodlandCritters (by decide)
```

```text
"snail"
```

There's our snail. Now try sending the rabbit on its own. Before
you run this line, decide which argument to `third` you expect Lean
to object to.

```lean,nocheck
#eval third ["rabbit"] (by decide)
```

```text
error: Tactic `decide` proved that the proposition
  ["rabbit"].length > 2
is false
```

The list is fine. It's the second argument, `by decide`, that can't
deliver. Notice how much more definite this message is. We now know
the statement is false.

If you can point to the person who knows the length, and say what
they have to hand to `third`, you've made the big step of this chapter.
Try a list of your own before going on. The element type is yours to
choose too.

### A proof with a name

The call to `third` used a proof once and gave it no name. To keep a proof around, use `theorem`. Here the statement we want to prove goes where you would put the type in a `def`.

```lean
theorem onePlusOneIsTwo : 1 + 1 = 2 := rfl
```

The syntax is that of `def`: a name, a colon, a type, `:=`, and a value of the type. The elaborator checks the value against the type exactly as it would check `def n : Nat := 2`. We met `rfl` in the game with `sum`. Below we will see exactly what it can do. The point here is that there is one checking mechanism, used for programs and proofs alike, and a proof that passes it is as trustworthy as the kernel that checks types.

This gives two layers of classification, and they are easy to confuse. `Nat` is a type, with `Nat : Type`, and its values are numbers. `1 + 1 = 2` is a type too, with `1 + 1 = 2 : Prop`, and its values are proofs. `Prop` and `Type` are both universes, types whose values are types; [*Functors, Applicatives, and Monads*](06-monads.md) explains how universes are arranged.

### How `Prop` differs from `Type`

Three properties separate the types in `Prop` from the data types you program with.

*Proofs are erased.* The compiler deletes every value whose type is a proposition. A function that takes a proof as an argument takes nothing for it at runtime, and a structure field holding a proof occupies no memory. Evidence is a compile-time artifact.

*Proofs are irrelevant.* Any two proofs of the same proposition are equal, by definition. What matters about a proposition is whether it has a proof, never which one. Lean will confirm this with the proof it considers trivial:

```lean
example (p : Prop) (h1 h2 : p) : h1 = h2 := rfl
```

(`example` is an anonymous definition: it is checked and then discarded, which suits statements you want verified but will never refer to.)

*Proofs cannot leak into data.* Since proofs are erased and interchangeable, a program may not inspect one to decide what data to compute. It may use a proof freely to build another proof. The section on connectives shows the error you get when you try the forbidden direction.

### `theorem` and `def`

`theorem` is `def` for propositions. The differences are practical. Once a theorem is checked, the elaborator does not look inside its body again: later code uses the fact that `onePlusOneIsTwo` exists and never unfolds it, which is harmless by proof irrelevance and lets Lean check theorem bodies in parallel. A `def` body, by contrast, is part of the meaning of its name. If you use `def` for a proof anyway, Lean accepts it with a nudge:

```lean,nocheck
def onePlusOneIsTwo' : 1 + 1 = 2 := rfl
```

```text
warning: Definition `onePlusOneIsTwo'` is a proposition; use `theorem` instead of `def`

Note: This linter can be disabled with `set_option linter.defProp false`
```

The convention this book follows: `def` for data, functions and propositions (as with `OnePlusOneIsTwo : Prop` above), `theorem` for proofs, and `example` for either when no name is needed.

## `rfl` and definitional equality

Equality is the proposition you will meet most. `a = b` is notation for `Eq a b`, and `Eq` is an inductive type with a single constructor:

```lean
#print Eq
```

```text
inductive Eq.{u_1} : {α : Sort u_1} → α → α → Prop
number of parameters: 2
constructors:
Eq.refl : ∀ {α : Sort u_1} (a : α), a = a
```

The only way to build a proof of an equality is `Eq.refl a`, whose type is `a = a`. `rfl` is the same constructor with `a` left implicit. Haskell readers will recognize `Refl` from `Data.Type.Equality`, the one constructor of `a :~: b`. That type relates two types; Lean's `Eq` relates two values of any type.

There is a small puzzle here. `rfl` proves `a = a`, and `1 + 1 = 2` does not have that shape. It is accepted because the elaborator compares types up to computation. When it must decide whether `?a = ?a` matches `1 + 1 = 2`, it evaluates both sides, finds `2` on each, and is satisfied. Two expressions that become identical after unfolding definitions and running reductions are *definitionally equal*, and Lean treats them as interchangeable everywhere, without being asked. A proof by `rfl` therefore says: evaluate both sides and they coincide.

```lean
example : 15 - 8 = 7 := rfl
example : "Str".append "ing" = "String" := rfl
example : woodlandCritters.length = 3 := rfl
```

On a false statement, evaluation yields two different values and the proof is rejected:

```lean,nocheck
theorem onePlusOneIsFifteen : 1 + 1 = 15 := rfl
```

```text
error: Not a definitional equality: the left-hand side
  1 + 1
is not definitionally equal to the right-hand side
  15
error: Type mismatch
  rfl
has type
  ?m.16 = ?m.16
but is expected to have type
  1 + 1 = 15
```

The first message uses the vocabulary of this section. The second is the elaborator speaking as it would about any ill-typed program: `rfl` has a type of the form `x = x` (the `?m.16` is a metavariable, a hole the elaborator could not fill consistently), and that does not fit `1 + 1 = 15`. For a proof by `rfl`, a type mismatch and a failed computation are the same event.

Definitional equality is weaker than you might hope once variables appear. Addition on `Nat` recurses on its second argument, so `n + 0` reduces to `n` with `n` unknown, and `0 + n` is stuck:

```lean
example (n : Nat) : n + 0 = n := rfl
```

```lean,nocheck
example (n : Nat) : 0 + n = n := rfl
```

```text
error: Type mismatch
  rfl
has type
  ?m.9 = ?m.9
but is expected to have type
  0 + n = n
```

`0 + n = n` is true, and provable, but not by computation alone: the proof needs induction on `n`. An equality that holds because someone proved it, as opposed to one the elaborator sees for itself, is a *propositional equality*. The gap between the two is the main source of friction in dependently typed programming, and [*Programming with Dependent Types*](08-dependent.md) returns to it at length.

> **Dudley tries a very large number**
>
> “I’ve checked `0 + 37`. How much larger should I go before I see the
> problem?”
>
> Smaller. Try `0 + (k + 1)` with `k` still unknown. Addition can peel
> off that last successor, so you get `(0 + k) + 1`. Now what? To take
> another step, Lean would need to know whether `k` is zero or a
> successor.
>
> “Thirty-seven kept volunteering that information.”
>
> Exactly. Every numeral you offer will. A proof for arbitrary `k` has
> to cover both possibilities. Keep that stranded `0 + k` handy for
> induction.

`rfl` has one more limit. `5 < 18` is true and involves only literals, yet:

```lean,nocheck
example : 5 < 18 := rfl
```

```text
error: Type mismatch
  rfl
has type
  ?m.9 = ?m.9
but is expected to have type
  5 < 18
```

`<` is not `=`. On `Nat`, `5 < 18` unfolds to an inductive proposition with its own constructors, and no amount of evaluation turns it into an equality. A different kind of proof is required, and writing it by hand is tedious. That is what tactics are for.

## Tactics: programs that write proofs

A proof is a value, but you rarely write the value yourself. The keyword `by` switches from *term mode*, where you write an expression of the required type, to *tactic mode*, where you write instructions and Lean constructs the expression. A *tactic* is a metaprogram: it looks at the proposition to be proved (the *goal*), together with whatever *hypotheses* are in scope, and either produces a proof term or fails with a message. The kernel then checks the produced term like any other, so a buggy tactic can fail to find a proof but cannot get a false statement accepted.

```lean
example : 5 < 18 := by decide
```

`by` can appear anywhere a term is expected, including in the middle of a program, as it did in the call to `third`. Three tactics, each of which finishes a goal in one step, are enough until [*Tactics, Induction, and Proofs*](09-tactics.md), which shows how to build a proof in several.

**`decide`** proves a proposition by evaluating it. It works on closed statements (no free variables) built from pieces for which Lean has a decision procedure: comparisons of numbers and strings, the logical connectives, and quantifiers over finite ranges.

```lean
example : 2 + 3 = 5 ∧ "a" ++ "b" = "ab" := by decide
example : ∀ n, n < 10 → n * n < 100 := by decide
```

It also knows when a statement is false, and says so:

```lean,nocheck
example : 1 + 1 = 15 := by decide
```

```text
error: Tactic `decide` proved that the proposition
  1 + 1 = 15
is false
```

With a variable in the goal there is nothing to evaluate, and `decide` declines:

```lean,nocheck
example (n : Nat) : n + 0 = n := by decide
```

```text
error: Expected type must not contain free variables
  n + 0 = n

Hint: Use the `+revert` option to automatically clean up and revert free variables
```

**`simp`**, the simplifier, rewrites the goal with a large library of equations that have been tagged as simplification rules (`xs ++ [] = xs`, `(xs ++ ys).length = xs.length + ys.length`, `0 + n = n`, and thousands more), and closes the goal if it rewrites to `True`. It handles variables, which is its advantage over `decide`:

```lean
example (n : Nat) : 0 + n = n := by simp
example (xs : List Nat) : (xs ++ []).length = xs.length := by simp
```

`simp` does not unfold your own definitions unless told to. It rewrites with library facts, and `woodlandCritters` is an opaque name to it:

```lean,nocheck
example : woodlandCritters.length > 2 := by simp
```

```text
error: unsolved goals
⊢ 2 < woodlandCritters.length
```

When `simp` cannot finish, it shows what is left, here the original goal with `>` turned around. Naming the definition in brackets adds it to the rewrite rules for this one call:

```lean
example : woodlandCritters.length > 2 := by simp [woodlandCritters]
```

`decide` has no such difficulty with this goal, because evaluation unfolds everything on the way to an answer.

A proposition that you have named with `def` stops both tactics. `by simp` on `OnePlusOneIsTwo` reports that it made no progress, and `decide` cannot find a procedure to run:

```lean,nocheck
example : OnePlusOneIsTwo := by decide
```

```text
error: failed to synthesize
  Decidable OnePlusOneIsTwo
…
```

Instance search does not look inside a `def`, so it never sees the equation behind the name. Unfold it yourself with `by simp [OnePlusOneIsTwo]`, or define the proposition with `abbrev`, which [*The Core Language*](02-core.md) introduced as the definition that instance search and tactics see through.

**`omega`** decides linear arithmetic over `Nat` and `Int`: equalities and inequalities with `+`, subtraction, multiplication by constants, and division or remainder by constants. It reads the hypotheses in scope, which makes it the right tool for index calculations.

```lean
example (i n : Nat) (h : i + 1 < n) : i < n := by omega
```

You will also see `grind`, a newer and more general automation tactic in the style of an SMT solver, which either closes a goal outright or fails. It is put to work in [*Tactics, Induction, and Proofs*](09-tactics.md).

## `Bool` and `Prop`

Lean has two notions of truth, and a functional programmer arriving from a language with only `Bool` will trip on the difference at least once.

`Bool` is the data type you know: two values, `true` and `false`, present at runtime, consumed by pattern matching. `Prop` is the universe of propositions. A `Bool` is an answer; a `Prop` is a statement, which may have no known answer at all (pick your favorite open conjecture). Each has its own operators:

| | `Bool` | `Prop` |
|---|---|---|
| values / inhabitants | `true`, `false` | proofs, if any |
| equality | `a == b` (the `BEq` class) | `a = b` (`Eq`) |
| and, or, not | `&&`, `\|\|`, `!` | `∧`, `∨`, `¬` |
| at runtime | a value | erased |

`∧`, `∨` and `¬` are typed `\and`, `\or` and `\not`; the ASCII spellings are `/\`, `\/` and `Not p`.

```lean
#check 2 + 2 == 4
#check 2 + 2 = 4
#check fun (x : Nat) => x == 1 || x == 2
#check fun (x : Nat) => x = 1 ∨ x = 2
```

```text
2 + 2 == 4 : Bool
2 + 2 = 4 : Prop
fun x => x == 1 || x == 2 : Nat → Bool
fun x => x = 1 ∨ x = 2 : Nat → Prop
```

`==` runs a function supplied by a type class instance and returns a `Bool`. That function could be anything; nothing forces it to agree with `=`. `=` makes a mathematical statement, and for many types (functions, for instance) no program can evaluate it.

### `Decidable` connects them

Many propositions can be evaluated, though, and Lean tracks which with a type class. An instance of `Decidable p` holds a `Bool` together with a proof that the `Bool` is `true` exactly when `p` holds. The standard library provides instances for equality and ordering on the built-in types, and for `∧`, `∨`, `¬` and `→` whenever the parts are decidable. Type classes are the subject of [*Type Classes*](05-classes.md); for now, read `[Decidable p]` as "Lean knows a procedure that computes whether `p` holds".

This class is what `if` runs on. In Lean the condition of `if` is a `Prop`, not a `Bool`:

```lean
#check @ite
```

```text
@ite : {α : Sort u_1} → (c : Prop) → [h : Decidable c] → α → α → α
```

`ite` is the function behind `if … then … else …`. It takes a proposition `c`, an instance-implicit decision procedure for `c`, and the two alternatives. At runtime the proposition is erased and the `Bool` inside the instance selects the result. So `if n < 5 then … else …` is accepted because `<` on `Nat` is decidable, and the same mechanism lets `#eval` print a proposition:

```lean
#eval 3 < 5 ∧ 2 + 2 = 4
```

```text
true
```

The function `decide : (p : Prop) → [Decidable p] → Bool` exposes the conversion directly, and the tactic of the same name is built on it: it evaluates `decide p`, and if the answer is `true`, turns that into a proof of `p`.

### Coercions in both directions

Lean converts between the two silently, which is convenient and is also why the distinction stays blurry for so long.

A `Bool` used where a `Prop` is expected becomes the proposition that it equals `true`:

```lean
#check fun (b : Bool) => (b : Prop)
```

```text
fun b => b = true : Bool → Prop
```

This is why `if xs.isEmpty then … else …` works although `isEmpty` returns a `Bool`: the condition is the proposition `xs.isEmpty = true`, which is decidable.

A decidable `Prop` used where a `Bool` is expected is wrapped in `decide`. That is what lets you write a predicate for `filter` with `>` in it:

```lean
#eval [1, 2, 3].filter (fun x => x > 1)
```

```text
[2, 3]
```

`List.filter` wants `α → Bool`; `x > 1` is a `Prop`; the elaborator inserts `decide`. An undecidable proposition gets no such treatment, and you see a type mismatch between `Prop` and `Bool`.

The practical rule: write `=`, `<`, `∧` in specifications, theorem statements, and `if` conditions; write `==`, `&&` when you want a `Bool` to store or return. Where the `BEq` instance is lawful the two agree, and `simp` and `decide` know how to move between them. That covers every type in this book except `Float`, whose `==` follows IEEE 754 and makes NaN unequal to itself.

### Getting evidence out of `if`

An ordinary `if` forgets what it tested. Write `if h : c then … else …` and the test leaves evidence behind: `h` is a proof of `c` in the first arm and of `¬c` in the second.

```lean
def getOr (xs : List α) (i : Nat) (fallback : α) : α :=
  if h : i < xs.length then xs[i] else fallback
```

Inside the `then` arm the hypothesis `h : i < xs.length` is in scope, and the indexing notation finds it. This is the standard way to turn a runtime check into compile-time evidence, and it is the Lean reading of the pattern that Rust programmers write as `if i < v.len() { v[i] }`, hoping the optimizer drops the second check. Here there is no second check to drop.

> **Dudley asks for the stub**
>
> Dudley has written `if i < xs.length then xs[i] else fallback`. “What
> do you imagine I went to the trouble of asking for?”
>
> Put `h :` after `if`. In the first arm, before you try to retrieve
> anything, write `have ticket : i < xs.length := h`. You can give the
> evidence a second name. Now try moving that line into the other arm.
>
> “The clerk hands me a ticket either way?”
>
> Read the type of `h` there. It says `¬ i < xs.length`. The clerk has
> given you a written refusal.

## Connectives are data types

Suppose the sender promises two things about a list. It has at
least three elements *and* at most five. If the evidence is going
to arrive as a single argument, how would you pack it? Sketch the
type you'd use. Then compare it with `And` below.

For an *or*, the sender can supply evidence for either promise.
A proof that uses it may need to handle both possibilities. Look for that choice in the
constructors of `Or`.

```lean
#print And
#print Or
```

```text
structure And (a b : Prop) : Prop
number of parameters: 2
fields:
  And.left : a
  And.right : b
constructor:
  And.intro {a b : Prop} (left : a) (right : b) : a ∧ b
inductive Or : Prop → Prop → Prop
number of parameters: 2
constructors:
Or.inl : ∀ {a b : Prop}, a → a ∨ b
Or.inr : ∀ {a b : Prop}, b → a ∨ b
```

`And` is a structure with two fields: a proof of `a ∧ b` is a pair of proofs. `Or` is an inductive type with two constructors: a proof of `a ∨ b` is a proof of one side, tagged with which. They are `Prod` and `Sum` (`Either`, `Result`) living in `Prop`. The remaining connectives follow the same logic:

| Proposition | Lean syntax | A proof is |
|---|---|---|
| truth | `True` | the constructor `True.intro` (the unit type) |
| falsity | `False` | nothing; there are no constructors (the empty type) |
| `A` and `B` | `A ∧ B` | a pair `⟨a, b⟩`, that is `And.intro a b` |
| `A` or `B` | `A ∨ B` | `Or.inl a` or `Or.inr b` |
| `A` implies `B` | `A → B` | a function from proofs of `A` to proofs of `B` |
| not `A` | `¬A` | a function `A → False` |
| for all `x`, `P x` | `∀ x, P x` | a function taking each `x` to a proof of `P x` |
| there is an `x` with `P x` | `∃ x, P x` | a pair `⟨x, h⟩` of a witness and a proof `h : P x` |
| `a` equals `b` | `a = b` | `rfl`, when `a` and `b` are definitionally equal |

`∀` and `∃` are typed `\forall` and `\ex` (ASCII `forall` and `exists`); the anonymous-constructor brackets `⟨ ⟩` are `\<` and `\>`.

Implication has no constructor of its own. It is the function type, arrow and all, and proving an implication means writing a function. Negation is defined as implication of `False`: to refute `A`, show how a proof of `A` could be turned into a value of the empty type. `∀` is the dependent function type, where the type of the result mentions the argument, and `∃` is the dependent pair, where the type of the second component mentions the first. [*Programming with Dependent Types*](08-dependent.md) treats both properly; here it is enough that they behave like functions and pairs.

### Proofs written as programs

With the table in hand, a term-mode proof is a small functional program whose type happens to be a proposition. Conjunction commutes because pairs can be swapped:

```lean
theorem andSwap (p q : Prop) : p ∧ q → q ∧ p :=
  fun ⟨hp, hq⟩ => ⟨hq, hp⟩
```

The function destructures its argument with a pattern and rebuilds the pair in the other order. Disjunction commutes because a two-constructor type can be matched and retagged:

```lean
theorem orSwap (p q : Prop) : p ∨ q → q ∨ p
  | .inl hp => .inr hp
  | .inr hq => .inl hq
```

Implication is transitive because functions compose, and a proof by contradiction is a function application:

```lean
theorem chain (p q r : Prop) (f : p → q) (g : q → r) : p → r :=
  g ∘ f

theorem notNot (p : Prop) (hp : p) : ¬¬p :=
  fun hnp => hnp hp
```

In `notNot`, the goal `¬¬p` unfolds to `(p → False) → False`. Given `hnp : p → False` and `hp : p`, applying one to the other produces the required `False`.

From `False`, anything follows, because a `match` on a type with no constructors needs no arms. `nomatch` is that empty match:

```lean
theorem exFalso (p : Prop) : False → p :=
  fun h => nomatch h
```

Quantifiers work as the table says. A universal statement is used by applying it, and an existential one is proved by exhibiting the witness:

```lean
theorem useForall (P : Nat → Prop) (h : ∀ n, P n) : P 5 :=
  h 5

theorem sevenSquared : ∃ n : Nat, n * n = 49 :=
  ⟨7, rfl⟩
```

For `sevenSquared` the elaborator checks the second component against `7 * 7 = 49`, and `rfl` passes by computation.

None of this needed a tactic. Tactics are worth their keep when a proof grows past a few lines or needs search, but the thing they produce is always a term like these, and when a tactic proof confuses you it often helps to ask what function it is building.

### Proofs stay in `Prop`

The place where the analogy with `Prod` and `Sum` breaks is the restriction promised earlier. You may match on a proof of `p ∨ q` to produce another proof, as `orSwap` does. You may not match on it to produce data:

```lean,nocheck
def whichSide (p q : Prop) (h : p ∨ q) : Bool :=
  match h with
  | .inl _ => true
  | .inr _ => false
```

```text
error: Tactic `cases` failed with a nested error:
Tactic `induction` failed: recursor `Or.casesOn` can only eliminate into `Prop`
…
```

The reason is erasure together with proof irrelevance. At runtime there is no `h` to inspect, and logically any two proofs of `p ∨ q` are equal, so a function that returned `true` for one and `false` for another would be returning different results for equal arguments. The same rule stops you from extracting the witness from an `∃` in a program. If a program needs to know which side holds, give it a `Decidable` instance or a `Bool`; if it needs the witness, use a structure in `Type` that carries a value and a proof about it. `Subtype`, in [*Functors, Applicatives, and Monads*](06-monads.md), is the general one, and `Fin`, in [*Programs, Proofs, and Performance*](10-performance.md), is the one for indices.

`And`, `True`, `False` and `Eq` are exempt, because matching on them reveals no information: each has at most one constructor, with only proofs inside. That exemption is what lets `nomatch` on a proof of `False` produce a value of any type, and it is why a function may use an equality proof to convert data from one type to another.

### Try the two promises together

Here's a caller that takes the pair of promises we started with.
One of them will do all the work.

```lean
def thirdOfSmallGroup (xs : List α) (h : 3 ≤ xs.length ∧ xs.length ≤ 5) : α :=
  third xs h.left

#eval thirdOfSmallGroup woodlandCritters (by decide)
```

```text
"snail"
```

Try `h.right` in place of `h.left`. The first field gives us the
lower bound we need, since `2 < xs.length` on natural numbers means
`3 ≤ xs.length`. The second gives us an upper bound. A list with
one rabbit meets that condition too.

## Passing evidence along

This time the sender promises exactly five animals. The promise has
a different type from the one `third` asks for. See if you can spot
both statements in this definition. The second one is hiding in the
type of `third`.

```lean
def thirdOfFive (xs : List α) (h : xs.length = 5) : α :=
  third xs (by omega)
```

`omega` finds `h` among the hypotheses and concludes `xs.length > 2`
from `xs.length = 5`. Change the sender's promise to `xs.length ≥ 3`
and try again. Then see if you can replace `by omega` with a
single letter.

Compare this with returning `Option α`. An `Option` result pushes the failure case forward to every consumer, including consumers who know the index is fine and must invent something to do with a `none` that cannot occur (in practice `unwrap`, `fromJust`, or a comment). A proof argument pushes the obligation backward to the place where the knowledge lives. The check happens once, where the list is built or measured, and every function downstream takes the fact as given. Since proofs are erased, `third` compiles to code that receives one argument and reads the third cell.

The cost is that somebody must supply the proof. When the knowledge is absent, because the list arrived from a file or the network, there is no evidence to pass and `xs[2]?` or an `if h : …` test is the honest choice. Proof arguments do not eliminate runtime checks on unknown data. They stop you from repeating the checks, or forgetting them.

### Letting the caller's proof default

Writing `(by decide)` at every call site gets old. A parameter can carry a default value, and the default may be a tactic, which then runs at each call site, in the caller's context:

```lean
def getAt (xs : Array α) (i : Nat)
    (h : i < xs.size := by get_elem_tactic) : α :=
  xs[i]

#eval getAt #[10, 20, 30] 1

def sumPair (xs : Array Nat) (i : Nat) (h : i + 1 < xs.size) : Nat :=
  getAt xs i + getAt xs (i + 1)
```

```text
20
```

Neither call to `getAt` in `sumPair` mentions a proof, and both are checked: the first needs `i < xs.size` and the second `i + 1 < xs.size`, each derived from `h`. `get_elem_tactic` is the tactic that the `xs[i]` notation itself runs; `by omega` or `by simp` are equally legal defaults. This feature is called an *auto-param*, and the standard library uses it widely, which is why so many library functions that need bounds evidence can be called without visible proofs. When the default tactic fails, the error appears at the call:

```lean,nocheck
#eval getAt #[10, 20, 30] 3
```

```text
error: could not synthesize default value for parameter 'h' using tactics
error: failed to prove index is valid, possible solutions:
  …
⊢ 3 < #[10, 20, 30].size
```

> **Dudley suspects a standing order**
>
> “I thought a default was something you worked out once. Like my
> breakfast.”
>
> Consider two calls to `getAt xs 0`. In one room you know
> `xs.size = 3`. In the next room you know nothing about `xs`. Each call
> asks for a proof of `0 < xs.size`. In the first room you can rewrite
> that to `0 < 3`. In the second, the array might be empty.
>
> “So what travels with `getAt`?”
>
> The instructions for trying to build the proof. The facts they get to
> use come from the room you’re in.
>
> He orders his usual. They’re out of eggs.

## Four ways to index

Lists, arrays, hash maps and the other indexable collections share the same four notations, through a class that [*Type Classes*](05-classes.md) opens up.

| Form | Result type | Out of bounds |
|---|---|---|
| `xs[i]` | `α` | does not compile: Lean must find the proof |
| `xs[i]'h` | `α` | does not compile: `h` is the proof |
| `xs[i]?` | `Option α` | `none` |
| `xs[i]!` | `α` | panics at runtime |

**`xs[i]`** asks `get_elem_tactic` for a proof that the index is valid. The tactic first tries the hypotheses in scope as they stand. Failing that, it tries evaluation (which settles closed goals), the simplifier with arithmetic, and `omega`. It succeeds when the fact is already at hand or follows by arithmetic, as in `sumPair` and `getOr` above. It does not go looking for lemmas about your functions, so a hypothesis that implies the bound only indirectly is not enough:

```lean,nocheck
example (xs : List Nat) (h : xs ≠ []) : Nat := xs[0]
```

```text
error: failed to prove index is valid, possible solutions:
  …
xs : List Nat
h : xs ≠ []
⊢ 0 < xs.length
```

When you see this message, read the context and the goal as a question: do the lines above the turnstile imply the line below it by arithmetic? If they do not, either the code is wrong or a fact is missing, and the first bullet of the message tells you how to add one: prove it in a `have` so that it joins the context. `have` is part of the vocabulary in [*Tactics, Induction, and Proofs*](09-tactics.md).

**`xs[i]'h`** supplies the proof explicitly, for when you already hold one and would rather not depend on what the automation can rediscover:

```lean
def third' (xs : List α) (ok : xs.length > 2) : α := xs[2]'ok
```

**`xs[i]?`** is the `Option` version, with no obligations:

```lean
def thirdOption (xs : List α) : Option α := xs[2]?

#eval thirdOption woodlandCritters
#eval thirdOption ["only", "two"]
```

```text
some "snail"
none
```

**`xs[i]!`** checks at runtime and panics on failure, like indexing in Rust or `!!` in Haskell:

```lean
#eval woodlandCritters[1]!
```

```text
"deer"
```

A panic in Lean is not an exception. The runtime prints a message to standard error and, by default, *continues* with a placeholder value of the result type. Evaluating `woodlandCritters[7]!` prints

```text
PANIC at List.get!Internal Init.GetElem:333:18: invalid index
…
```

(the elided lines are a backtrace) and then yields `""`, the default `String`. Setting the environment variable `LEAN_ABORT_ON_PANIC` makes the process abort instead. That design has a visible consequence for polymorphic code:

```lean,nocheck
def unsafeThird (xs : List α) : α := xs[2]!
```

```text
error: failed to synthesize instance of type class
  Inhabited α

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

`Inhabited α` is the type class of types with a designated default value. `xs[i]!` needs one, both to have something to return after a panic and for a deeper reason: Lean is a logic, and in a logic a function that claims to return an `α` for every `α` would also return a proof of `False` when `α` is instantiated to `False`. Requiring `Inhabited α` keeps `!` from manufacturing values of empty types. The fix is to add `[Inhabited α]` to the signature, an instance-implicit argument of the kind [*Type Classes*](05-classes.md) explains.

### Mind the space

`xs[i]` is indexing only when the bracket touches the collection. With a space, Lean parses a function application whose argument is a one-element list literal:

```lean,nocheck
#eval woodlandCritters [1]
```

```text
error: Function expected at
  woodlandCritters
but this term has type
  List String

Note: Expected a function because this term is being applied to the argument
  [1]
```

The converse matters when calling functions: `f xs[i]` passes one argument, the element; `f xs [i]` passes two.

## How other languages get here

The idea of rejecting bad indices statically is not unique to Lean; what differs is the mechanism.

Refinement type systems, of which Liquid Haskell is the best known to functional programmers, attach a logical predicate to a base type, such as `{v:Int | 0 <= v && v < len xs}`, and send the resulting obligations to an SMT solver. The predicates come from a restricted logic chosen so that the solver can decide them, and for obligations in that fragment nobody writes or sees a proof. Inside the fragment that is more automation than Lean offers; outside it there is much less to fall back on.

Rust checks bounds at runtime for `v[i]`, offers `v.get(i)` returning `Option<&T>`, and relies on the optimizer to remove checks it can show redundant. Whether a check was removed is not visible in the source and not guaranteed. `get_unchecked` skips the check inside `unsafe`, with the proof obligation left as a comment.

Haskell with GADTs and type-level naturals, or OCaml with GADTs, can encode length-indexed vectors and bounded indices. The encodings work, at the price of duplicating numbers at the type level and proving arithmetic facts with hand-built equality witnesses.

Lean's answer is the general one. Types may mention values, propositions are types, so a function's signature can state any mathematical precondition, and a caller satisfies it with a proof term, written by hand or by a tactic. Bounds checking is one use. The same mechanism states that a divisor is nonzero, that a list is sorted, that a recursive call is on a smaller argument, or that an optimized function agrees with its specification, which is where the later chapters go.

### Exercises

For a first outing, try exercise 4 with a list from your own program.
Exercises 1 and 2 are good company if you want to know why a tactic
stopped. Exercises 5 through 7 let you write the proofs yourself.

1. Prove each of `2 + 3 = 5`, `15 - 8 = 7` and `"Hello, ".append "world" = "Hello, world"` with `rfl`, then with `by decide`. Then try `by simp` on each. In Lean 4.36 the string example fails with `` `simp` made no progress ``, although `rfl` and `decide` both succeed on it. What does that tell you about how `simp` works, compared with the other two?
2. `example : 5 < 18 := rfl` fails with the type mismatch shown earlier. Prove `5 < 18` with `by decide`, `by simp` and `by omega`. Then explain why `example : (decide (5 < 18)) = true := rfl` is accepted.
3. Predict the result of `example : 3 - 5 = 0 := rfl` before trying it. Which fact about `Nat` does it reveal?
4. Write `fifth`, which returns the fifth element of a list and takes evidence that the lookup is safe as an argument. Call it on a literal list of six elements. Then write `fifthOr`, which takes a fallback value instead of evidence and calls `fifth` inside `if h : …`.
5. Without tactics, write terms that prove `p ∧ (q ∧ r) → (p ∧ q) ∧ r` and `(p → r) → (q → r) → p ∨ q → r`. What are the second function's analogues called in the language you know best?
6. Prove `¬(p ∨ q) → ¬p ∧ ¬q` as a term. Start by unfolding each `¬` into a function type on paper, then write the pair of functions.
7. Prove `∃ xs : List Nat, xs.length = 3 ∧ xs[0]? = some 7` by giving a witness in angle brackets. Which proofs can be `rfl`?
8. Change `getAt` to use `by omega` as its default tactic. `sumPair` still compiles, but `#eval getAt #[10, 20, 30] 1` no longer does. Read the error and explain what `omega` does not know about `#[10, 20, 30].size` that `decide` or `simp` would find out.

## What to keep

- A proposition is a type in the universe `Prop`; a proof is a value of that type. `theorem name : statement := proof` is checked by the same elaborator and kernel as a `def`.
- Proofs are erased by the compiler, any two proofs of one proposition are equal, and a program cannot match on a proof of `∨` or `∃` to compute data.
- `rfl` proves `a = b` when both sides compute to the same thing (definitional equality). For a variable `n`, proving `0 + n = n` takes more work.
- `by` runs tactics that construct a proof term. `decide` evaluates closed decidable propositions, `simp` rewrites with library equations (name your own definitions in brackets to unfold them), `omega` does linear arithmetic over `Nat` and `Int` using the hypotheses in scope.
- `Bool` is data; `Prop` is a statement. `==`, `&&`, `||` produce `Bool`; `=`, `∧`, `∨` produce `Prop`. `if` takes a `Prop` with a `Decidable` instance, a `Bool` coerces to the proposition `b = true`, and a decidable `Prop` coerces to `Bool` through `decide`.
- `if h : c then … else …` puts a proof of `c` (or `¬c`) in scope in each arm.
- `∧` is a pair, `∨` a two-constructor sum, `→` a function, `¬p` is `p → False`, `∀` a dependent function, `∃` a dependent pair. Term-mode proofs are ordinary programs over these.
- A parameter `(h : i < xs.size)` makes a precondition part of the signature at no runtime cost; `:= by tactic` on such a parameter lets call sites omit it.
- `xs[i]` needs a proof found automatically, `xs[i]'h` takes one explicitly, `xs[i]?` returns an `Option`, `xs[i]!` panics and needs `Inhabited`. No space before the bracket.
