# Tactics, Induction, and Proofs

In [*Lean from Where You Stand*](01-orientation.md) I asked you
to leave everything after `by` alone. Time to take that restriction
off. For the next few pages, please work on a proof that Lean is
unhappy with.

An unfinished proof has a useful property. You can put the cursor
where you stopped and ask Lean what would finish it. In a long proof
you can even go back a few lines and see where a promising idea
went astray. On paper we'll use snapshots of that conversation.

A **goal** is a hole with a type, together with the names you can use
to fill it. If you've used typed holes in Haskell, this part will
feel familiar. A **tactic** can fill the hole or leave you smaller
ones. The proof is finished when there are no holes left.

## A script that writes a term

Here is one small theorem, proved twice. The first proof is a term, as in [*Propositions, Proofs, and Indexing*](04-evidence.md): a function that takes a pair apart and builds the swapped pair.

```lean
theorem and_swap_term (p q : Prop) : p ∧ q → q ∧ p :=
  fun ⟨hp, hq⟩ => ⟨hq, hp⟩
```

For the second proof we'll ask Lean to build the term for us.
The instructions after `by` form a *tactic script*. It runs in the
elaborator. The kernel checks the term it produces.

Start a fresh file and type this much. Stop after `intro h`, even
if the editor has already marked the line in red.

```lean,nocheck
theorem and_swap_tac (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
```

## Reading a goal

Put the cursor after `intro h` and look at the Lean InfoView.
If you see `unsolved goals`, you're in the right place. In a terminal
you can run `lean Scratch.lean` and read the goal in the error message.
The tactic `trace_state` will also print the goal at any point in a
proof without changing it.

```text
p q : Prop
h : p ∧ q
⊢ q ∧ p
```

Everything above the `⊢` line is the local context: the variables you may use, each with its type. The theorem's parameters `p` and `q` are there because parameters left of the colon are already in scope. `h` is a **hypothesis**, which is only a name for a local variable whose type happens to be a proposition. After the turnstile `⊢` (you rarely type it, but it is `\vdash` or `\|-`) comes the type of the hole. Read the whole display as a function signature whose body you owe: given `p`, `q` and `h`, return a `q ∧ p`.

`intro h` took the argument of our function and gave it a name.
Now we have a pair in one order and want a pair in the other.
Add these lines at the same indentation as `intro h`.

```lean,nocheck
  obtain ⟨hp, hq⟩ := h
  constructor
```

Move the cursor from the end of the first line to the end of the
second. `obtain` takes the pair apart. `constructor` starts to build
the new pair and leaves a hole for each field.

```text
case left
p q : Prop
hp : p
hq : q
⊢ q

case right
p q : Prop
hp : p
hq : q
⊢ p
```

The tags `case left` and `case right` come from the field names of
`And`. Tactics work on the first goal unless you say otherwise.

Find `⊢ q`. Look above it for a name whose type is `q`. Type a new
line starting with `· exact` and put that name after it. The bullet
(`\.` in the editor) focuses on one goal. `exact` asks you to give
the whole answer to that goal.

If two goals became one, that was a successful edit. The theorem
can stay red while you finish the other half. Try it before looking
at the finished script.

> **Dudley leaves a proof open overnight**
>
> He comes in early. “It’s still red.”
>
> Yesterday there were two goals, `q` and `p`. Put the cursor after the
> first bullet. Which one is still there?
>
> “Only `p`. I thought the first half had gone bad overnight.”
>
> Delete the bullet and its `exact` for a moment. There’s `q` again.
> Undo the deletion. See it disappear? The unfinished proof contains a
> perfectly good answer to one question. Lean will keep checking it
> while you work on the other.
>
> He writes *one to go* on a slip of paper. In the morning he’ll know
> where to put the cursor.

### The finished pair

```lean
theorem and_swap_tac (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  obtain ⟨hp, hq⟩ := h
  constructor
  · exact hq
  · exact hp
```

If you put `hp` first, take a look at the type Lean expected on
that line. It's easy to put the pieces back in the order they came
out. The goal keeps track of which order you promised.

You can ask what the script wrote:

```lean
#print and_swap_tac
```

```text
theorem and_swap_tac : ∀ (p q : Prop), p ∧ q → q ∧ p :=
fun p q h => And.casesOn h fun hp hq => ⟨hq, hp⟩
```

That is the first proof again, with the pattern match spelled as `And.casesOn`. The two styles also mix freely. `by` may appear anywhere a term is expected, so a term can delegate one awkward argument to a tactic block, and `exact` takes any term, so a script can drop into term mode for a step that is easier to write than to describe.

### Other ways to see a hole

Term mode shows the same information when you leave a hole. Writing `_` where Lean cannot infer the term gives an error that prints the hole in the same format:

```lean,nocheck
example (p q : Prop) : p ∧ q → q ∧ p :=
  fun h => ⟨_, h.1⟩
```

```text
error: don't know how to synthesize placeholder for argument `left`
context:
p q : Prop
h : p ∧ q
⊢ q
```

One more piece of notation. Names that Lean invents, and that your script therefore cannot refer to, are printed with a dagger:

```lean,nocheck
example (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  cases h
  trace_state
```

```text
case intro
p q : Prop
left✝ : p
right✝ : q
⊢ q ∧ p
```

`left✝` and `right✝` are *inaccessible*: they exist, tactics that search the context can find them, but you cannot write them. This is hygiene, the same idea as in a hygienic macro system, and it keeps scripts from depending on names an implementation detail happened to choose. When you want to use a hypothesis by name, name it yourself.

## Induction is recursion

A proof of `∀ n : Nat, P n` is a function from `n` to a proof of `P n`. When no single expression works for every `n`, you write that function the way you write any function on `Nat`: by pattern matching, with a recursive call on the predecessor. The recursive call returns a proof of `P n` while you are building a proof of `P (n + 1)`. Mathematics calls that returned value the *induction hypothesis*, calls the `0` arm the *base case* and the `n + 1` arm the *induction step*. Structural recursion's termination check is what makes this sound: a "proof" that called itself on a larger number would prove anything.

The running example is `Nat.plusR` from [*Programming with Dependent Types*](08-dependent.md), addition defined by recursion on the second argument:

```lean
def Nat.plusR : Nat → Nat → Nat
  | n, 0 => n
  | n, k + 1 => plusR n k + 1
```

`Nat.plusR n 0 = n` holds by `rfl`, by the first equation. `Nat.plusR 0 k = k` does not: with a variable in the second position, neither equation fires. It needs induction on `k`. That chapter wrote the induction as a recursive function:

```lean
theorem plusR_zero_left_rec : (k : Nat) → k = Nat.plusR 0 k
  | 0 => rfl
  | k + 1 => congrArg (· + 1) (plusR_zero_left_rec k)
```

Keep that little function in view. In a moment Lean will do the
recursive call for us. See if you can recognize its result among
the names above the turnstile.

### Step by step

Start with `induction k` alone and look at what it leaves:

```lean,nocheck
theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k
```

```text
error: unsolved goals
case zero
⊢ 0 = Nat.plusR 0 0

case succ
n✝ : Nat
a✝ : n✝ = Nat.plusR 0 n✝
⊢ n✝ + 1 = Nat.plusR 0 (n✝ + 1)
```

Two goals, tagged with the constructor names of `Nat`. In `zero`, the statement has `0` for `k`. In `succ`, there is a predecessor `n✝`, an induction hypothesis `a✝` that is the statement at `n✝`, and a goal that is the statement at `n✝ + 1`. Both new names are inaccessible. The `with` form names them, and it also checks that every constructor is handled, as `match` does:

```lean,nocheck
theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => rfl
  | succ n ih => skip
```

```text
error: unsolved goals
case succ
n : Nat
ih : n = Nat.plusR 0 n
⊢ n + 1 = Nat.plusR 0 (n + 1)
```

`skip` does nothing; it is there so the script parses while you look. The base case went through with `rfl`, since `Nat.plusR 0 0` computes to `0`. What follows each bar is a constructor name and then names for what that case introduces: constructor arguments first, then one induction hypothesis per recursive argument. Supply too many and Lean objects:

```text
error: Too many variable names provided at alternative `succ`: 5 provided, but 2 expected
```

Leave the `zero` arm alone from here on. Every time you change the
other arm, Lean will check that the first one still works.

In the step, the hypothesis mentions `Nat.plusR 0 n` and the goal mentions `Nat.plusR 0 (n + 1)`. The second equation of `plusR` relates them, so replace `skip` with a new line indented two spaces farther than
the bar. Put `unfold Nat.plusR` there. This tactic expands the
definition. Look at what changed on the right.

```text
case succ
n : Nat
ih : n = Nat.plusR 0 n
⊢ n + 1 = Nat.plusR 0 n + 1
```

Look for both sides of `ih` in the goal. The tactic `rw [ih]`
rewrites from left to right, replacing occurrences of the left side
with the right. Count how many times `n` appears before you try it.
Then add `rw [ih]` on the next line, lined up with `unfold`.

```text
case succ
n : Nat
ih : n = Nat.plusR 0 n
⊢ Nat.plusR 0 n + 1 = Nat.plusR 0 (Nat.plusR 0 n) + 1
```

The goal grew. If that was your first idea too, keep it on the
screen for a moment. Both occurrences of `n` were replaced, including
the one inside the call. The equation we picked is useful. We used
it in the direction that made more work.

Edit that same line to read `rw [← ih]`. The arrow (`\l` or `<-`)
asks for the reverse direction. Now Lean replaces `Nat.plusR 0 n`
with `n`. What remains is `n + 1 = n + 1`. At the end of a rewrite
`rw` tries `rfl`, so even that last goal disappears.

Here's the whole proof to compare with yours.

```lean
theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    unfold Nat.plusR
    rw [← ih]
```

The two arms correspond to the two arms of the recursive definition.
`ih` is the result of the recursive call. When you use induction on
a list, look for a fact about the tail in the same place.

Orientation will come up again. An equation is a fact with no direction, but every use of it as a rewrite rule has one, and the statement `k = Nat.plusR 0 k` puts the complicated side on the right, which is the unhelpful way round for a rule.

> **Dudley edits the wrong line**
>
> “I replaced `rw [ih]` with `rw [← ih]` and it worked. How would I have
> thought of that?”
>
> He’s got two copies of the goal. On the first he circles every `n`. On
> the second he draws a box around each whole `Nat.plusR 0 n`. There are
> two circles on the first sheet and one box on the second.
>
> “Replace the box by `n` and I’m home. Replace both circles by boxes
> and I’ll be here till Christmas.”
>
> When you’re unsure which way to rewrite, do the circling first. It’s
> cheaper than trying to read a much larger goal.

### What `induction` compiles to

You can go straight to *Golfing a proof* if you're curious how
short this script can get. Stay here if you'd like to know how
Lean picked the type of `ih`.

Every inductive type comes with a *recursor*, generated by Lean when the type is declared. It is the type's fold, with a dependent type:

```lean
#check @Nat.rec
```

```text
@Nat.rec : {motive : Nat → Sort u_1} → motive Nat.zero → ((n : Nat) → motive n → motive n.succ) → (t : Nat) → motive t
```

`motive` is the statement, as a function of the number: here `fun k => k = Nat.plusR 0 k`. The next two arguments are the base case and the step, and the step receives `motive n`, the induction hypothesis. With a constant motive such as `fun _ => String`, this is the ordinary fold over a natural number; the dependency is what lets the result type vary with the input. The `induction` tactic finds the motive by abstracting the goal over the variable you name, applies the recursor, and hands you its remaining arguments as goals. Structurally recursive definitions are compiled to recursors too, so the recursive-function proof and the tactic proof end up as the same kind of term in the kernel.

For `Nat`, the tactic uses `Nat.recAux`, a restatement of `Nat.rec` phrased with `0` and `n + 1` in place of `Nat.zero` and `Nat.succ n`. That is why the goals above say `n + 1`. The two spellings are definitionally equal, and Lean's library consistently prefers the arithmetic one. The `@[induction_eliminator]` attribute on `Nat.recAux` is what makes the tactic choose it, and a library can register a replacement for its own types the same way.

`cases` is the same tactic without the induction hypothesis. Use it when the proof splits on the shape of a value and does not need the smaller instance.

## Golfing a proof

The tactic proof above is no shorter than the recursive function. Scripts get shorter when you let automation take the routine steps, and Lean users call the game of shortening a script *golf*. The progression is worth seeing once, because all of its stages turn up in real code.

Stage one replaces the manual unfold-and-rewrite with the simplifier. Plain `simp` reports ``error: `simp` made no progress``, because it does not unfold your definitions unless asked. Given the definition, it gets further:

```lean,nocheck
  | succ n ih =>
    simp [Nat.plusR]
```

```text
error: unsolved goals
case succ
n : Nat
ih : n = Nat.plusR 0 n
⊢ n = Nat.plusR 0 n
```

`simp` unfolded `plusR` with its second equation and then cancelled the `+ 1` on both sides, using the library lemma `Nat.add_right_cancel_iff`. What remains is the induction hypothesis, word for word, so `exact ih` or `assumption` finishes.

Stage two notices that both cases now start the same way, since `simp [Nat.plusR]` also proves the base case. Drop the `with` and use `<;>` to send one tactic to every case:

```lean
example (k : Nat) : k = Nat.plusR 0 k := by
  induction k <;> simp [Nat.plusR] <;> assumption
```

`induction k` yields two goals. `simp [Nat.plusR]` runs on both; it closes `zero` and transforms `succ`. `assumption` runs on whatever is left, which is the single `succ` goal. `exact ih` would not work here: without `with`, the hypothesis has no accessible name.

Stage three hands the cases to a tactic that needs no direction:

```lean
example (k : Nat) : k = Nat.plusR 0 k := by
  induction k <;> grind [Nat.plusR]
```

Which version to keep depends on who reads it. The structured `induction … with` form states the shape of the argument and fails loudly, in the right place, when a constructor is added or a definition changes. Prefer it when the cases differ in an interesting way, or when the proof is one a reader should be able to follow. The one-liner suits a lemma whose proof is "induction, and then the obvious thing in each case", and that description fits a large share of the lemmas about any program. There the short form is also the sturdier one, because it does not mention the intermediate goals and so survives small changes to them. Stop golfing when the script still shows what the induction is on and which facts it needs. Below that point you are saving characters and spending the reader's time.

## A working vocabulary

Use this section when you have a goal open and want to know what
to try. For a function, start with `intro`. For an equation with
a familiar expression on one side, look at `rw`. To put your new
induction skills to work now, skip ahead to *Induction on trees and
lists*. You can come back here with a particular goal in mind.

### Functions: `intro`, `exact`, `apply`

`intro x` handles a goal that is a function type, an implication, or a `∀`, by introducing the argument. It accepts patterns, so `intro ⟨hp, hq⟩` destructures on the way in. `exact e` closes the goal with the term `e`, which must have the goal's type.

`apply f` works backward. If the goal is `q` and `f : p → q`, then `apply f` fills the hole with `f ?_` and the new goal is `p`:

```lean
example (p q : Prop) (hp : p) (hpq : p → q) : q := by
  apply hpq
  exact hp
```

After `apply hpq`:

```text
p q : Prop
hp : p
hpq : p → q
⊢ p
```

When `f` takes several arguments, every argument that unification cannot determine becomes a goal. `assumption` is `exact` without the name: it closes the goal with whichever hypothesis has the right type, including inaccessible ones.

### Data: `constructor`, `cases`, `obtain`

To *produce* a value of an inductive type you apply a constructor; to *consume* one you match on it. Each has tactics.

`constructor` applies the first constructor that fits, which is the right thing for single-constructor types such as `∧` and `↔`. For `∨`, `left` and `right` choose. For `∃`, the anonymous constructor is the usual choice: `exact ⟨witness, proof⟩`.

`cases` is `match`. It splits the goal into one goal per constructor, and its `with` form names the constructor arguments:

```lean
example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h with
  | inl hp => right; exact hp
  | inr hq => left; exact hq
```

The alternatives look like `match` arms, but what follows the bar is a constructor name and then names for its arguments, not a pattern, so nesting is not allowed here. A `;` puts two tactics on one line. For nested patterns use `obtain` (one constructor, like a destructuring `let`) or `rcases` (several), whose patterns use `⟨_, _⟩` for a constructor's arguments and `|` between alternatives:

```lean
example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  rcases h with hp | hq
  · right; exact hp
  · left; exact hq

example (n : Nat) (h : ∃ m, n = m + 1) : n > 0 := by
  obtain ⟨m, hm⟩ := h
  rw [hm]
  exact Nat.succ_pos m
```

Plain `match h with | .inl hp => …` also works inside a tactic block, with tactics on the right of each `=>`.

`cases` does more than `match` does in a language without dependent types, because it also refines the *context*. When you split a list `xs` that some hypothesis talks about, the hypothesis is rewritten in each case:

```lean
example (xs : List Nat) (h : xs ≠ []) : ∃ y ys, xs = y :: ys := by
  cases xs with
  | nil => contradiction
  | cons y ys => exact ⟨y, ys, rfl⟩
```

In the `nil` case the state is

```text
case nil
h : [] ≠ []
⊢ ∃ y ys, [] = y :: ys
```

and `contradiction` closes it: the context contains an absurd hypothesis, so the case cannot occur and nothing needs to be produced. This is the tactic counterpart of an impossible match arm.

For code that branches with `if` or `match`, `split` breaks the goal into one goal per arm and records the condition as a hypothesis in each.

> **Dudley works backward**
>
> He turns back to `apply`. “I have a proof of `p`. Now I’ve typed
> `apply hpq` and the machine wants a proof of `p`. Why did I bring one
> if I have to prove it again?”
>
> On the back of his slip I write `hpq (    )`.
>
> “What goes in the space?”
>
> “`hp`.”
>
> “And the type of the whole thing?”
>
> “`q`. Oh. That was the original question.”
>
> Put `exact hp` in the script. Then try replacing *both* lines with
> `exact hpq hp`. The goal that appeared in the middle was the label on
> the blank.
>
> “Wait. That last case had `h : [] ≠ []`. So `h` is a function too?”
>
> Yes. It takes a proof of `[] = []` and returns a proof of `False`.
> Fill in `h (    )`. For once, `rfl` gets you into a contradiction.

### Equations: `rfl`, `rw`, `unfold`, `show`

`rfl` closes a goal `a = b` when the two sides are definitionally equal. As [*Programming with Dependent Types*](08-dependent.md) showed, which equations hold by computation depends on how functions are defined: `Nat` addition recurses on its second argument, so `n + 0 = n` holds by `rfl` and `0 + n = n` does not.

Equations that are true but not by computation need proofs, and once proved they are used by *rewriting*. `rw [h]`, with `h : a = b`, replaces every occurrence of `a` in the goal by `b`. `rw [← h]` goes the other way, replacing `b` by `a` (the arrow is `\l` or `<-`). The list may hold several rewrites, performed in order:

```lean
example (a b c : Nat) (hab : a = b) (hcb : c = b) : a + 1 = c + 1 := by
  rw [hab, ← hcb]
```

After the first rewrite the goal is `b + 1 = c + 1`; the second turns the `b` back into `c`, and `rw` then tries `rfl`, which closes `c + 1 = c + 1`. The rewrite rule may be a library theorem with universally quantified variables, in which case `rw` instantiates it at the first place it matches. That is not always the place you meant. `rw [Nat.add_comm]` on `a + b + c = a + c + b` commutes the outermost addition and produces `c + (a + b) = a + c + b`. Supplying arguments pins the rule down: `rw [Nat.add_comm a b]` rewrites only `a + b`. `rw [h] at h'` rewrites in a hypothesis instead of the goal.

`unfold f` replaces `f` by its definition. `show t` restates the goal as `t`, which must be definitionally equal to the current goal; it is a type ascription on the hole. Use it to make a computation step visible and to document where the proof stands.

### Simplification: `simp`

`rw` performs the rewrites you list, once each, in order. `simp`, met in [*Propositions, Proofs, and Indexing*](04-evidence.md), is the automated version: it rewrites the goal repeatedly with a large library of equations until none applies, and closes the goal if what remains is trivially true. A later section explains the machinery. The forms you will type are these:

- `simp` uses the library's default set of simplification lemmas.
- `simp [f, h]` adds to that set: the defining equations of the function `f`, so that calls to `f` on constructor arguments unfold, and the hypothesis or theorem `h` as a rewrite rule. `simp [← h]` uses `h` right to left, and `simp [*]` adds every hypothesis in the context.
- `simp only [a, b]` uses the listed rules and nothing else.
- `simp at h` simplifies the hypothesis `h` instead of the goal.
- `simp_all` simplifies the goal and all hypotheses, using each to rewrite the others, until nothing changes.

```lean
example (xs : List Nat) : ([] ++ xs).reverse.reverse = xs := by
  simp

example (n : Nat) (xs : List Nat) (h : (n :: xs).length = 3) :
    xs.length = 2 := by
  simp at h
  exact h

example (a b : Nat) (h1 : a = 2) (h2 : b = a + 1) : b = 3 := by
  simp_all
```

In the second example, `simp at h` turns `h` into `xs.length = 2`: it knows the length of a cons cell, and it cancels the `+ 1` against the literal.

### Decision procedures: `decide`, `omega`, `grind`

Some classes of goal are decidable, and for those you should not be thinking at all.

`decide` evaluates a closed decidable proposition, as in [*Propositions, Proofs, and Indexing*](04-evidence.md): a concrete statement such as `2 ^ 10 = 1024`, or a bounded quantifier such as `∀ n, n < 5 → n * n < 25`. A goal with free variables gives it nothing to evaluate.

`omega` decides linear arithmetic over `Nat` and `Int`. Its language is `=`, `<` and `≤` between terms built with `+`, `-`, and multiplication, `/` and `%` by literals, combined with `¬`, `∧`, `∨`, `→` and `↔`. It collects the relevant hypotheses from the context by itself.

```lean
example (a b c : Nat) (h1 : a < b) (h2 : b ≤ c) : 2 * a + 1 < 2 * c := by
  omega
```

Index-bound obligations (`i < xs.size`, `i + 1 ≤ n`) are nearly always of this form, and `omega` is the standard way to discharge them. Anything else, a product of two variables or a call to your own function, is an opaque atom to it, so it cannot prove `a * b = b * a`.

`grind` is newer and broader, an automated prover in the style of an SMT solver. It negates the goal and looks for a contradiction, combining congruence closure (if `a = b` then `f a = f b`), instantiation of library theorems that have been annotated for it, case splitting, and solvers for linear arithmetic and commutative rings. It uses the local hypotheses without being asked.

```lean
example (f : Nat → Nat) (a b : Nat) (h1 : a = b) (h2 : f a = 3) : f b = 3 := by
  grind

example (a b : Nat) : a * b = b * a := by
  grind

example (xs : List Nat) (h : xs ≠ []) : 0 < xs.length := by
  grind
```

It is not an oracle. `a ≤ b → a * a ≤ b * b` is true, and `grind` fails on it in Lean 4.36: its arithmetic on inequalities is linear. The failure report is a page of internal state that takes practice to read. A proof by `grind` also tells the reader nothing about *why* the statement holds. Use it for goals you consider obvious and would rather not spell out; do not expect it to find the idea of a proof for you.

### Local structure: `have`, `calc`, and friends

`have name : t := e` proves an intermediate fact and adds it to the context. It is `let` for proofs, and the proof may itself be a `by` block:

```lean
example (p q : Prop) (hp : p) (hpq : p → q) : q := by
  have hq : q := hpq hp
  exact hq
```

`calc` writes a chain of equalities (or inequalities) with a justification per link, and composes them by transitivity. The `_` stands for the previous right-hand side.

```lean
example (a b c d : Nat) (h1 : a = b) (h2 : b = c + 1) (h3 : c = d) :
    a = d + 1 :=
  calc a = b := h1
    _ = c + 1 := h2
    _ = d + 1 := by rw [h3]
```

`calc` is a term, and also works as a tactic. For equational reasoning of more than two steps it is the most readable form.

When a tactic leaves several goals, you choose how to address them:

- `·` focuses on the first goal and fails if its block does not close it. This is the default way to keep a script's shape matched to the proof's shape.
- `case tag x y => tacs` selects a goal by its tag, in any order, and names its inaccessible variables. `next x y => tacs` does the same for the first goal without needing the tag.
- `t1 <;> t2` runs `t1`, then runs `t2` on *every* goal `t1` produced.
- `all_goals t` runs `t` on every open goal. `repeat t` applies `t` until it fails. `first | t1 | t2` tries alternatives in order, and `try t` is `first | t | skip`.

```lean
example (p q r : Prop) (hp : p) (hq : q) (hr : r) : (p ∧ q) ∧ (q ∧ r) := by
  repeat' constructor
  all_goals first | exact hp | exact hq | exact hr
```

`repeat'` is the variant of `repeat` that recurses into all the subgoals; here it yields four goals, tagged `left.left`, `left.right`, `right.left` and `right.right`. The combinators form a small language of failure and backtracking, and `first` and `repeat` behave as their namesakes do in a parser-combinator library.

### Search and placeholders: `exact?`, `simp?`, `sorry`

If you can state the fact you need but have no idea what it’s called, let Lean do some of the hunting. `exact?` searches it for a theorem that closes the goal, and reports what it found:

```lean,nocheck
example (a b : Nat) (h : a ≤ b) : a < b + 1 := by
  exact?
```

```text
Try this:
  [apply] exact Nat.lt_succ_of_le h
```

In the editor the suggestion is a click away from replacing the `exact?`. Replace it: the search is slow, and the result is the documentation. `rw?` does the same for a single rewrite, and `simp?`, discussed below, reports which lemmas the simplifier used.

`sorry` closes any goal, by cheating. The declaration compiles with the warning ``declaration uses `sorry` ``, and `#print axioms` on anything that depends on it lists `sorryAx`. It is the proof-side `undefined` or `todo!()`, and it supports the same top-down style: state the lemmas you need, `sorry` them, check that the main proof goes through, then come back. A finished development has none.

## Induction on trees and lists

Induction works on every inductive type, which is where the name comes from. Constructors without recursive arguments are base cases. A constructor with recursive arguments is an induction step with one hypothesis per recursive argument. Here is the binary tree from the original book, with a function that counts branches and one that flips the tree left to right:

```lean
inductive BinTree (α : Type) where
  | leaf : BinTree α
  | branch : BinTree α → α → BinTree α → BinTree α

def BinTree.count : BinTree α → Nat
  | .leaf => 0
  | .branch l _ r => 1 + l.count + r.count

def BinTree.mirror : BinTree α → BinTree α
  | .leaf => .leaf
  | .branch l x r => .branch (mirror r) x (mirror l)
```

Mirroring preserves the count. Before you read the proof, try
writing the first line after `by` and leave the two cases unfinished.
There are two recursive calls in `mirror`. Find the result of each
in the `branch` case, then predict which one you'll need first after
unfolding `mirror`. Remember that the branches trade places.

```lean
theorem BinTree.mirror_count (t : BinTree α) :
    t.mirror.count = t.count := by
  induction t with
  | leaf => rfl
  | branch l x r ihl ihr =>
    simp [BinTree.mirror, BinTree.count]
    rw [ihl, ihr]
    omega
```

On entry to the `branch` case the state is:

```text
case branch
α : Type
l : BinTree α
x : α
r : BinTree α
ihl : l.mirror.count = l.count
ihr : r.mirror.count = r.count
⊢ (l.branch x r).mirror.count = (l.branch x r).count
```

Nothing in the goal matches a hypothesis yet, because `mirror` and `count` are applied to a `branch` and have not been unfolded. `simp [BinTree.mirror, BinTree.count]` unfolds both:

```text
…
⊢ 1 + r.mirror.count + l.mirror.count = 1 + l.count + r.count
```

Now the left-hand sides of `ihl` and `ihr` appear, and `rw [ihl, ihr]` uses them:

```text
…
⊢ 1 + r.count + l.count = 1 + l.count + r.count
```

This is true by commutativity and associativity of addition, and proving it from `Nat.add_comm` and `Nat.add_assoc` by hand is exactly the busywork `omega` exists to remove.

> **Dudley takes the mirror down**
>
> “Why `omega`? After the two rewrites, haven’t I finished the
> induction?”
>
> Pretend the left subtree contains two entries and the right contains
> five. His last line now says `1 + 5 + 2 = 1 + 2 + 5`. Both sides
> compute to eight. Erase the numerals and put `r.count` and `l.count`
> back.
>
> “Ah. They may agree, but I can’t do the addition yet.”
>
> The two hypotheses have disposed of every mention of mirroring. The
> remaining question is about rearranging a sum. You could give it to
> someone who has never seen a tree.

The golfing goes as before. The hypotheses can go into the `simp` call as extra rewrite rules, and `*` stands for all of them, so nothing case-specific is left and the script collapses:

```lean
example (t : BinTree α) : t.mirror.count = t.count := by
  induction t <;> simp [BinTree.mirror, BinTree.count, *] <;> omega
```

The simplifier can also do the arithmetic itself, when given the `+arith` option. This is the spelling the original book uses:

```lean
example (t : BinTree α) : t.mirror.count = t.count := by
  induction t <;> simp +arith [BinTree.mirror, BinTree.count, *]
```

Older tutorials write `simp_arith`. Lean 4.36 rejects that with an error saying it has been deprecated in favor of `simp +arith`. And `grind` needs only the definitions:

```lean
example (t : BinTree α) : t.mirror.count = t.count := by
  induction t <;> grind [BinTree.mirror, BinTree.count]
```

Lists are the type you will do induction on most. The library's `++` recurses on its left argument, so `[] ++ xs = xs` holds by `rfl` and `xs ++ [] = xs` needs induction, the same asymmetry as `plusR`:

```lean
theorem append_nil' (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, ih]
```

The step's goal is printed as `x :: xs ++ [] = x :: xs`. Since `::` binds tighter than `++`, the left side is `(x :: xs) ++ []`. The library lemma `List.cons_append`, which states `a :: as ++ bs = a :: (as ++ bs)`, is the second defining equation of append, and rewriting with it exposes `xs ++ []` for the hypothesis. This theorem is in the library as `List.append_nil`, and its sibling `List.append_assoc` (`as ++ bs ++ cs = as ++ (bs ++ cs)`) has the same proof shape. Both are tagged for `simp`, which is why you never had to think about them.

## Generalizing the hypothesis

The induction hypothesis is the theorem's statement at a smaller value, with every other variable held fixed. Sometimes fixed is wrong. Take a tail-recursive length, whose accumulator changes at each call:

```lean
def lenAcc (acc : Nat) : List α → Nat
  | [] => acc
  | _ :: xs => lenAcc (acc + 1) xs
```

Try to prove `lenAcc acc xs = acc + xs.length` by `induction xs`, and after unfolding, the step looks like this:

```text
case cons
α : Type u_1
acc : Nat
x : α
xs : List α
ih : lenAcc acc xs = acc + xs.length
⊢ lenAcc (acc + 1) xs = acc + (xs.length + 1)
```

The hypothesis is about `lenAcc acc xs`. The goal is about `lenAcc (acc + 1) xs`. They talk about different accumulators and `ih` is useless. As a recursive function, this is a recursive call that needs a different argument from the one it was given, and the fix is the same: make `acc` a parameter of the recursion. `generalizing acc` does that, by quantifying over `acc` in the motive:

```lean
theorem lenAcc_eq (acc : Nat) (xs : List α) :
    lenAcc acc xs = acc + xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp [lenAcc, ih]
    omega
```

```text
case cons
α : Type u_1
x : α
xs : List α
ih : ∀ (acc : Nat), lenAcc acc xs = acc + xs.length
acc : Nat
⊢ lenAcc acc (x :: xs) = acc + (x :: xs).length
```

Now `ih` holds for every accumulator, and `simp` instantiates it at `acc + 1`. The statement itself was already a generalization. The theorem you want is `lenAcc 0 xs = xs.length`, and that cannot be proved by induction directly, because its hypothesis would be stuck at accumulator `0`. You first state the stronger fact about an arbitrary `acc`. Finding the right generalization is the one creative step in most proofs about accumulator-passing code, and [*Programs, Proofs, and Performance*](10-performance.md) treats it at length.

## Functional induction

`induction` follows the constructors of a *type*. Some functions do not recurse that way:

```lean
def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => half n + 1
```

`half` has two base cases and steps by two. Induction on `n` gives a hypothesis about `half n` and a goal about `half (n + 1)`, and the definition does not relate those. What you want is an induction principle shaped like the function: a case per equation, and a hypothesis per recursive call. Lean derives one for every recursive function, under the name `f.induct`:

```lean
#check @half.induct
```

```text
half.induct : ∀ (motive : Nat → Prop),
  motive 0 → motive 1 → (∀ (n : Nat), motive n → motive n.succ.succ) → ∀ (a : Nat), motive a
```

The `fun_induction` tactic applies it. You name the call you are reasoning about (the arguments may be omitted when the goal contains only one call), and each case comes with that call already unfolded:

```lean
theorem two_mul_half_le (n : Nat) : 2 * half n ≤ n := by
  fun_induction half n with
  | case1 => decide
  | case2 => decide
  | case3 n ih => omega
```

The cases are numbered in the order of the function's equations. In the third:

```text
case case3
n : Nat
ih : 2 * half n ≤ n
⊢ 2 * (half n + 1) ≤ n.succ.succ
```

`half (n + 2)` has become `half n + 1`, the hypothesis covers the one recursive call, and the rest is linear arithmetic. The whole proof golfs to `fun_induction half n <;> omega`. The longer spelling `induction n using half.induct` applies the same principle without the automatic unfolding.

Functional induction pays most for functions with several arguments that change together, with accumulators, or with recursion justified by a termination proof instead of by structure, where the hypothesis you need is hard to phrase by hand. `lenAcc_eq` above can be proved with `fun_induction lenAcc acc xs <;> grind`, with no `generalizing`, because the derived principle already varies the accumulator the way the function does. The tactic has a limit. The derived motive ranges over every argument the definition pattern-matches on, and the tactic generalizes the goal to fit. `Nat.plusR` matches on both of its arguments, so `fun_induction Nat.plusR 0 k` replaces the `0` by a variable and produces a base case `0 = n`, which is not provable. Ordinary `induction k` is the right tool there.

## How `simp` works

`simp` is a term-rewriting engine. Its rule set is every theorem tagged with the `@[simp]` attribute, plus whatever you add in brackets. Each rule is an equation `lhs = rhs` (or an `↔`), always used left to right. `simp` walks the goal, rewrites any subterm matching some rule's left side, and repeats until no rule applies. Then it closes the goal if it has become `True` or an equation with identical sides. Unlike `rw`, it rewrites under binders such as `fun` and `∀`, it can use rules with side conditions if it can prove the conditions by simplifying them, and it evaluates arithmetic on literals.

A rule set raises the two questions of any rewriting system, termination and normal form, and the library answers both with a convention. A `simp` lemma's right-hand side should be simpler than its left, and the tagged lemmas together should push terms toward a single normal form. `List.append_nil : as ++ [] = as` and `List.length_append : (as ++ bs).length = as.length + bs.length` are simp lemmas, and each moves in an agreed direction (fewer operations; `length` pushed inward). You extend the set by tagging your own theorems:

```lean
@[simp] theorem BinTree.mirror_mirror (t : BinTree α) :
    t.mirror.mirror = t := by
  induction t <;> simp [BinTree.mirror, *]

example (t : BinTree Nat) : t.mirror.mirror.mirror = t.mirror := by
  simp
```

Tag a theorem when its left side is unambiguously the more complicated one. `mirror_mirror` qualifies. `mirror_count` is debatable, and commutativity never qualifies.

Passing the name of a pattern-matching function, as in `simp [BinTree.mirror]`, adds the function's *equation lemmas*: one per arm of its definition, generated automatically. That is why the function unfolds only where an arm matches. `BinTree.mirror (.branch l x r)` rewrites; `BinTree.mirror t` for a variable `t` stays put, which is what you want, since unfolding it would produce a `match` that cannot reduce.

With this model, the ways `simp` fails become predictable.

**No progress.** No rule matched. Usually a definition has to be unfolded first (`simp [f]`), or the needed fact is a hypothesis (`simp [h]` or `simp [*]`).

**A leftover goal.** `simp` reached a normal form that is not `True`. This is not an error in itself: simplify, then finish with something else, as `simp […] <;> omega` did above.

**A loop.** A rule whose right side contains an instance of its left side rewrites forever:

```lean,nocheck
example (f : Nat → Nat) (h : ∀ x, f x = f (x + 1)) : f 0 = 0 := by
  simp [h]
```

```text
error: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
…
```

The orientation problem from `plusR_zero_left` is an instance. Its hypothesis `ih : n = Nat.plusR 0 n` has a bare variable on the left, and as a left-to-right rule it rewrites `n` to `Nat.plusR 0 n`, then the `n` inside that, and so on. `induction k <;> simp_all [Nat.plusR]` fails on that theorem with the same recursion-depth error. Stated the other way round, `Nat.plusR 0 k = k`, the hypothesis would be a well-behaved rule and the one-liner would work. State equations with the side you want to eliminate on the left.

> **Dudley requests a longer lunch**
>
> “What if I raise the recursion limit?”
>
> Take the rule `f x = f (x + 1)`. Apply it once to `f 0`. You have
> `f (0 + 1)`. Even if the arithmetic is tidied up immediately, you have
> `f 1`. Try another step. Will the expression ever lose the `f` at the
> front?
>
> He closes the menu. “We could have dinner here too.”
>
> If you want the one step, ask for `rw [h 0]`. The equation can be
> useful even when it makes a terrible standing instruction.

**Commutativity.** A rule such as `Nat.add_comm : n + m = m + n` matches its own output. `simp` detects such permutation rules and applies them only when the result is smaller in a fixed term ordering, so it terminates, but the sorted form it reaches may not be the one that closes your goal. `simp [Nat.add_comm]` on `1 + a + b = 1 + b + a` stops at `b + (a + 1) = a + (b + 1)`. For arithmetic, use `omega` or `simp +arith`, which normalize linear expressions properly.

`simp?` runs `simp` and reports the rules it used, as a `simp only` call:

```lean,nocheck
theorem length_append_comm (xs ys : List Nat) :
    (xs ++ ys).length = ys.length + xs.length := by
  simp?
```

```text
Try this:
  [apply] simp only [List.length_append]
```

`simp` does not close this goal: it leaves `xs.length + ys.length = ys.length + xs.length` for `omega`. That makes it a *non-terminal* `simp`, one whose output later tactics depend on, and this is the case where `simp only` earns its verbosity. The default simp set changes from release to release. A terminal `simp` either still closes the goal or visibly fails. A non-terminal one may silently produce a different normal form and break the tactic after it. Pinning the rules with the `simp only […]` that `simp?` printed makes the step reproducible.

## Theorems, names, and finding lemmas

Proofs are declared with `theorem`, for the reason given in [*Propositions, Proofs, and Indexing*](04-evidence.md): a theorem's body is checked once and never unfolded afterward. Only the statement is visible to the rest of the program, so changing a proof cannot break a client.

Library theorem names follow a convention precise enough to guess. A name spells out the statement, left to right, using the names of the functions involved, inside the namespace of the main type:

| Name | Statement |
|---|---|
| `Nat.add_comm` | `n + m = m + n` |
| `Nat.zero_add` | `0 + n = n` |
| `Nat.add_zero` | `n + 0 = n` |
| `List.length_append` | `(as ++ bs).length = as.length + bs.length` |
| `List.reverse_reverse` | `as.reverse.reverse = as` |
| `Nat.lt_succ_of_le` | `n ≤ m → n < m.succ` |

Properties have standard suffixes: `_comm`, `_assoc`, `_cancel`, `_inj`. When a theorem has hypotheses, the conclusion comes first and the hypotheses follow `_of_`, so `lt_succ_of_le` concludes a `<` about a successor from a `≤`. Follow the same scheme for your own lemmas; it is why `BinTree.mirror_count` and `BinTree.mirror_mirror` are named as they are.

To find a lemma: guess the name and let editor completion finish it (`List.length_` followed by the completion key lists every lemma about the length of something); use `exact?` or `rw?` on the goal; use `simp?` to learn which lemmas the simplifier already knows; `#check` a candidate to see its exact statement. The online search engine Loogle finds library theorems by the shape of their statement.

## Limits

Tactic proofs are more brittle than programs. A program depends on the types and behavior of what it calls. A script depends, in addition, on the exact form of intermediate goals, on which lemmas are in the simp set, and on what the automation manages to find in this release. This chapter's listings were checked with Lean 4.36, and `simp_arith` turning from a tactic into an error is a fair sample of what a few releases do. Expect to repair scripts when you upgrade. The habits that reduce the damage are the ones already mentioned: name hypotheses you refer to, keep `simp` terminal or pin it with `simp only`, prefer small lemmas with one-line proofs to a long script, and keep the `induction … with` skeleton visible wherever the structure is the point.

Automation fails without telling you whether the statement is false or merely beyond it. When `simp`, `omega` and `grind` have all given up, go back to what you would do with a recursive function that will not typecheck. Read the goal. Do the next step by hand with `unfold`, `rw` or `show`. Check that the induction hypothesis says something about the term in the goal. Very often the discovery is that the statement is too weak for its own induction and needs generalizing, or that it is not true.

### Exercises

Pick a proof you'd like to tinker with. Exercise 7 needs only a
working `simp` call. The first three make a small project together.
If you'd like to see why an induction can need a stronger statement
before you tackle the sums in the next chapter, try exercise 6.

1. Prove `plusR_succ_left (n k : Nat) : Nat.plusR (n + 1) k = Nat.plusR n k + 1` with `induction … with`, showing each step. Then shorten it to one line using `<;>`. Hint: induct on `k`, the argument `plusR` recurses on; this time the hypothesis is oriented the useful way, so `simp [Nat.plusR, ih]` works.
2. `plusR_zero_left` in this chapter is stated as `k = Nat.plusR 0 k`. State it the other way round and prove it with `induction k <;> simp_all [Nat.plusR]`. Explain, in terms of rewrite rules, why this version goes through and the original looped.
3. Prove `plusR_comm (n k : Nat) : Nat.plusR n k = Nat.plusR k n`. Hint: induction on `k`; the base case is one of the two lemmas above and the step needs the other.
4. Define your own list type and append, and prove append associative and that `nil` is a right identity:

   ```lean
   inductive MyList (α : Type) where
     | nil : MyList α
     | cons : α → MyList α → MyList α

   def MyList.append : MyList α → MyList α → MyList α
     | .nil, ys => ys
     | .cons x xs, ys => .cons x (xs.append ys)
   ```

   Hint: induct on the first list, because `append` recurses on it. No library lemma knows `MyList`, so `simp` needs `MyList.append` and the hypotheses.
5. Define `BinTree.toList`, the in-order list of a tree's elements, and prove `t.mirror.toList = t.toList.reverse`. Hint: after unfolding, `simp` already knows `List.reverse_append`; if your goal is stuck on a different bracketing of `++`, look at which way `List.append_assoc` is oriented.
6. Prove `half n ≤ n` twice: with `fun_induction`, and with plain `induction n`. Hint for the second: it does not go through as stated. Strengthen the statement to `half n ≤ n ∧ half (n + 1) ≤ n + 1`, prove that by induction, and take the first component.
7. Take any proof from this chapter that uses `simp` and replace the call with the `simp only […]` that `simp?` suggests. Then delete lemmas from the list one at a time to see which goals each was responsible for.

## What to keep

- A tactic script is a compile-time program that constructs a proof term. The kernel checks the term, never the script, and by proof irrelevance nothing depends on which term it was.
- A goal is a typed hole: hypotheses above `⊢`, the type to inhabit below. Names with `✝` are inaccessible; name what you use.
- `intro` writes a `fun`, `exact` supplies a term, `apply` works backward through a function, `constructor` applies a constructor, `cases`/`obtain`/`rcases` pattern-match and refine the context.
- `rfl` proves what holds by computation. Everything else is rewriting: `rw [h]` and `rw [← h]` for single controlled steps, `simp` for rewriting to normal form with the `@[simp]` set.
- `simp [f]` unfolds `f` by its equations; `simp [h]`, `simp [*]`, `simp at h`, `simp_all` bring hypotheses in; `simp only […]` (from `simp?`) pins the rules for non-terminal use. Rules run left to right, so state lemmas with the complicated side on the left.
- `omega` decides linear arithmetic over `Nat` and `Int`, with multiplication, division and `%` by literals only. `decide` evaluates closed decidable propositions. `grind` combines congruence, lemma instantiation and arithmetic, and can fail on true goals. `simp_arith` is gone; write `simp +arith`.
- `induction x with | ctor args ih => …` is a structurally recursive function whose recursive results are the hypotheses. It compiles to the type's recursor. `generalizing y` makes `y` vary across the recursion. `fun_induction f args` follows the recursion of `f` instead of the constructors of a type.
- `t1 <;> t2` runs `t2` on every goal from `t1`. `induction x <;> simp [defs, *]` or `<;> grind [defs]` proves a large fraction of routine lemmas; keep the structured form when the cases are worth reading.
- Library names spell the statement (`List.length_append`), so guess, complete, or ask `exact?`.
