# Programs, Proofs, and Performance

You already know how to make a functional program fast: turn the recursion into a loop with an accumulator, replace the linked list with an array, avoid copying. In most languages each of those steps trades away some of the clarity that made you write the slow version first, and the only thing connecting the two versions afterwards is a test suite.

Lean changes the terms of that trade in two ways. The first is that the slow version does not have to go away. It stays in the file as the specification, the fast version sits next to it, and a theorem states that they are the same function. The compiler can even be told to run the fast one wherever the program mentions the clear one. The second is that arrays in Lean are immutable values with no monad around them, yet a loop that updates one cell at a time runs in place, because the runtime counts references and mutates anything that has exactly one.

Both come with obligations that your current language does not impose. Array indexing wants evidence that the index is in bounds. A loop that counts *up* to the size of an array is not structurally recursive, so Lean wants a reason to believe it terminates. Those reasons are inequalities between natural numbers, and this chapter shows how much of that work the automation now does for you and what to do when it stops. The tactics are the ones from [*Tactics, Induction, and Proofs*](09-tactics.md); the new skill is choosing what to state.

## Tail recursion in Lean

The running example is the one you would pick yourself. Here is a sum over a list, written the obvious way and then with an accumulator:

```lean
def NonTail.sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

def Tail.sumHelper (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => sumHelper (x + acc) xs

def Tail.sum (xs : List Nat) : Nat :=
  Tail.sumHelper 0 xs
```

Inside `def NonTail.sum`, the recursive call can be written `sum`, because a definition's namespace is open in its own body.

Lean's compiler turns a self-recursive tail call into a jump, so `Tail.sumHelper` compiles to a loop and uses constant stack. That guarantee covers only calls from a function to itself. In Lean 4.36 a tail call to a *different* function, including a partner in a `mutual` block, is emitted as an ordinary call and pushes a frame; if you were counting on Scheme's or Erlang's general tail-call guarantee to run a state machine as a ring of mutually recursive functions, fold the states into one function with a state argument instead.

Compiled Lean code runs with a generous stack, so the difference shows up later than you might expect. On the machine that checked these listings, a compiled `NonTail.sum` got through `List.range 30000000` and died on a list twice that long:

```text
Stack overflow detected. Aborting.
```

`Tail.sum` summed 120 million elements without complaint. A mutually recursive `isEven`/`isOdd` pair, each calling the other in tail position, overflowed at a depth of 60 million.

List reversal follows the same pattern, with the usual quadratic-versus-linear bonus:

```lean
def NonTail.reverse : List α → List α
  | [] => []
  | x :: xs => reverse xs ++ [x]

def Tail.reverseHelper (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => reverseHelper (x :: acc) xs

def Tail.reverse (xs : List α) : List α :=
  Tail.reverseHelper [] xs
```

Nothing here is new to you except one consequence for later: all four recursive functions are structurally recursive on the list, so Lean accepts them without comment, and they unfold by `rfl` and `simp` in proofs. Accumulator-passing over an inductive type costs nothing in provability. The trouble starts with arrays, where the loop variable grows.

Functions with two recursive calls, such as mirroring a binary tree, do not become tail recursive by adding an accumulator. The continuation-passing and defunctionalization techniques you know from elsewhere work in Lean too, with the extra job of convincing the termination checker; since the recursion depth of a balanced tree is logarithmic, it is rarely worth it.

### Exercises

- Write tail-recursive versions of `NonTail.length` and `NonTail.factorial` below. Keep them; a later exercise proves them correct.
- Write a tail-recursive `Tail.filter` that runs in linear time. You will need to reverse the accumulator at the end; use `Tail.reverse`.

```lean
def NonTail.length : List α → Nat
  | [] => 0
  | _ :: xs => length xs + 1

def NonTail.factorial : Nat → Nat
  | 0 => 1
  | n + 1 => factorial n * (n + 1)

def NonTail.filter (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: filter p xs else filter p xs
```

## Proving the fast version equal to the clear one

A property test would compare `NonTail.sum` and `Tail.sum` on a few hundred random lists. A theorem compares them on all lists, and it is checked every time the file compiles. The statement is an equation between two functions:

```lean,nocheck
theorem sum_eq : NonTail.sum = Tail.sum := by
  funext xs
  …
```

The two functions are not definitionally equal, so `rfl` is no use. They are *extensionally* equal: they agree on every argument. In Lean, function extensionality is a theorem (it follows from quotient types), and the `funext` tactic applies it, replacing a goal `f = g` by `f xs = g xs` for a fresh `xs`:

```text
xs : List Nat
⊢ NonTail.sum xs = Tail.sum xs
```

Haskell programmers do this step in their heads when they reason equationally. Here it is explicit, and it is available because Lean functions are pure and total: there is nothing else to a function than its results.

### The direct induction gets stuck

Both functions recurse on the list, so induction on `xs` is the natural move. It fails, and the way it fails is the lesson of this section.

```lean,nocheck
theorem sum_eq_direct (xs : List Nat) : NonTail.sum xs = Tail.sum xs := by
  unfold Tail.sum
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp [NonTail.sum, Tail.sumHelper]
```

The base case goes through by computation. In the `cons` case, after `simp` has unfolded one step of each function, this is what remains:

```text
error: unsolved goals
case cons
y : Nat
ys : List Nat
ih : NonTail.sum ys = Tail.sumHelper 0 ys
⊢ y + NonTail.sum ys = Tail.sumHelper y ys
```

Read `ih` and the goal side by side. The induction hypothesis describes `Tail.sumHelper` started with accumulator `0`. The goal asks about `Tail.sumHelper` started with accumulator `y`, because one step of the loop has already moved `y` into it. The hypothesis is about a state the loop never returns to. No amount of rewriting will connect them, since the statement being proved says nothing about any accumulator but zero.

Every accumulator-passing function produces this dead end, and you will recognize it quickly: an induction hypothesis that mentions the initial value of some argument, and a goal that mentions a later one.

### Generalize over the accumulator

The cure is to prove more. State what the helper computes for *every* starting accumulator, and the theorem about `0` falls out as a special case. For `sumHelper`, an accumulator of `n` ends up added to the sum of the list:

```lean
theorem sumHelper_eq (xs : List Nat) :
    ∀ n, n + NonTail.sum xs = Tail.sumHelper n xs := by
  induction xs with
  | nil => intro n; rfl
  | cons y ys ih =>
    intro n
    simp [NonTail.sum, Tail.sumHelper]
    rw [← ih]
    omega
```

The placement of `n` matters. Because `∀ n` (ASCII `forall`, typed `\all`) is to the right of the colon, it is part of the statement that `induction xs` works on, and so it is part of the induction hypothesis as well. After `intro n` and the `simp` in the `cons` case, the state is:

```text
case cons
y : Nat
ys : List Nat
ih : ∀ (n : Nat), n + NonTail.sum ys = Tail.sumHelper n ys
n : Nat
⊢ n + (y + NonTail.sum ys) = Tail.sumHelper (y + n) ys
```

Now `ih` is a function from accumulators to equations, and it can be used at `y + n`, the accumulator the goal mentions. `rw [← ih]` rewrites right to left, finds `Tail.sumHelper (y + n) ys` in the goal, and replaces it:

```text
⊢ n + (y + NonTail.sum ys) = y + n + NonTail.sum ys
```

What is left is associativity and commutativity of addition. You could finish with `rw [← Nat.add_assoc, Nat.add_comm y n]`, naming the library lemmas and telling `Nat.add_comm` where to act. `omega` decides linear arithmetic over `Nat` and `Int` and treats `NonTail.sum ys` as an opaque number, which is all this goal needs.

Had `n` been declared to the left of the colon, as `(n : Nat) (xs : List Nat) : n + … = …`, plain `induction xs` would have fixed `n` for the whole proof and reproduced the stuck state, with `ih : n + NonTail.sum ys = Tail.sumHelper n ys` facing a goal about `y + n`. The `generalizing` clause repairs that without restating the theorem: it moves the named variables back under a `∀` before doing the induction.

```lean
theorem sumHelper_eq' (n : Nat) (xs : List Nat) :
    n + NonTail.sum xs = Tail.sumHelper n xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons y ys ih =>
    simp [NonTail.sum, Tail.sumHelper, ← ih]
    omega
```

This is the form you will write most often. The hypothesis `ih` has the same `∀ (n : Nat), …` shape as before, and passing `← ih` to `simp` lets the simplifier instantiate it.

With the helper lemma in hand, the theorem about the two public functions is three lines:

```lean
theorem sum_eq : NonTail.sum = Tail.sum := by
  funext xs
  simp [Tail.sum, ← sumHelper_eq]
```

Unfolding `Tail.sum` exposes `Tail.sumHelper 0 xs`; rewriting backwards with the lemma turns that into `0 + NonTail.sum xs`; `simp` knows `0 + k = k`.

### Functional induction

The proof above does induction on the *data* and then steers the goal until it matches what the *function* does. When a function's recursion does not follow the constructors of its argument so neatly, that steering becomes the bulk of the proof. Lean generates, for every recursive function, an induction principle shaped like the function's own control flow: one case per path through the body, with an induction hypothesis for each recursive call on that path, already instantiated at the arguments the call uses. The `fun_induction` tactic applies it.

```lean
theorem sumHelper_eq'' (n : Nat) (xs : List Nat) :
    n + NonTail.sum xs = Tail.sumHelper n xs := by
  fun_induction Tail.sumHelper with
  | case1 n => rfl
  | case2 n y ys ih =>
    simp [NonTail.sum]
    omega
```

The cases are numbered in the order of the function's arms. In `case2` the goal has already taken the step that `simp [Tail.sumHelper]` took before, and the hypothesis arrives at the right accumulator without any `generalizing`:

```text
case case2
n y : Nat
ys : List Nat
ih : y + n + NonTail.sum ys = Tail.sumHelper (y + n) ys
⊢ n + NonTail.sum (y :: ys) = Tail.sumHelper (y + n) ys
```

Since each case is now "unfold the specification and do arithmetic", one automation call can close them all. `grind`, which you met in the previous chapter, combines congruence reasoning with linear arithmetic and uses the hypotheses in context, so it needs only to be told which definition to unfold:

```lean
example (n : Nat) (xs : List Nat) :
    n + NonTail.sum xs = Tail.sumHelper n xs := by
  fun_induction Tail.sumHelper <;> grind [NonTail.sum]
```

That one-liner is a fair transcript of how you would justify the function to a colleague: look at both arms of the helper.

### The recipe

The proof of every accumulator-passing function follows the same plan, and only its first step needs thought.

1. Find the invariant: an equation saying what the helper returns for an arbitrary accumulator, in terms of the specification. Trying two or three accumulator values on paper usually reveals it.
2. Prove it by induction on the argument the helper recurses on, generalizing the accumulator (or by `fun_induction` on the helper).
3. Instantiate it at the initial accumulator and clean up with `simp`.

For reversal, the helper pushes elements onto the front of `acc`, so whatever was in `acc` at the start ends up *behind* the reversed list:

```lean
theorem reverseHelper_eq (acc xs : List α) :
    Tail.reverseHelper acc xs = NonTail.reverse xs ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons y ys ih => simp [Tail.reverseHelper, NonTail.reverse, ih]

theorem reverse_eq : @NonTail.reverse = @Tail.reverse := by
  funext α xs
  simp [Tail.reverse, reverseHelper_eq]
```

The `cons` case needs `(reverse ys ++ [y]) ++ acc = reverse ys ++ (y :: acc)`, and `simp` already has associativity of `++` and the behavior of `[y] ++ acc` among its lemmas. The `@` in the statement of `reverse_eq` switches off implicit-argument insertion, so the equation is between the two polymorphic functions, and `funext α xs` introduces the type and the list together.

If you get the invariant wrong, say `acc ++ NonTail.reverse xs`, the same proof script stops in the `cons` case at a goal that is visibly false:

```text
⊢ y :: (acc ++ NonTail.reverse ys) = acc ++ (NonTail.reverse ys ++ [y])
```

That is quicker feedback than a failing test, and it points at the same mistake.

### Running the fast one: `@[csimp]`

So far the theorem is documentation that cannot go stale. One attribute turns it into an optimization. A theorem of the form `@f = @g` tagged `@[csimp]` instructs the compiler to replace every use of `f` with `g` in generated code:

```lean
attribute [csimp] sum_eq reverse_eq

set_option trace.Compiler.result true in
def total (xs : List Nat) : Nat :=
  NonTail.sum xs
```

The trace shows what the compiler produced for `total`. The source says `NonTail.sum`; the code calls `Tail.sum`:

```text
[Compiler.result] size: 1
    def total @&xs : tobj :=
      let _x.1 := Tail.sum xs;
      return _x.1
```

This is the payoff of the whole exercise. Proofs, documentation and other definitions talk about `NonTail.sum`, whose two equations are the easiest thing in the world to reason with. Executables run `Tail.sumHelper`. The kernel has checked that nobody can tell the difference. Lean's own library is built this way: `List.map`, `List.append`, `List.filter` and many others have a structurally recursive definition for proofs and a `csimp`-registered tail-recursive or array-based implementation for execution.

You could have written `attribute [csimp]` as `@[csimp] theorem sum_eq …` at the point of definition; the attribute form is convenient when the theorem already exists. GHC's `RULES` pragmas have the same purpose, with the difference that GHC takes the rewrite on trust and Lean demands the proof first.

### Exercises

- Prove `Nat.add_assoc` and `Nat.add_comm` for yourself by induction (under primed names), without `omega` or `grind`. The second needs a helper lemma about `0 + n` and one about `(n + 1) + m`; discovering them is the exercise.
- State and prove the invariant for your `Tail.length`, then prove `@NonTail.length = @Tail.length`.
- Do the same for `factorial`. The invariant involves multiplication, which `omega` does not handle; `Nat.mul_assoc`, `Nat.mul_comm` and `grind` do.
- Prove your `Tail.filter` equal to `NonTail.filter`, register it with `@[csimp]`, and inspect the compiler trace of a function that calls `NonTail.filter`.

## Arrays and termination

`Array α` is Lean's default sequence, in the role of Rust's `Vec`, Scala's `ArrayBuffer`, or `Data.Vector` in Haskell: a contiguous, growable block with constant-time indexing and amortized constant-time `push`. Literals are written `#[1, 2, 3]`. `List` remains the right choice when you pattern match on the front or share tails; for nearly everything else, Lean code and Lean's own implementation use arrays.

Arrays bring two obligations that lists did not. Reading an element means indexing, and [*Propositions, Proofs, and Indexing*](04-evidence.md) showed that `arr[i]` demands evidence of `i < arr.size`. And a loop over an array counts an index upward, which is not structural recursion on anything.

### Indexing inside a loop

Here is `map` for arrays as an accumulator-passing loop, in a first version that Lean rejects:

```lean,nocheck
def arrayMapHelper (f : α → β) (arr : Array α) (acc : Array β) (i : Nat) : Array β :=
  if i < arr.size then
    arrayMapHelper f arr (acc.push (f arr[i])) (i + 1)
  else acc
```

```text
error: failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  …
i : Nat
⊢ i < arr.size
```

The test `i < arr.size` is right there, but an ordinary `if` evaluates its condition and forgets why it took the branch. The *dependent* `if` keeps the reason. Writing `if h : c then t else e` binds `h : c` in `t` and `h : ¬c` in `e`:

```lean
def arrayMapHelper (f : α → β) (arr : Array α) (acc : Array β) (i : Nat) : Array β :=
  if h : i < arr.size then
    arrayMapHelper f arr (acc.push (f arr[i])) (i + 1)
  else acc

def arrayMap (f : α → β) (arr : Array α) : Array β :=
  arrayMapHelper f arr (Array.mkEmpty arr.size) 0
```

The indexing notation runs a small tactic that searches the local context for the bound, finds `h`, and is satisfied. You never mention `h` again; its job is to be in scope. This is the pattern for every hand-written array loop: one run-time comparison, performed anyway to decide whether to stop, doubles as the proof that makes the access safe, and the compiled access has no bounds check of its own.

The condition of a dependent `if` is a proposition, not a `Bool`. It works because `i < arr.size` is *decidable*: a `Decidable` instance supplies the run-time test, and the proposition is what `h` proves.

### What Lean proved for you

`arrayMapHelper` was accepted with no remark about termination, although its recursive call passes a *larger* `i` and a *longer* `acc`. Lean first tried structural recursion on each argument, failed, and then switched to **well-founded recursion**: it looked for a natural-number expression over the arguments, a *measure*, that gets strictly smaller at every recursive call. Asking with `termination_by?` in place of a termination clause reveals what it found:

```text
Try this:
  [apply] termination_by arr.size - i
```

The distance from the index to the end of the array shrinks, and a `Nat` cannot shrink forever. You can write the measure yourself with `termination_by`, and you can take over the proof that it decreases with `decreasing_by`:

```lean
def arrayMapHelper' (f : α → β) (arr : Array α) (acc : Array β) (i : Nat) : Array β :=
  if h : i < arr.size then
    arrayMapHelper' f arr (acc.push (f arr[i])) (i + 1)
  else acc
termination_by arr.size - i
decreasing_by omega
```

Both clauses come after the body. `termination_by` takes an expression over the function's parameters. `decreasing_by` opens a tactic block with one goal per recursive call, each stating that the measure at the call is less than the measure on entry. Replace `omega` by `skip` and the error shows the goal:

```text
error: unsolved goals
α : Type u_1
β : Type u_2
f : α → β
arr : Array α
acc : Array β
i : Nat
h : i < arr.size
⊢ arr.size - (i + 1) < arr.size - i
```

The hypothesis `h` from the dependent `if` is in the context here too, and the goal is false without it: `Nat` subtraction truncates at zero, so if `i` were already past the end both sides would be `0`. With `h`, it is a fact of linear arithmetic, and `omega` closes it.

When you leave `decreasing_by` out, Lean runs a default tactic, `decreasing_tactic`, which simplifies the goal with the `simp` set and tries a few standard closers, `omega` among them. In Lean 4.36 that is enough for the common shapes: an index climbing toward a fixed bound, a number being halved, a list losing its head, two lists of which one shrinks. So the practical workflow is to write the loop, see whether Lean accepts it, and reach for `termination_by` only when it does not. The next section has a function where it does not.

A search loop has the same shape and is accepted the same way:

```lean
def findHelper (arr : Array α) (p : α → Bool) (i : Nat) : Option (Nat × α) :=
  if h : i < arr.size then
    let x := arr[i]
    if p x then some (i, x) else findHelper arr p (i + 1)
  else none

def Array.find (arr : Array α) (p : α → Bool) : Option (Nat × α) :=
  findHelper arr p 0
```

### What well-founded recursion costs

At run time, nothing. The compiler generates code from the recursive equations as written; the measure and its proof are erased, and the self tail call becomes a loop.

In proofs, there is a price. A structurally recursive function computes inside the kernel, so `rfl` and `decide` can evaluate it. A function defined by well-founded recursion is deliberately kept from unfolding that way, because the term Lean builds underneath is a recursion over a proof of well-foundedness and reducing it is slow and fragile.

```lean
def halve (n : Nat) : Nat :=
  if n < 2 then 0 else 1 + halve (n - 2)

example : halve 6 = 3 := by simp [halve]
```

Here `by rfl` fails with "The left-hand side `halve 6` is not definitionally equal to the right-hand side `3`", and `by decide` fails too. What you get in exchange is the function's defining equation as a theorem, which `simp [halve]`, `unfold halve` and `rw [halve]` apply one step at a time, plus the functional induction principle. For reasoning about programs that is what you want; treat `rfl` on recursive functions as a convenience that only structural recursion offers.

Compare `partial def`, from [*Programs, IO, and Lake*](03-programs.md). It also compiles to the same loop, but the logic sees an opaque constant: no equation, no induction principle, nothing to prove anything with. A termination proof is what keeps a function inside the part of Lean you can reason about.

### `for` loops

The other way to iterate over an array is the `for` loop from [*Monad Transformers and Imperative `do`*](07-transformers.md), run in the `Id` monad when there are no effects:

```lean
def arrayMapFor (f : α → β) (arr : Array α) : Array β := Id.run do
  let mut out := Array.mkEmpty arr.size
  for x in arr do
    out := out.push (f x)
  return out

def findFor (arr : Array α) (p : α → Bool) : Option (Nat × α) := Id.run do
  for h : i in [0:arr.size] do
    if p arr[i] then return some (i, arr[i])
  return none
```

There is no termination question, because `for` iterates a `ForIn` instance that someone has already proved total, and no index at all in the first loop. When you need the index, `for h : i in [0:n]` binds evidence `h` that `i` is in the range, and the indexing tactic knows how to use it when the bound is `arr.size` itself. For another bound `n ≤ arr.size`, extract the inequality with `h.upper : i < n` and let `omega` combine the two.

Which style to choose depends on whether you intend to prove anything. The `for` versions are shorter and compile to equally tight loops. The recursive helpers are plain functions with equations and an induction principle, so a theorem such as `(arrayMap f arr).size = arr.size` is a routine `fun_induction`. Proving the same about `arrayMapFor` means reasoning through the desugared `forIn` and `Id`, which is possible and less pleasant. In real code you would call `Array.map`, `Array.foldl` or `Array.findIdx?` from the library, for which the theorems already exist.

### Exercises

- Write `arrayReverse : Array α → Array α` as a helper recursing on an index, with an explicit `termination_by`. Then write it again with a `for` loop.
- Find the invariant for `arrayMapHelper`: an equation for `(arrayMapHelper f arr acc i).size` in terms of `acc.size`, `arr.size` and `i`, under the assumption `i ≤ arr.size`. Prove it with `fun_induction arrayMapHelper <;> grind`, and derive `(arrayMap f arr).size = arr.size`.
- Give `halve` an explicit `termination_by` and `decreasing_by`. Then delete the `if` test's connection to the recursive call by writing `halve (n - 2)` in both arms and read the error.

## Inequalities

Bounds and termination measures are statements about `<` and `≤` on `Nat`. It helps to see once what those statements are made of, and then to know which tool makes them go away.

### `≤` is an inductive proposition

The comparison operators belong to two type classes, `LE` and `LT`, whose methods return `Prop`, not `Bool`. For `Nat`, the instance of `LE` points at an inductive type:

```lean,nocheck
inductive Nat.le (n : Nat) : Nat → Prop
  | refl : Nat.le n n
  | step : Nat.le n m → Nat.le n (m + 1)
```

This is an indexed family, like those in [*Programming with Dependent Types*](08-dependent.md), living in `Prop`. The parameter `n` is the smaller number and the index is the larger. There are two ways to build evidence: `refl` proves `n ≤ n`, and `step` turns evidence of `n ≤ m` into evidence of `n ≤ m + 1`. A proof of `4 ≤ 7` is therefore a `refl` under three `step`s, a unary encoding of the gap between the two numbers:

```lean
theorem four_le_seven : 4 ≤ 7 :=
  Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))
```

Strict inequality is not a separate type. `n < m` is defined as `n + 1 ≤ m`, so evidence of `4 < 7` is evidence of `5 ≤ 7`:

```lean
theorem four_lt_seven : 4 < 7 :=
  Nat.le.step (Nat.le.step Nat.le.refl)
```

Because evidence of `n ≤ m` is data of an inductive type, you can do induction on it. Here is a library fact proved by hand: weakening the right-hand side by one.

```lean
theorem le_succ_of_le' {n m : Nat} (h : n ≤ m) : n ≤ m + 1 := by
  induction h with
  | refl => exact Nat.le.step Nat.le.refl
  | step _ ih => exact Nat.le.step ih
```

The induction is on the proof `h`, not on a number. In the `refl` case `m` has become `n` and the goal is `n ≤ n + 1`. In the `step` case the goal is `n ≤ m✝.succ + 1` for some anonymous `m✝`, and `ih : n ≤ m✝ + 1` is one `step` short of it. Nobody proves arithmetic this way for a living, but the picture explains several things you will run into: why `cases h` on an inequality hypothesis produces a `refl` goal and a `step` goal, why `Nat.le.refl` and `Nat.lt_irrefl` appear in library proofs, and why a `<` hypothesis sometimes prints as `n + 1 ≤ m` after unfolding.

Proof terms of this kind never exist at run time. A `Nat.le` proof for two numbers a million apart would be a million constructors if it were data, but propositions are erased by the compiler, and the kernel only ever checks the short tactic-generated term that justifies the fact.

### In practice: `omega`

For the inequalities that programs generate, the working tool is `omega`. It is a decision procedure for linear arithmetic over `Nat` and `Int`: equalities, `<` and `≤`, negations and conjunctions of them, addition, subtraction (with `Nat`'s truncation handled correctly), multiplication by a literal, and `/` and `%` by a literal. It collects the relevant hypotheses from the context by itself and either proves the goal or reports a counterexample.

```lean
example (n m k : Nat) (h₁ : n < m) (h₂ : m ≤ k) : 2 * n + 1 < 2 * k := by omega

example (arr : Array α) (i : Nat) (h : i + 1 < arr.size) : i < arr.size := by omega
```

In the second example `omega` knows nothing about arrays. It treats `arr.size` as an unknown natural number, which is all a bounds argument needs. The same holds for `xs.length` or any other term it does not understand.

The boundary is linearity. A product of two variables is outside the fragment, and the failure message says so in its own way, by listing the products as separate unknowns:

```lean,nocheck
example (n m : Nat) (h : n < m) : n * n < m * m := by omega
```

```text
error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  d ≥ 0
  c ≥ 0
  c - d ≥ 0
  b ≥ 0
  a ≥ 0
  a - b ≥ 1
where
 a := ↑m
 b := ↑n
 c := ↑n * ↑n
 d := ↑m * ↑m
```

The other boundary is that `omega` only does arithmetic. If the goal mentions `(arr.swap i j).size` and the hypothesis mentions `arr.size`, those are two unrelated unknowns until something rewrites one into the other. That is `simp`'s job, with library lemmas such as `Array.size_swap` and `Array.size_push`, and the idiom `simp; omega` (normalize, then decide) covers a large share of bounds proofs. `grind` does both jobs in one call and can be handed extra lemmas, at the cost of being slower and less predictable when it fails. For closed facts such as `4 ≤ 7`, `by decide` evaluates the `Decidable` instance.

### Merge sort

Merge sort on lists is the standard example of a function whose termination Lean cannot work out unaided, and it shows the whole workflow at a realistic size. Merging comes first:

```lean
def merge [Ord α] (xs ys : List α) : List α :=
  match xs, ys with
  | [], _ => ys
  | _, [] => xs
  | x :: xs', y :: ys' =>
    match compare x y with
    | .lt | .eq => x :: merge xs' (y :: ys')
    | .gt => y :: merge (x :: xs') ys'
```

Neither argument shrinks on every call, so this is not structural recursion on `xs` or on `ys`. Lean accepts it anyway. The measure it finds, as `termination_by?` reports, is the pair `(xs, ys)` ordered lexicographically: either the first component gets smaller, or it stays the same and the second does.

Splitting deals the elements alternately into two piles, and is structurally recursive:

```lean
def splitList (lst : List α) : List α × List α :=
  match lst with
  | [] => ([], [])
  | x :: xs =>
    let (a, b) := splitList xs
    (x :: b, a)
```

The sort itself is where the automation gives up:

```lean,nocheck
def mergeSort [Ord α] (xs : List α) : List α :=
  if h : xs.length < 2 then
    match xs with
    | [] => []
    | [x] => [x]
  else
    let halves := splitList xs
    merge (mergeSort halves.fst) (mergeSort halves.snd)
termination_by xs.length
```

Notice first what did *not* go wrong. The `match` has no arm for lists of two or more elements, and Lean does not complain about missing cases, because `h : xs.length < 2` is in scope and rules them out. The error is about the recursion:

```text
error: failed to prove termination, possible solutions:
  - Use `have`-expressions to prove the remaining goals
  - Use `termination_by` to specify a different well-founded relation
  - Use `decreasing_by` to specify your own tactic for discharging this kind of goal
…
xs : List α
h : ¬xs.length < 2
halves : List α × List α := splitList xs
⊢ (splitList xs).fst.length < xs.length
```

The message is a precise to-do item. Lean accepts the measure and needs to know that the first half of a split is shorter than the whole; a second goal, not shown, asks the same about `.snd`. No arithmetic can supply that. It is a fact about `splitList`, and it has to be proved as a theorem.

It is also false as stated. `splitList [x]` is `([x], [])`, and `[x]` is not shorter than itself. The halves are strictly shorter only when the input has at least two elements, which is what `h` provides. The comfortable route is to prove the non-strict version for all lists by induction, then derive the strict one for long lists:

```lean
theorem splitList_le (lst : List α) :
    (splitList lst).fst.length ≤ lst.length ∧
    (splitList lst).snd.length ≤ lst.length := by
  induction lst with
  | nil => simp [splitList]
  | cons x xs ih =>
    simp [splitList]
    omega
```

Proving both halves in one conjunction matters, because `splitList` swaps the piles at each step: the bound on the new first pile comes from the hypothesis about the old second one. After `simp [splitList]` in the `cons` case, that swap is visible in the goal:

```text
ih : (splitList xs).fst.length ≤ xs.length ∧ (splitList xs).snd.length ≤ xs.length
⊢ (splitList xs).snd.length ≤ xs.length ∧ (splitList xs).fst.length ≤ xs.length + 1
```

`omega` takes conjunctions apart on both sides and finishes. For the strict version, pattern matching on a list with two leading elements exposes two steps of `splitList`, each pile gains one element while the list gains two, and the non-strict lemma covers the rest:

```lean
theorem splitList_lt (lst : List α) (h : lst.length ≥ 2) :
    (splitList lst).fst.length < lst.length ∧
    (splitList lst).snd.length < lst.length := by
  match lst with
  | x :: y :: xs =>
    have := splitList_le xs
    simp [splitList]
    omega
```

The `match` inside a tactic block needs only the one arm; the shorter lists contradict `h` and Lean discharges them itself. The anonymous `have` puts the lemma, instantiated at `xs`, into the context under the name `this`, where `omega` picks it up.

Now the definition goes through. The same anonymous `have` works inside the program, placed before the recursive calls so that the fact is in scope when the termination goals are generated:

```lean
def mergeSort [Ord α] (xs : List α) : List α :=
  if h : xs.length < 2 then
    match xs with
    | [] => []
    | [x] => [x]
  else
    let halves := splitList xs
    have := splitList_lt xs (by omega)
    merge (mergeSort halves.fst) (mergeSort halves.snd)
termination_by xs.length

#eval mergeSort ["soapstone", "geode", "mica", "limestone"]
#eval mergeSort [5, 3, 22, 15]
```

```text
["geode", "limestone", "mica", "soapstone"]
[3, 5, 15, 22]
```

The argument `(by omega)` turns `h : ¬xs.length < 2` into the `xs.length ≥ 2` that the lemma wants. A `have` in a program costs nothing at run time: it binds a proof, and proofs are erased. If you prefer to keep the body free of proof steps, the alternative is a `decreasing_by` block after `termination_by` that brings in the lemma and calls `omega` for each of the two goals.

The total came to two short lemmas, one `have`, and a measure. Along the way Lean caught a false belief (that splitting always shortens), which is the kind of off-by-one that a termination argument made in your head lets through.

One more example shows the checker earning its keep. Division by repeated subtraction, written naively, is rejected:

```lean,nocheck
def div (n k : Nat) : Nat :=
  if n < k then 0 else 1 + div (n - k) k
```

```text
…
k n : Nat
h✝ : ¬n < k
⊢ n - k < n
```

The goal is unprovable, and rightly so, since with `k = 0` the function loops. Adding the missing precondition as an argument is enough for the default automation, with no clause at all:

```lean
def div (n k : Nat) (ok : k ≠ 0) : Nat :=
  if n < k then 0 else 1 + div (n - k) k ok
```

### Exercises

- Without `omega`, `simp`, `grind` or `decide`, prove `0 < n + 1` and `0 ≤ n` for all `n`, using the constructors of `Nat.le` and induction.
- Prove `n + 1 < k → n < k`, first with `omega`, then by induction on the evidence.
- Find the smallest change to this statement that makes it true, and prove it: `∀ (n k : Nat), n - k + k = n`.
- Replace the `have` in `mergeSort` by a `decreasing_by` block.
- Write `splitAt2`, which splits a list into its first `xs.length / 2` elements and the rest, using `List.take` and `List.drop`. Use it in a second merge sort. The library has `List.length_take` and `List.length_drop` as `simp` lemmas; how much of the termination proof is left for you?

## Bounded numbers

Passing an index and, separately, a proof that it is in bounds gets tedious. `Fin n` packages the two: it is the type of natural numbers below `n`.

```lean,nocheck
structure Fin (n : Nat) where
  val  : Nat
  isLt : val < n
```

`Fin 3` has the inhabitants `0`, `1` and `2`; `Fin 0` has none. Since `isLt` is a proof and proofs are erased, a `Fin n` at run time is the bare `Nat`, and building one with the anonymous constructor `⟨i, h⟩` compiles to nothing. A `Fin n` coerces to `Nat` wherever one is expected.

An array accepts a `Fin arr.size` as an index with no further evidence, because the evidence is inside. That makes `Fin arr.size` the honest return type for a search:

```lean
def findFinHelper (arr : Array α) (p : α → Bool) (i : Nat) : Option (Fin arr.size × α) :=
  if h : i < arr.size then
    let x := arr[i]
    if p x then some (⟨i, h⟩, x) else findFinHelper arr p (i + 1)
  else none

def Array.findFin (arr : Array α) (p : α → Bool) : Option (Fin arr.size × α) :=
  findFinHelper arr p 0

def firstLong (arr : Array String) : String :=
  match arr.findFin (·.length > 3) with
  | some (i, _) => arr[i]
  | none => ""
```

The return type mentions the argument `arr`: this is a dependent function type doing ordinary work. The index that comes back is valid for that array and is not, as far as the type checker is concerned, an index into any other. The earlier `Array.find` returned a `Nat` that the caller would have had to re-check. The library's version of this function is `Array.findFinIdx?`, next to the `Nat`-returning `Array.findIdx?`.

Numeric literals and arithmetic on `Fin` deserve a warning. They are *modular*, and a literal that is too large wraps without complaint:

```lean
#eval (5 : Fin 8)
#eval (45 : Fin 10)
#eval (3 : Fin 8) + 6
```

```text
5
5
1
```

So `Fin n` behaves like the integers mod `n`, which is the right arithmetic for hash buckets and ring buffers and the wrong one for "the next index". To step an index forward, do the arithmetic on `Nat` and re-establish the bound, as `⟨i.val + 1, h⟩` with a real `h`. (The one literal that is rejected is any literal at type `Fin 0`, for which no `OfNat` instance exists.)

Range loops produce evidence in a slightly different package. In `for h : i in [0:n]`, the hypothesis `h` says that `i` is a member of the range, and `h.upper` extracts `i < n`:

```lean
def sumFirst (arr : Array Nat) (n : Nat) (ok : n ≤ arr.size) : Nat := Id.run do
  let mut s := 0
  for h : i in [0:n] do
    have : i < n := h.upper
    s := s + arr[i]
  return s
```

The indexing tactic combines `this : i < n` with `ok : n ≤ arr.size` from the function's parameters. The caller pays for `ok` once, and the loop body has no checks.

### Exercises

- Write `Fin.next? : Fin n → Option (Fin n)`, returning the successor when it is in bounds, so that `(3 : Fin 8).next?` is `some 4` and `(7 : Fin 8).next?` is `none`. Why can you not write `i + 1` and compare?
- Write `Array.maxIdx (arr : Array Nat) (h : 0 < arr.size) : Fin arr.size`, returning the position of a largest element. The precondition makes the function total without an `Option`.

## Insertion sort and in-place mutation

Everything so far in this chapter could be done, with more or less ceremony, in a language with refinement types. This section is about something that belongs to Lean's runtime: a pure function that takes an array and returns an array can overwrite its argument.

### Reference counting and uniqueness

Lean manages memory by reference counting. Each heap object carries a count of the references to it, and the compiled code increments and decrements those counts as values are bound, passed and dropped. In a strict, pure language without mutable cells there is no way to build a cycle, so the usual weakness of reference counting does not arise.

The count is also available as information. When `Array.set`, `Array.swap`, `Array.push` and similar primitives receive an array whose count is exactly one, the caller's reference is the only one in existence, and the caller is handing it over. Nobody can observe the old value afterwards. The primitive therefore writes into the existing memory and returns the same pointer. When the count is higher, it copies first and updates the copy. The pure semantics hold either way; only the cost differs: constant time against linear.

The same trick applies to constructors. When a pattern match takes apart a cell that turns out to be unique and the code then builds a cell of the same size, the compiled code reuses the memory, so a hand-written map over a list nobody else holds can rebuild it in the cells it already occupies.

Where other languages stand, for calibration:

- Rust proves uniqueness statically. `&mut` and ownership are checked by the compiler, and a violation is a compile error. Lean checks dynamically, and a violation is a silent copy.
- Koka uses the same dynamic scheme as Lean and gave it the name "functional but in-place"; its Perceus reference-counting work is a close relative of the Lean compiler's "Counting Immutable Beans" design. Swift's copy-on-write arrays perform the same uniqueness test.
- Clean tracks uniqueness in types, so the guarantee is static, like Rust's, in a pure lazy language.
- Haskell keeps mutation in `ST` or `IO` with mutable vectors, so an in-place algorithm has a different type from its pure specification. OCaml arrays are mutable outright.
- Clojure's transients are an explicit, programmer-managed window of mutability on a persistent structure. Erlang's `array` module is a persistent tree; the language has no in-place array update.

The Lean bargain is that an in-place algorithm and a pure function are the same text. You write the functional specification, you prove things about it as a functional program, and it runs as the imperative algorithm, as long as you keep the array unique. The compiler will not tell you when you fail to. The rest of this section builds a sort that does keep it unique, proves that it terminates, and then shows how to see the difference.

### The inner loop

Insertion sort keeps a sorted prefix and repeatedly inserts the next element into it by swapping it leftward until its left neighbor is not greater. The inner loop takes the array and the position of the element on the move, as a `Fin arr.size`:

```lean
def insertSorted [Ord α] (arr : Array α) (i : Fin arr.size) : Array α :=
  match i with
  | ⟨0, _⟩ => arr
  | ⟨i' + 1, _⟩ =>
    match compare arr[i'] arr[i] with
    | .lt | .eq => arr
    | .gt => insertSorted (arr.swap i' i) ⟨i', by simp; omega⟩
```

Pattern matching on the `Fin` splits it into its `Nat` and its proof, and matching the `Nat` against `i' + 1` gives the left neighbor's position. Four things in the `.gt` arm need evidence, and three of them are found without help: `arr[i']`, `arr[i]`, and the two bounds that `Array.swap` takes as auto-bound arguments, all from the pattern's anonymous proof of `i' + 1 < arr.size`.

The fourth is the new `Fin`. The recursive call passes a *different* array, `arr.swap i' i`, so the index has to be in bounds for that one. Replace the proof by `by skip` and Lean shows the obligation:

```text
i' : Nat
isLt✝ : i' + 1 < arr.size
⊢ i' < (arr.swap i' ↑i ⋯ ⋯).size
```

The `⋯` are elided proofs and `↑i` is `i` coerced to `Nat`. `omega` alone fails here, since it sees two unrelated sizes. `simp` rewrites the goal with the library lemma `Array.size_swap` to `i' < arr.size`, and then `omega` finishes from `isLt✝`. This is the `simp; omega` idiom from the previous section at work; `by grind` also proves it in one step.

Lean accepts the recursion with no termination clause. The `Fin` gets smaller at each call, and `termination_by?` reports the measure as `sizeOf i`.

### The outer loop

The outer loop walks the boundary of the sorted prefix from left to right:

```lean,nocheck
def insertionSortLoop [Ord α] (arr : Array α) (i : Nat) : Array α :=
  if h : i < arr.size then
    insertionSortLoop (insertSorted arr ⟨i, h⟩) (i + 1)
  else arr
termination_by arr.size - i
```

This looks like `arrayMapHelper`, and Lean rejects it:

```text
error: failed to prove termination, possible solutions:
…
arr : Array α
i : Nat
h : i < arr.size
⊢ (insertSorted arr ⟨i, h⟩).size - (i + 1) < arr.size - i
```

In `arrayMapHelper` the bound `arr.size` was the same on both sides of the inequality. Here the array changes between iterations, so the bound is the size of *whatever `insertSorted` returns*, and as far as Lean knows that could be anything. You know it returns an array of the same size. That knowledge has to become a theorem.

The function has four paths (index zero, two comparisons that stop, one that swaps and recurses), so functional induction gives four cases:

```lean
@[simp] theorem insertSorted_size [Ord α] (arr : Array α) (i : Fin arr.size) :
    (insertSorted arr i).size = arr.size := by
  fun_induction insertSorted <;> simp_all
```

The only case with content is the last. Its state, trimmed:

```text
case case4
…
x✝ : compare arr✝[i'✝] arr✝[⟨i'✝.succ, isLt✝⟩] = Ordering.gt
ih1✝ : (insertSorted (arr✝.swap i'✝ ↑⟨i'✝.succ, isLt✝⟩ ⋯ ⋯) ⟨i'✝, ⋯⟩).size = (arr✝.swap i'✝ ↑⟨i'✝.succ, isLt✝⟩ ⋯ ⋯).size
⊢ (match compare arr✝[i'✝] arr✝[⟨i'✝.succ, isLt✝⟩] with
      | Ordering.lt => arr✝
      | Ordering.eq => arr✝
      | Ordering.gt => insertSorted (arr✝.swap i'✝ ↑⟨i'✝.succ, isLt✝⟩ ⋯ ⋯) ⟨i'✝, ⋯⟩).size =
    arr✝.size
```

The hypothesis `x✝` records which arm this path took; the induction hypothesis says the recursive call preserves the size *of the swapped array*; `Array.size_swap` says the swapped array has the size of the original. `simp_all` simplifies the hypotheses and the goal against each other until nothing is left, which here means selecting the `.gt` arm with `x✝`, rewriting with the hypothesis, and applying the library lemma. Notice that the induction hypothesis is about a different array from the one in the goal. A proof by plain `induction` on the index would need `generalizing arr` to get that, for the same reason the accumulator did earlier; `fun_induction` supplies it because it follows the call.

With the theorem tagged `@[simp]`, the default termination tactic can use it, and the loop is accepted. In Lean 4.36 it is accepted even without the `termination_by` line, since the measure `arr.size - i` is among the candidates Lean tries, but stating it documents the argument:

```lean
def insertionSortLoop [Ord α] (arr : Array α) (i : Nat) : Array α :=
  if h : i < arr.size then
    insertionSortLoop (insertSorted arr ⟨i, h⟩) (i + 1)
  else arr
termination_by arr.size - i

def insertionSort [Ord α] (arr : Array α) : Array α :=
  insertionSortLoop arr 0

#eval insertionSort #[3, 1, 7, 4]
#eval insertionSort #["quartz", "marble", "granite", "hematite"]
```

```text
#[1, 3, 4, 7]
#["granite", "hematite", "marble", "quartz"]
```

If you would rather not extend the `simp` set, leave the attribute off and write `decreasing_by simp [insertSorted_size]; omega`, or put `have := insertSorted_size arr ⟨i, h⟩` before the recursive call.

A sensible order of work for a function like this: write it as `partial def` and test it, then remove `partial`, read the goal Lean could not prove, and decide whether it is arithmetic (give it to `omega`), a missing library rewrite (`simp` first), or a fact about one of your own functions (a lemma, as here). Proving that a wrong program terminates is a poor use of an afternoon.

### Observing sharing

Nothing in the logic distinguishes a swap that mutates from a swap that copies, so no theorem can tell you which one your program does. The tool for that is `dbgTraceIfShared`:

```lean
#check @dbgTraceIfShared
```

```text
@dbgTraceIfShared : {α : Type u_1} → String → α → α
```

It returns its second argument unchanged, and as a side effect prints the string to standard error if that argument's reference count is greater than one. Wrap the value at the point where you expect an in-place update. The project in `examples/insertion-sort/` contains the sort from this section with the swap instrumented through a small helper:

```lean,nocheck
def traced (trace : Bool) (arr : Array α) : Array α :=
  if trace then dbgTraceIfShared "array to swap" arr else arr

@[simp] theorem traced_eq (trace : Bool) (arr : Array α) : traced trace arr = arr := by
  unfold traced dbgTraceIfShared
  split <;> rfl

def insertSorted [Ord α] (trace : Bool) (arr : Array α) (i : Fin arr.size) : Array α :=
  match i with
  | ⟨0, _⟩ => arr
  | ⟨i' + 1, _⟩ =>
    match compare arr[i'] arr[i] with
    | .lt | .eq => arr
    | .gt =>
      insertSorted trace ((traced trace arr).swap i' i (by simp; omega) (by simp))
        ⟨i', by simp; omega⟩
```

Logically `traced` is the identity, the `simp` lemma says so, and with it the size theorem and the termination argument go through as before. The bounds for `swap` are now passed explicitly because the automatic search does not look through `traced`.

Two precautions apply when testing. The measurement must be made on a compiled executable: under `#eval`, the same sort printed one `shared RC` message in every experiment made for this chapter, including ones where the compiled program prints none, presumably because the interpreter holds a reference of its own. And the input must not be known at compile time, or the compiler may evaluate the whole call and leave a constant. The example reads lines from standard input, so neither problem arises. It has two entry points that differ in one respect: the second uses the unsorted array again after sorting it.

```lean,nocheck
def mainUnique : IO Unit := do
  let lines ← getLines
  for line in insertionSort true lines do
    IO.println line

def mainShared : IO Unit := do
  let lines ← getLines
  IO.println "--- Sorted lines: ---"
  for line in insertionSort true lines do
    IO.println line
  IO.println "--- Original data: ---"
  for line in lines do
    IO.println line
```

With nine rock names in `test-data`, the first is silent on standard error:

```sh
$ lake build
$ .lake/build/bin/sort --unique < test-data
```

```text
diorite
feldspar
flint
…
```

The second prints one trace line before its output:

```sh
$ .lake/build/bin/sort --shared < test-data
```

```text
shared RC array to swap
--- Sorted lines: ---
diorite
feldspar
…
--- Original data: ---
schist
feldspar
…
```

In `mainShared` the variable `lines` is still needed after the sort, so the sort receives an array with two references. The first swap copies it. The copy belongs to the sort alone, and the remaining nineteen swaps happen in place: one message, one allocation. This is the behavior you would have coded by hand in an imperative language (clone if the caller still wants the original), except that nobody had to decide. Getting it wrong in the other direction, mutating an array the caller still holds, is not possible.

### How to lose the optimization

One copy per sort is harmless. One copy per *swap* turns a quadratic algorithm into a cubic one, and it takes very little to cause it. Suppose that, to avoid proving anything about sizes, you had let the program check at run time what `Array.size_swap` states:

```lean,nocheck
    | .gt =>
      let swapped := (traced trace arr).swap i' i (by simp; omega) (by simp)
      if h : swapped.size = arr.size then
        insertSorted trace swapped ⟨i', by omega⟩
      else arr
```

The dependent `if` yields exactly the hypothesis that the new `Fin` needs, the function type checks, and it sorts correctly. But `arr` is mentioned *after* the swap. While `Array.swap` runs, the old array is still wanted, its count is two, and the swap must copy. This happens on every iteration. The example project has this version in a `Leaky` namespace:

```sh
$ .lake/build/bin/sort --leaky < test-data 2>&1 | grep -c shared
20
```

The input has twenty inversions; twenty swaps, twenty copies. Tracing switched off and the array made large enough to measure, on a reversed array of 2,000 numbers:

```sh
$ .lake/build/bin/sort --bench 2000
```

```text
2000 elements, 1999000 swaps
in place : 4 ms (first 1, last 2000)
copying  : 3170 ms (first 1, last 2000)
```

At 4,000 elements the figures were 15 ms and 25 seconds. The two programs have the same type, the same specification and the same test results.

The repair is to make the swap the last use of the old array. Either prove the fact instead of testing it, which removes the run-time mention altogether, or read what you need before the update (`let n := arr.size` above the swap, and compare with `n`), which the trace confirms restores in-place behavior.

The rule to carry around: **an update is in place only if the updated value is not used again afterwards.** Uses inside proofs do not count, since proofs are erased; `have h : swapped.size = arr.size := by simp [swapped]` is free where the `if` was ruinous. The usual ways to break the rule are small and local, like this one: a debugging check that compares old and new, a "before" value kept for an error message, or the old array captured by a closure that outlives the update. Array literals and other constants are shared by construction, so the first update to one copies it, once. When a loop over an array is slower than it should be, wrap the array in `dbgTraceIfShared` at each update site, build, and run; one message per run is a caller keeping a reference, and one message per iteration is a leak inside the loop.

### Exercises

- Build the example project and reproduce the three outputs. Then fix `Leaky.insertSorted` in each of the two ways described and confirm with `--leaky` that the messages disappear.
- The outer loop in `Leaky` also tests a size at run time instead of using `insertSorted_size`. Does that one copy? How often? Predict, then check with `dbgTraceIfShared`.
- Write an in-place array reversal using `Array.swap` and two indices moving toward each other. Lean needs a measure; give it one. Test for uniqueness in a compiled program.
- Prove that `insertionSortLoop` preserves size, and conclude `(insertionSort arr).size = arr.size`.
- Harder: implement quicksort on arrays with an in-place partition, prove termination, and check with `dbgTraceIfShared` that it never copies.

## What your types compile to

The definitions in Lean's library are written for the logic. `Nat` is declared with `zero` and `succ`; an `Array` is declared as a structure containing a `List`. If the compiler took those declarations literally, nothing in this chapter would be fast. It does not: a set of types has a logical definition for proofs and a separate run-time representation, and the compiler maps one to the other.

For ordinary inductive types, the representation is what you would guess. A constructor application is a heap object with a header (holding the reference count and the constructor tag) followed by one word per field, so `List` is a linked list and each structure is a block of pointers. Three general rules then trim this:

- **Types, propositions and proofs are erased.** They occupy no memory and cost no time. Any computation done in a proof never runs.
- **A structure with one relevant field is that field.** After erasure, if a single-constructor type has exactly one field left, the wrapper disappears. `Subtype`, `Fin`, and any single-field structure of your own are free, so a `newtype` needs no keyword.
- **Constructors without relevant fields are constants.** `none`, `[]`, `true` and the like are immediate values, not allocations, and a type whose constructors all look like that is compiled to a small integer.

You can watch the last two happen:

```lean
structure Meters where
  val : Float

inductive Color where
  | red | green | blue

set_option trace.Compiler.result true in
def Meters.add (a b : Meters) : Meters := ⟨a.val + b.val⟩

set_option trace.Compiler.result true in
def Color.next : Color → Color
  | .red => .green
  | .green => .blue
  | .blue => .red
```

```text
[Compiler.result] size: 1
    def Meters.add a b : Float :=
      let _x.1 := Float.add a b;
      return _x.1
…
[Compiler.result] size: 7
    def Color.next x.1 : UInt8 :=
      cases x.1 : UInt8
      | Color.red =>
        let _x.2 := 1;
        return _x.2
      …
```

`Meters.add` is a function on raw `Float`s; `Color` is a byte.

Beyond the general rules, these types are special-cased:

| Type | Logical definition | At run time |
|---|---|---|
| `Nat` | `zero` and `succ` | A machine word when the value is below 2⁶³ (on a 64-bit platform), stored in place of the pointer; a GMP big integer otherwise |
| `Int` | Two constructors, each holding a `Nat` | The same scheme: small values unboxed, large ones as big integers |
| `UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize` | A structure around a `BitVec` of that width | Machine integers; `USize` is the platform's `size_t` |
| `Int8` … `Int64`, `ISize` | A structure around the unsigned type of the same width | Machine integers |
| `Float` | A structure around an opaque model type | An IEEE 754 double |
| `Char` | A `UInt32` with a proof that it is a Unicode scalar value | A 32-bit integer |
| `Fin n` | A `Nat` with a proof | The `Nat` |
| `BitVec w` | A `Fin (2 ^ w)` | A `Nat`, so arbitrary precision |
| `String` | A structure holding a `ByteArray` and a proof that it is valid UTF-8 | A UTF-8 byte buffer with its length in code points cached |
| `Array α` | A structure holding a `List α` | A contiguous block of elements with size and capacity |

Some consequences for how you write code.

Pattern matching on `Nat` with `0` and `n + 1` is compiled to a zero test and a decrement, and `+`, `*`, `/` and comparisons call arithmetic primitives, so there is no penalty for the unary definition. There is a penalty for defining your *own* unary numbers: a hand-rolled `inductive Pos` really is a chain of heap cells. Wrap a `Nat` in a subtype instead.

A `Nat` never overflows, and for that it pays a tag check on each operation. When you want wrapping machine arithmetic, the `UInt` types give it. Scalars such as `UInt64` and `Float` are passed unboxed between functions and stored unboxed in structure fields, but an `Array Float` holds boxed elements, because arrays are uniform blocks of object pointers. `FloatArray` and `ByteArray` exist for the unboxed case.

The fields and constructors of the special structures are for proofs. `Array.mk` applied to a list, or `arr.toList`, is a linear-time conversion between two different run-time representations, and `String.toByteArray` copies the bytes. In programs, stay with the operations (`push`, `arr[i]`, `foldl`, `String.append` and so on), many of which also update in place under the uniqueness rule of the previous section.

### Exercise

- [*Type Classes*](05-classes.md) defined `Pos` as an inductive type with `one` and `succ`. Redefine it as `def Pos := { n : Nat // n ≠ 0 }` and give it `Add`, `Mul`, `ToString` and `OfNat` instances; the first two need small proofs that sums and products of nonzero numbers are nonzero (`omega` for one, `Nat.mul_ne_zero` for the other). Look at the compiler trace of your addition to see what is left of the subtype.

## When to prove

This chapter proved four kinds of statement: that a fast function equals a clear one, that an index is in bounds, that a loop terminates, and that a helper preserves a size. They have something in common. Each is cheap to *state*, usually one line that you already believed, and each is about the program's own structure, not about the outside world. Statements like these repay proving. The automation is strong exactly there (`omega` for the arithmetic, `simp` for the library facts, `fun_induction` to follow the recursion), the proof is checked on every build, it removes a run-time check or a class of tests, and it costs nothing in the executable.

Other things are better left to other tools, and Lean supplies them without disapproval:

- `partial def` when termination depends on the world (a read loop, a server), or when the argument is deep and nobody will reason about the function anyway. You lose the ability to prove things about it and nothing else.
- `arr[i]!` and `arr[i]?` when a bound holds for reasons that would take a page to formalize, or does not always hold. A checked access costs one comparison.
- Tests, including `#guard` and property-based ones, for behavior whose specification would be as long as the implementation. Full functional correctness of the sort (the output is ordered and is a permutation of the input) is provable and is a real project; termination and size preservation took four lines.
- `sorry` as a placeholder while you find out which lemma you need. It makes the definition compile with a warning, so you can test before investing. It must not stay: a `sorry` in a bounds proof is an unchecked array access in the compiled program.

A workable habit is to let Lean's complaints set the agenda. Write the function you want. If Lean accepts it, move on. If it asks for a bound or a measure, read the goal; most of the time it is a line of arithmetic. If it is a fact about your own code, as with `splitList` and `insertSorted`, you have found a lemma worth having, and it will probably be `@[simp]` and used again.

## What to keep

- Only self-recursive tail calls become loops. Tail calls to other functions, including mutual recursion, use stack in Lean 4.36.
- Keep the clear definition as the specification, prove `@clear = @fast`, and tag the theorem `@[csimp]`: proofs see the clear one, compiled code runs the fast one.
- An accumulator proof needs a statement about *every* accumulator. Put the accumulator under a `∀`, use `induction … generalizing acc`, or use `fun_induction` on the helper.
- `if h : c then … else …` binds evidence of the test in each arm. It is how a loop's exit test becomes the proof for `arr[i]`.
- A function that is not structurally recursive needs a measure. Lean guesses common ones; `termination_by e` states one, `decreasing_by` proves it decreases, and `termination_by?` shows the guess. A `@[simp]` lemma or a `have` before the recursive call feeds the default proof.
- Functions defined by well-founded recursion do not reduce by `rfl` or `decide`. Use `simp [f]`, `unfold`, or `fun_induction`. `partial` functions cannot be reasoned about at all.
- `n ≤ m` on `Nat` is an inductive proposition and `n < m` is `n + 1 ≤ m`. In practice `omega` proves linear facts, with `simp` first when sizes of updated arrays are involved.
- `Fin n` is a `Nat` with a bound, free at run time, and indexes an array of size `n` without further proof. Its literals and arithmetic wrap modulo `n`.
- Arrays are updated in place when their reference count is one. An update is in place only if the old value is never used afterwards at run time; one stray use costs a full copy per update, silently.
- `dbgTraceIfShared` reports sharing, and only a compiled executable gives a true reading.
- Proofs, types, single-field wrappers and field-less constructors cost nothing at run time. `Nat` is a machine word until it overflows into a big integer. Do not use `Array.mk`, `toList` or `String.toByteArray` in code that runs.
