# Type Classes

Two programs. Two complaints about `ToString`. One of them can be
fixed by adding a type annotation. Try to pick it before you read on.

```lean,nocheck
#eval toString []
```

```text
error: typeclass instance problem is stuck
  ToString (List ?m.4)
…
```

```lean,nocheck
#eval toString (fun (n : Nat) => n + 1)
```

```text
error(lean.synthInstanceFailed): failed to synthesize instance of type class
  ToString (Nat → Nat)
…
```

Look inside the parentheses. The little question mark in the first
message is the clue. Lean is waiting to find out what kind of list
this is. The second message gives the entire type. We've met that
problem before, trying to print a function in
[*The Core Language*](02-core.md).

```lean
#eval toString ([] : List Nat)
#eval toString ((fun (n : Nat) => n + 1) 41)
```

```text
"[]"
"42"
```

We gave the list a type and the function an argument. In both cases
Lean could now find instructions for turning the result into a string.
Those instructions are an *instance* of the *type class* `ToString`.

If you've used Haskell classes, Rust traits or Scala's `given` instances,
you'll recognize some of the machinery. OCaml and SML programmers can
think of the module passed to a functor. Elixir and Clojure protocols
give you a similar way to name a set of operations. In Lean the compiler
chooses an instance using types. Sometimes it even uses a value, such as
the very number you wrote in your program.

> **Dudley asks to see the function**
>
> “You’ve printed 42. I asked to see the function.”
>
> Quite right. Try the same repair on `fun (_ : Nat) => 42`. Apply it to
> 41 and you’ll get the very same string. Apply both functions to 0 and
> the resemblance ends.
>
> “I’d settle for a little table.”
>
> Then choose your inputs. Map each `n` in `[0, 41]` to `(n, f n)` and
> print the resulting list. You’ve made a choice about how to display a
> function. Lean can take it from there with the instances for pairs and
> lists.

## Classes Are Structures, Instances Are Values

A class declaration looks like a structure declaration with a different keyword:

```lean
namespace Intro

class Plus (α : Type) where
  plus : α → α → α

instance : Plus Nat where
  plus := Nat.add

#eval Plus.plus 5 3
```

```text
8
```

The method lives in the class's namespace, so its full name is `Plus.plus`. Opening that one name makes it available unqualified:

```lean
open Plus (plus)

#eval plus 5 3
```

```text
8
```

Haskell puts methods in the enclosing module's scope automatically. Lean does not, which is why you will see `export` clauses in library code and why the methods of the standard classes mostly reach you through operators or through root-level functions such as `toString`.

`#print` shows that nothing beyond a structure was declared:

```lean
#print Plus
#check @Plus.plus
```

```text
class Intro.Plus (α : Type) : Type
number of parameters: 1
fields:
  Intro.Plus.plus : α → α → α
constructor:
  Intro.Plus.mk {α : Type} (plus : α → α → α) : Plus α
@plus : {α : Type} → [self : Plus α] → α → α → α
```

`Plus α` is a type in `Type`, with a constructor `Plus.mk` taking one field. The method `Plus.plus` (printed as `plus` now that the name is open) is the field's projection, with one change from an ordinary structure projection: the structure argument is instance-implicit, written `[self : Plus α]`. The `@` prefix on a name, as in [*The Core Language*](02-core.md), turns every implicit argument into an explicit one so that `#check` will display it.

Since an instance is a structure value, any syntax that builds a structure builds an instance. The `where` form is the common one. The anonymous constructor is handy for one-method classes:

```lean
instance : Plus String := ⟨String.append⟩

#check (instPlusNat)

end Intro
```

```text
instPlusNat : Plus Nat
```

The last line shows the name Lean invented for the first, anonymous instance. Generated names follow the pattern `inst` + class + arguments, but the scheme has changed between releases, so write `instance plusNat : Plus Nat where …` when you intend to refer to an instance by name.

## A Running Example: Positive Numbers

Line numbers, non-empty lengths and one-based indices are never zero. A type for them, shaped like `Nat` but with `one` at the bottom:

```lean
inductive Pos : Type where
  | one : Pos
  | succ : Pos → Pos
```

As declared, `Pos` has no literals, no `+`, and no way to print itself. Each of those is a class in the standard library. Addition first:

```lean
def Pos.plus : Pos → Pos → Pos
  | .one, k => .succ k
  | .succ n, k => .succ (n.plus k)

instance : Add Pos where
  add := Pos.plus
```

String interpolation and `IO.println` go through `ToString`. Printing a `Pos` as a chain of constructors helps nobody, so convert to `Nat`:

```lean
def Pos.toNat : Pos → Nat
  | .one => 1
  | .succ n => n.toNat + 1

instance : ToString Pos where
  toString n := toString n.toNat
```

Multiplication uses the `+` that now exists:

```lean
def Pos.mul : Pos → Pos → Pos
  | .one, k => k
  | .succ n, k => n.mul k + k

instance : Mul Pos where
  mul := Pos.mul
```

`#eval` prefers a `Repr` instance and falls back to `ToString`, so results already display:

```lean
def two : Pos := .succ .one

#eval two * two + two
```

```text
6
```

## Literals Are Overloaded by Value

In Haskell a literal `7` means `fromInteger 7`, with `fromInteger :: Num a => Integer -> a`. The conversion is one function for all integers, so a type that has no zero must accept `0` at compile time and fail when the program runs. Rust does not let user types have numeric literals at all.

Lean's class for natural-number literals takes the literal itself as an argument:

```lean,nocheck
class OfNat (α : Type) (_ : Nat) where
  ofNat : α
```

`OfNat α n` says "the literal `n` has a meaning at type `α`", and the method `ofNat` is that meaning. It is a constant, not a function, because the number arrived as an argument to the class. When the elaborator sees `7` where a `Pos` is expected, it looks for an instance of `OfNat Pos 7`, and an instance can exist for some numbers and not for others.

For `Pos`, the numbers that should work are those of the form `n + 1`:

```lean
instance : OfNat Pos (n + 1) where
  ofNat :=
    let rec natPlusOne : Nat → Pos
      | 0 => .one
      | k + 1 => .succ (natPlusOne k)
    natPlusOne n
```

The `n` is an automatically bound implicit argument, as in a function signature. The instance is a family, one member for each `n`, and to use it for the literal `8` Lean must solve `n + 1 =?= 8`. The unifier knows enough about `Nat` literals to answer `n := 7`.

```lean
def eight : Pos := 8

#eval eight + 34
#eval s!"{eight * 5} is positive"
```

```text
42
"40 is positive"
```

Zero has no solution to `n + 1 =?= 0`, so no instance applies:

```lean,nocheck
#eval (0 : Pos)
```

```text
error(lean.synthInstanceFailed): failed to synthesize instance of type class
  OfNat Pos 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Pos
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

This is a compile-time rejection of a particular literal at a particular type, obtained with a class and no special compiler support. A type for which only `0` or `1` makes sense can offer those and nothing else. The library has classes `Zero` and `One` for that case, and instances connect them to `OfNat α 0` and `OfNat α 1` in both directions.

The signature of the method shows how a value-indexed class is called:

```lean
#check (@OfNat.ofNat)
```

```text
@OfNat.ofNat : {α : Type u_1} → (x : Nat) → [self : OfNat α x] → α
```

The literal is an explicit argument that appears in the *type* of the next argument, the instance. A literal `8` in source code elaborates to `OfNat.ofNat 8` with `α` taken from the expected type. If nothing determines `α`, a default instance (described below) settles on `Nat`.

`OfNat` covers natural-number literals only. `-5` is the function `Neg.neg` applied to `5`, and `2.5` goes through a separate class, `OfScientific`.

## Instance-Implicit Arguments

A function that needs a class for one of its type arguments says so with a bracketed argument:

```lean
def List.sumOfContents [Add α] [OfNat α 0] : List α → α
  | [] => 0
  | x :: xs => x + xs.sumOfContents

#eval [1, 2, 3, 4].sumOfContents
#check @List.sumOfContents
```

```text
10
@List.sumOfContents : {α : Type u_1} → [Add α] → [OfNat α 0] → List α → α
```

A Haskell signature would read `(Add a, OfNat a 0) => [a] -> a`, with constraints set apart from arguments. In Lean they are arguments like the others, in sequence with them, and the bracket says how each gets filled in: `(x : T)` is supplied by the caller, `{x : T}` is solved by unification, and `[T]` or `[x : T]` is solved by instance search. The requirement `OfNat α 0` (which could equally be written `Zero α`) asks for exactly one literal, and `Pos` cannot meet it:

```lean,nocheck
#eval [(1 : Pos), 2].sumOfContents
```

```text
error(lean.synthInstanceFailed): failed to synthesize instance of type class
  OfNat Pos 0
…
```

A list of positive numbers has no sum when empty, and the type of `sumOfContents` says as much.

> **Dudley takes attendance**
>
> “I can add two positive numbers. Why should an empty list of them
> prevent me from adding a full one?”
>
> Cover the first arm of `List.sumOfContents` and trace the call on a
> list containing only the positive number 7. Even that call wants to
> add 7 to the sum of the empty tail. What value of `Pos` could play the
> part of zero?
>
> “Start with my seven. Give me the rest of the list and I’ll reduce it
> from there.”
>
> Good. Now you have to guarantee a first element. He’s traded a
> requirement on the element type for a requirement on the shape of the
> input.

Instances can have instance-implicit arguments of their own. A polymorphic point adds componentwise whenever its coordinates add:

```lean
structure PPoint (α : Type) where
  x : α
  y : α
deriving Repr

instance [Add α] : Add (PPoint α) where
  add p q := { x := p.x + q.x, y := p.y + q.y }

#eval ({ x := 1, y := 2 } + { x := 10, y := 20 } : PPoint Pos).x
```

```text
11
```

This is Haskell's `instance Add a => Add (PPoint a)` or Rust's `impl<T: Add> Add for PPoint<T>`. In dictionary terms it is a function from `Add α` to `Add (PPoint α)`, and the instance used above is that function applied to the `Add Pos` instance.

The position of the instance argument in a method's type is deliberate:

```lean
#check @Add.add
```

```text
@Add.add : {α : Type u_1} → [self : Add α] → α → α → α
```

`α` is implicit, found by unification from the explicit arguments or the expected type, and only then does the search for `Add α` run. `OfNat.ofNat` had the literal explicit instead, because an instance cannot be found until the number is known and there is no later argument from which to infer it. When you design a class, the same reasoning tells you which of its parameters callers will have to write down.

### Exercises

1. Replace the inductive `Pos` with a structure that stores the predecessor: `structure Pos where succ :: pred : Nat`. Give it `Add`, `Mul`, `ToString` and `OfNat` instances. Which of the four gets shorter, and what does the `OfNat` instance look like now that no recursion is needed?
2. Define a type that contains only even natural numbers, with `Add`, `Mul` and `ToString` instances. Then write `OfNat` instances for it using recursive instance search: one instance for `0`, and one that produces an instance for `n + 2` from an instance for `n`. Find by experiment the largest literal Lean accepts, and read the error for the first one it rejects.
3. Define an inductive type for a few HTTP methods and a structure for responses with a `ToString` instance. Use a class to associate an `IO` action with each method, and write an `IO` action that runs every method and prints the responses. You will have to decide what the class is indexed by; try making it a *value* of the method type, in the manner of `OfNat`.

## Heterogeneous Operators and Output Parameters

Adding a `Nat` to a `Pos` gives a `Pos`. `Add` cannot say that, because its one type parameter serves for both operands and the result. The class the `+` operator is defined on is more general:

```lean,nocheck
class HAdd (α : Type) (β : Type) (γ : outParam Type) where
  hAdd : α → β → γ
```

`x + y` is notation for `HAdd.hAdd x y`. Every binary operator has such a heterogeneous class (`HMul`, `HSub`, `HAppend`, and so on), and the homogeneous `Add`, `Mul` and friends are connected to them by one library instance each, of the form `instance [Add α] : HAdd α α α`. That is why defining `Add Pos` was enough to make `+` work.

Mixed addition is two more instances:

```lean
def Pos.addNat : Pos → Nat → Pos
  | p, 0 => p
  | p, n + 1 => .succ (p.addNat n)

instance : HAdd Pos Nat Pos where
  hAdd := Pos.addNat

instance : HAdd Nat Pos Pos where
  hAdd n p := p.addNat n

#eval (3 : Pos) + (5 : Nat)
#eval (3 : Nat) + (5 : Pos)
```

```text
8
8
```

### Why the Result Type Is an `outParam`

To see what `outParam` is for, write the class without it:

```lean
namespace Naive

class HPlus (α : Type) (β : Type) (γ : Type) where
  hPlus : α → β → γ

instance : HPlus Nat Pos Pos where
  hPlus n p := p.addNat n

#eval (HPlus.hPlus (3 : Nat) (5 : Pos) : Pos)

end Naive
```

```text
8
```

Now take away the final `: Pos`. If you were doing the search
yourself, you could look at the only instance in sight and fill in the
answer. Before you try it, pick one of our two opening messages.
Will Lean run the search and fail, or will it wait?

```lean,nocheck
#eval toString (Naive.HPlus.hPlus (3 : Nat) (5 : Pos))
```

```text
error: typeclass instance problem is stuck
  Naive.HPlus Nat Pos ?m.6

Note: Lean will not try to resolve this typeclass instance problem because the third type argument to `Naive.HPlus` is a metavariable. This argument must be fully determined before Lean will try to resolve the typeclass.
…
```

A *metavariable*, printed `?m.6`, is a hole the elaborator has yet to fill. By default every class parameter is an input: instance search does not begin until all of them are known, and it never assigns one. The rule keeps search from guessing. Here it also keeps search from finding the only instance there is.

Marking a parameter `outParam` reverses its role. Search starts while that parameter is still unknown, uses the remaining parameters to select an instance, and reads the output off the instance it found:

```lean
class HPlus (α : Type) (β : Type) (γ : outParam Type) where
  hPlus : α → β → γ

instance : HPlus Nat Pos Pos where
  hPlus n p := p.addNat n

instance : HPlus Pos Nat Pos where
  hPlus := Pos.addNat

#eval toString (HPlus.hPlus (3 : Nat) (5 : Pos))
```

```text
"8"
```

Haskell programmers will recognize a functional dependency, `class HPlus a b c | a b -> c`, and Rust programmers an associated type: Rust's own `Add<Rhs>` trait has `type Output`. The difference is that `outParam` is a directive to the search procedure and not a checked property. Nothing stops you from declaring `HPlus Nat Pos Pos` and `HPlus Nat Pos Nat` together, and search will take whichever it tries first. That the inputs determine the output is a promise you make and Lean does not check.

Several classes later in the book rely on out-params. In `GetElem`, below, the collection and index types determine the element type. In `MonadState σ m` the monad determines its state type (see [*Monad Transformers and Imperative `do`*](07-transformers.md)).

### Default Instances

Out-params tell search which parameters it may leave unknown. The opposite problem also arises: sometimes too little is known for search to start at all. Add a homogeneous instance to `HPlus` and partially apply the method:

```lean
instance [Add α] : HPlus α α α where
  hPlus := Add.add

#check HPlus.hPlus (5 : Nat)
```

```text
HPlus.hPlus 5 : ?m.2 → ?m.3
```

The second argument's type is an input, it is unknown, and so search waits. Nothing is wrong yet, but the type is useless, and a definition whose type still contained metavariables at the end would be rejected. An instance marked `@[default_instance]` is one that the elaborator may apply when it would otherwise be stuck, unifying the instance's parameters with the unknowns:

```lean
namespace Defaulted

@[default_instance]
instance [Add α] : HPlus α α α where
  hPlus := Add.add

#check HPlus.hPlus (5 : Nat)

end Defaulted
```

```text
HPlus.hPlus 5 : Nat → Nat
```

Default instances are a last resort. The elaborator first does everything it can with unification and ordinary search, postponing the problems that are stuck, and only when no further progress is possible does it try default instances on what remains. They never override information that is present. They can still surprise you: a default that fires where you did not expect it gives an expression a type you did not intend, and the error appears somewhere else.

The standard library uses them in two places you depend on constantly. The homogeneous instances for the arithmetic operators are defaults, so `fun x => x + 1` has a type without annotations. And the instance `OfNat Nat n` is a default at a lower priority, so a literal with no other constraint is a `Nat`:

```lean
#check fun x => x + 1
```

```text
fun x => x + 1 : Nat → Nat
```

Haskell's `default (Integer, Double)` declaration does this job for numeric classes. Lean's version works for any class and is declared per instance, with an optional priority.

A heterogeneous instance earns its keep on scaling, where the operands differ in kind:

```lean
instance [Mul α] : HMul (PPoint α) α (PPoint α) where
  hMul p z := { x := p.x * z, y := p.y * z }

#eval { x := 2.5, y := 3.7 : PPoint Float } * 2.0
```

```text
{ x := 5.000000, y := 7.400000 }
```

The literal `2.0` does not get its type from this instance, because the right operand's type is an input and search will not guess it. Defaults settle it. The homogeneous default for `*` does not apply, since there is no `Mul (PPoint Float)`; the default instance for decimal literals then makes `2.0` a `Float`, and only at that point does the search for `HMul (PPoint Float) Float γ` run. Write `* 2` and the literal defaults to `Nat`, and the error asks for `HMul (PPoint Float) Nat ?m.1`.

## How Instance Search Works

When the elaborator needs a value of type `C a b`, where `C` is a class, it runs a backward-chaining search:

1. Wait until every parameter of `C` that is not an out-param is free of metavariables. If that never happens, report a stuck problem or fall back on default instances.
2. Collect the instances whose conclusion could match `C a b`: local ones from the context first, then global ones, by priority and then most recently declared first.
3. Try each candidate by unifying its conclusion with the goal. On success, the candidate's own instance-implicit arguments become new goals, solved the same way.
4. If a subgoal fails, backtrack to the next candidate. The first complete solution wins.

Haskell commits to an instance by looking at the instance head alone and never backtracks. Lean's search does backtrack, and it tables solved subgoals so that diamond-shaped class hierarchies do not cause exponential work. Where two candidates both succeed, Lean takes the first and reports no ambiguity.

`#synth` runs the search for a given class application and prints the result. Turning on the trace option shows the steps:

```lean
#synth Add (PPoint (PPoint Pos))

set_option trace.Meta.synthInstance true in
#synth Add (PPoint Pos)
```

```text
instAddPPoint
instAddPPoint
[Meta.synthInstance] ✅️ Add (PPoint Pos)
  [Meta.synthInstance] ✅️ new goal Add (PPoint Pos)
    [Meta.synthInstance.instances] #[@Lean.Grind.AddCommMonoid.toAdd, @Lean.Grind.Semiring.toAdd, @instAddPPoint]
  [Meta.synthInstance.apply] ✅️ apply @instAddPPoint to Add (PPoint Pos)
    [Meta.synthInstance.tryResolve] ✅️ Add (PPoint Pos) ≟ Add (PPoint Pos)
    [Meta.synthInstance] ✅️ new goal Add Pos
      [Meta.synthInstance.instances] #[@Lean.Grind.AddCommMonoid.toAdd, @Lean.Grind.Semiring.toAdd, instAddPos]
  [Meta.synthInstance.apply] ✅️ apply instAddPos to Add Pos
    …
  [Meta.synthInstance] result instAddPPoint
```

Both commands answer `instAddPPoint`, and the trace of the second follows. Each `instances` line lists the candidates for a goal, to be tried from the right. The two `Lean.Grind` entries are library instances that derive `Add` from richer algebraic classes; they come last here and are never reached. `apply @instAddPPoint` succeeds and leaves the subgoal `Add Pos`, which `instAddPos` closes.

> **Dudley opens a smaller envelope**
>
> He reads `Add (PPoint (PPoint Pos))` from the outside in, then from
> the inside out. “We never taught it to add those.”
>
> Start with the outer coordinates. To add the two `x` fields, we need
> addition on `PPoint Pos`. To add *their* `x` fields, we need addition
> on `Pos`. There’s an instance for that.
>
> “Do we start all over for `y`?”
>
> Both coordinates have the same type. The point instance takes one set
> of instructions for adding coordinates and uses it twice. Work back
> out through the envelopes. How many additions of positive numbers will
> one addition of these big points perform?
>
> “Four. I’d been counting envelopes.”

In a term, `inferInstance` is the function that asks for an instance of whatever type is expected. Its definition is the identity on an instance-implicit argument:

```lean
#check @inferInstance

example : Add (PPoint Pos) := inferInstance
```

```text
@inferInstance : {α : Sort u_1} → [i : α] → α
```

### Choosing Among Instances

Think back to our counterfeit sum. This time we'll leave the list
and the function alone. All we're going to change is what counts as
addition. Predict the sum of `[1, 7, 3]` if every `+` chooses the
larger of its arguments.

Because instances are definitions, the tools that control definitions control instances. A `local instance` disappears at the end of the enclosing section or namespace. A `scoped instance` is active only while its namespace is open. `instance (priority := low)` and `(priority := high)` reorder candidates. And any instance-implicit argument can be supplied by hand, by name or with `@`:

```lean
namespace Tropical
scoped instance : Add Nat where
  add := Nat.max
end Tropical

#eval [1, 7, 3].sumOfContents

open Tropical in
#eval [1, 7, 3].sumOfContents

def List.sumWith [inst : Add α] [OfNat α 0] : List α → α
  | [] => 0
  | x :: xs => x + xs.sumWith

#eval [1, 7, 3].sumWith (inst := ⟨Nat.max⟩)
```

```text
11
7
7
```

It's tempting to say that we've changed the meaning of `+` in
`List.sumOfContents`. The definition hasn't moved. Each caller supplied
an `Add Nat` argument, and the second caller had a different one handy.
Try one more call outside `open Tropical in`. You should be back at eleven.

The same list at the same type has two sums, depending on which instance of `Add Nat` the call site sees. The guarantee that every use of a class at the same type will pick the same instance is called *coherence*. Lean lets you give up that guarantee. In return you can try a second instance without wrapping the type. The risk is the one Scala programmers know: a data structure built with one instance and consumed with another. Lean's libraries deal with it by restraint (one global instance per class and type, alternatives scoped or passed explicitly) and, where it matters, by stating lemmas about a specific instance.

### Reading Search Failures

Time to put the trick from the opening to work on less cooperative
examples. Start with the class Lean names. A question mark can be
innocent here, so check which *position* it occupies before deciding
to add an annotation.

`failed to synthesize instance of type class`, followed by a class application with no metavariables in its inputs, means the search ran and found nothing. Read the displayed goal literally: it tells you which type, after all elaboration, the instance was wanted at, and that type is often not the one you had in mind.

```lean,nocheck
#eval eight - 1
```

```text
error(lean.synthInstanceFailed): failed to synthesize instance of type class
  HSub Pos Nat ?m.1
…
```

The `1` became a `Nat` by default, because no `Sub Pos` instance was there to suggest otherwise, and the trailing `?m.1` is the out-param nobody got to assign. When the goal has a compound type such as `ToString (Nat × (Nat → Nat))`, the failure is usually in a subgoal, and the trace shows which.

`typeclass instance problem is stuck` means the search never ran, because an input parameter was unknown. Give Lean the missing type, or pass an instance as a parameter.

```lean,nocheck
def describe := fun x => toString x
```

```text
error: typeclass instance problem is stuck
  ToString ?m.6

Note: Lean will not try to resolve this typeclass instance problem because the type argument to `ToString` is a metavariable. This argument must be fully determined before Lean will try to resolve the typeclass.
…
```

For the function binding `describe x = show x`, Haskell infers `Show a => a -> String`. Lean never infers a class constraint for you. Either `x` gets a type, or you write the `[ToString α]` binder yourself.

The third problem produces no message. Remember the sum that came out as seven? Your program can compile and use an instance you didn’t expect. `#synth`, or hovering over the operator in your editor, shows which one was chosen.

## Indexing Is a Class

The bracket notation from [*Propositions, Proofs, and Indexing*](04-evidence.md) is overloaded through a class with four parameters, two of them outputs:

```lean,nocheck
class GetElem (coll : Type) (idx : Type)
    (elem : outParam Type)
    (valid : outParam (coll → idx → Prop)) where
  getElem : (xs : coll) → (i : idx) → valid xs i → elem
```

The collection and index types select the instance. The instance then determines the element type and a predicate `valid` that says which indices each collection accepts. The method's third argument is a proof of `valid xs i`. A class method that demands evidence is unremarkable in Lean, since a proof is one more argument, and it is what lets a single notation be total for arrays, lists, maps and anything you define. `xs[i]` expands to a call of `getElem` whose proof argument is found by a tactic that tries the hypotheses in scope and some arithmetic.

A list that cannot be empty makes a small test case:

```lean
structure NonEmptyList (α : Type) where
  head : α
  tail : List α
deriving Repr

def idahoSpiders : NonEmptyList String := {
  head := "Banded Garden Spider",
  tail := [
    "Long-legged Sac Spider",
    "Wolf Spider",
    "Hobo Spider",
    "Cat-faced Spider"
  ]
}
```

An index is valid when it is at most the length of the tail. With that as a hypothesis, lookup needs no `Option`:

```lean
abbrev NonEmptyList.inBounds (xs : NonEmptyList α) (i : Nat) : Prop :=
  i ≤ xs.tail.length

def NonEmptyList.get (xs : NonEmptyList α) (i : Nat)
    (ok : xs.inBounds i) : α :=
  match i with
  | 0 => xs.head
  | n + 1 => xs.tail[n]
```

The inner `xs.tail[n]` is itself a bounds-checked access, into a `List`. Its obligation is `n < xs.tail.length`, and the tactic discharges it from `ok`, which in the second arm reads `n + 1 ≤ xs.tail.length`. `inBounds` is an `abbrev` and not a `def` so that the tactic sees through the name to the inequality it knows how to solve.

> **Dudley objects to the last spider**
>
> “You’ve allowed an index equal to the length. I believe we’ve lost an
> animal this way before.”
>
> Draw a head and a tail of length two. Label the whole row 0, 1, 2.
> Under the tail alone write 0, 1. Now put your finger on the last
> spider. Its top label is 2, which equals the length of the *tail*. Its
> bottom label is 1, which is strictly smaller.
>
> “And if the tail is empty?”
>
> The top row still has position 0. The first arm returns the head. You
> never need a bottom label.

The instance hands the pieces to the class:

```lean
instance : GetElem (NonEmptyList α) Nat α NonEmptyList.inBounds where
  getElem := NonEmptyList.get

#eval idahoSpiders[2]
#eval idahoSpiders[9]?
```

```text
"Wolf Spider"
none
```

A literal index is checked at compile time. The `?` form came for free: a library instance derives it from `GetElem` whenever `valid` is decidable, which `≤` on `Nat` is. An out-of-range literal with plain brackets is a compile-time error whose final line states the unproved proposition in your own vocabulary:

```lean,nocheck
#eval idahoSpiders[9]
```

```text
error: failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
⊢ idahoSpiders.inBounds 9
```

Since the index type is an input, a new index type for an old collection is another instance. `Pos` can index a `List`, though it cannot reach element zero:

```lean
instance : GetElem (List α) Pos α (fun xs i => i.toNat < xs.length) where
  getElem xs i _ := xs[i.toNat]

#eval ["a", "b", "c"][(2 : Pos)]
```

```text
"c"
```

The index need not be a number, and `valid` need not exclude anything: an instance `GetElem (PPoint α) Bool α (fun _ _ => True)` could select a coordinate, with every index in bounds.

## The Standard Classes

Use this table as an index. If you're writing a key for a map,
start with the two equalities and ordering. If you want your values
to print nicely, skip to *Display*. You can come back for the others
when a message mentions them.

| Class | Methods and notation | Remarks |
|---|---|---|
| `Add`, `Sub`, `Mul`, `Div`, `Mod`, `Pow`, `Neg` | `+ - * / % ^`, prefix `-` | each binary one has an `H`-prefixed heterogeneous form with an out-param |
| `OfNat α n` | numeric literals | indexed by the literal |
| `BEq` | `==`, `!=` | returns `Bool` |
| `DecidableEq` | `=` in `if`, `decide` | a decision procedure for the proposition `a = b` |
| `Ord` | `compare : α → α → Ordering` | `Ordering` is `lt`, `eq`, `gt` |
| `LT`, `LE` | `<`, `≤` (and `>`, `≥`) | return `Prop` |
| `Hashable` | `hash : α → UInt64` | combine with `mixHash` |
| `ToString` | `toString`, `s!"…"` | for people |
| `Repr` | `repr`, `#eval` output | for programmers; aims at valid Lean syntax |
| `Append`, `HAppend` | `++` | |
| `Inhabited` | `default` | a designated element |
| `GetElem` | `xs[i]` | previous section |
| `Functor` | `<$>`, `Functor.map` | [*Functors, Applicatives, and Monads*](06-monads.md) continues from here |

The bitwise operators `&&&`, `|||`, `^^^`, `<<<`, `>>>` and prefix `~~~` follow the arithmetic pattern, with instances for the fixed-width integer types. Their homogeneous classes are `AndOp`, `OrOp`, `XorOp`, `ShiftLeft`, `ShiftRight` and `Complement`; `And` and `Or` were already taken by the logical connectives.

### Two Equalities

`x == y` is `BEq.beq x y`, a function returning `Bool` that someone wrote or derived. `x = y` is a proposition, a type in `Prop` as in [*Propositions, Proofs, and Indexing*](04-evidence.md), and it can be stated at every type whether or not anything can compute it.

```lean
#check 2 == 3
#check 2 = 3
```

```text
2 == 3 : Bool
2 = 3 : Prop
```

`if` takes a proposition, and it compiles only when instance search finds a `Decidable` instance for that proposition, as [*Propositions, Proofs, and Indexing*](04-evidence.md) described. `Decidable` is a class indexed by a proposition, and `DecidableEq α` abbreviates "`Decidable (a = b)` for all `a b : α`". For types with decidable equality, `if x = y then … else …` works and is idiomatic. For functions it cannot:

```lean,nocheck
#eval if (fun (x : Nat) => 1 + x) = Nat.succ then "yes" else "no"
```

```text
error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Decidable ((fun x => 1 + x) = Nat.succ)
…
```

The proposition is well-formed, and it happens to be provable. What is missing is an algorithm, and the error says so in the language of instances.

`BEq` carries no laws. A `BEq` instance may be any function to `Bool`, and separate classes (`ReflBEq`, `LawfulBEq`) state that it is reflexive or that it agrees with `=`. `DecidableEq` agrees with `=` by construction, and a library instance turns it into a lawful `==`, so prefer it when you have the choice.

### Ordering

`<` and `≤` work the same way as `=`: `LT.lt` and `LE.le` return propositions, and `x < y` is usable in an `if` because an instance such as `Nat.decLt` decides it. `>` and `≥` are notations that flip their arguments. The `≤` is typed `\le`, or spelled `<=`.

`Ord` is the computational class: `compare` returns an `Ordering` in one traversal, and it is what ordered maps such as `Std.TreeMap` take. An `Ord` instance does not by itself give you `<`. If you want the operators, say so:

```lean
structure Version where
  major : Nat
  minor : Nat
deriving BEq, Hashable, Ord, Repr

instance : LT Version := ltOfOrd

#eval compare { major := 4, minor := 36 : Version } { major := 4, minor := 9 }
#eval ({ major := 4, minor := 36 } : Version) < { major := 4, minor := 9 }
```

```text
Ordering.gt
false
```

`ltOfOrd` defines `a < b` as `compare a b = .lt`, an equation between computed values, and the library has a `Decidable` instance for it.

When you define `<` yourself, decidability does not come along, even if you can see how to decide the proposition:

```lean
instance : LT Pos where
  lt x y := x.toNat < y.toNat

instance {x y : Pos} : Decidable (x < y) :=
  inferInstanceAs (Decidable (x.toNat < y.toNat))

#eval (3 : Pos) < 5
```

```text
true
```

Without the second instance the `#eval` fails for want of `Decidable (3 < 5)`. Instance search does not unfold `x < y` to its definition while it looks for a `Decidable` instance, so it never sees the `Nat` comparison underneath. `inferInstanceAs` runs the search at the type you name and lets the elaborator, which does unfold, check that the two types agree.

### Deriving

The `deriving` clause after a declaration asks the compiler to write instances. The derivable classes you will use most are `BEq`, `DecidableEq`, `Hashable`, `Ord`, `Repr` and `Inhabited`. For a type that already exists, including one from another library (Lean has no orphan rule to object), there is a standalone command:

```lean
deriving instance BEq, Hashable for Pos
deriving instance BEq, Hashable for NonEmptyList

#eval (3 : Pos) == 3
#eval hash idahoSpiders == hash idahoSpiders
```

```text
true
true
```

Derived structural instances are for types whose representation is canonical. If two different values of your type should count as equal, write `BEq` and `Hashable` by hand and keep them consistent.

Asking for a class that has no handler, such as `ToString` or `Functor`, is an error: `No deriving handlers have been implemented for class`. Derive handlers are compiler plugins written in Lean, so libraries can add their own.

### Display

`ToString` produces text for users. `Repr` produces a `Format` (a pretty-printer document) meant to read as Lean source, takes a precedence argument so that nested values get parentheses where needed, and is what `#eval` looks for first. Derive `Repr` and write `ToString` by hand when you need it. `Pos` has only a `ToString` so far, which is why its values have been printing as numerals; a derived `Repr` would have shown `Pos.succ (Pos.succ (Pos.one))`.

### Appending

`++` is `HAppend.hAppend`, with `Append` as the homogeneous default, the same arrangement as arithmetic. The heterogeneous form lets a non-empty list absorb an ordinary one and stay non-empty:

```lean
instance : Append (NonEmptyList α) where
  append xs ys := { head := xs.head, tail := xs.tail ++ ys.head :: ys.tail }

instance : HAppend (NonEmptyList α) (List α) (NonEmptyList α) where
  hAppend xs ys := { head := xs.head, tail := xs.tail ++ ys }

#eval (idahoSpiders ++ ["Trapdoor Spider"]).tail.length
```

```text
5
```

### Functors

`Functor` is a class over a type constructor, `f : Type → Type` up to universe levels. The instance is therefore for `NonEmptyList` and not for `NonEmptyList α`:

```lean
#check @Functor.map

instance : Functor NonEmptyList where
  map f xs := { head := f xs.head, tail := f <$> xs.tail }

#eval (· + 1) <$> ({ head := 1, tail := [2, 3] } : NonEmptyList Nat)
```

```text
@Functor.map : {f : Type u_1 → Type u_2} → [self : Functor f] → {α β : Type u_1} → (α → β) → f α → f β
{ head := 2, tail := [3, 4] }
```

Two details differ from Haskell, and [*Functors, Applicatives, and Monads*](06-monads.md) treats both, along with the two universe levels in the type above. The class has a second method, `mapConst` (Haskell's `<$`), with a default definition in terms of `map`; class fields may have defaults, written `field : T := value`. And the functor laws are a second class, `LawfulFunctor f`, whose fields are proofs. `Functor` itself demands none, so an unlawful instance compiles.

> **Dudley recognizes an old friend**
>
> “`map`! At last. Although I seem to remember it had fewer dollar
> signs.”
>
> Write `Functor.map toString` and leave the collection blank. If the
> collection is a `NonEmptyList Nat`, what should the result be? Keep
> the head and tail arrangement. Change the type of every occupant. You
> get a `NonEmptyList String`.
>
> “Then why does the instance say `Functor NonEmptyList`? I was going to
> write `Functor (NonEmptyList Nat)`.”
>
> Leave a space for the element type. The very same space has to take
> `Nat` on the way in and `String` on the way out.

### `Inhabited`

`Inhabited α` supplies one element, `default`, and no promise about which. It is how Lean keeps partial-looking operations total: `xs[i]!` and `partial def` both require the result type to be inhabited, so that there is a value for the logic to assign when the run-time behavior is a panic or a loop. The method takes no arguments, so the instance is selected by the expected type alone, a dispatch on result type that Clojure and Elixir protocols cannot perform.

### Exercises

1. Given `inductive BinTree (α : Type) | leaf | branch (l : BinTree α) (x : α) (r : BinTree α)`, write its `Functor` instance. Then state the identity law for it as an `example` with a concrete tree and prove it by `rfl`.
2. Write an instance `HAppend (List α) (NonEmptyList α) (NonEmptyList α)`. The match on the left list decides where the head comes from. Confirm with `#check` that `["x"] ++ idahoSpiders` is a `NonEmptyList String`. Then `#check [] ++ idahoSpiders`, explain the metavariable in the result, and find the smallest annotation that removes it.
3. Derive `Ord` for `Pos` and compare the result of `compare (2 : Pos) 10` with what `compare` on `toNat` gives. Is the derived order the numeric one? Why?

## Coercions

A coercion is a function the elaborator inserts by itself when a term has one type and its context wants another. Haskell has none, which is why Haskell code is full of `fromIntegral`. Rust's `From` and `Into` must be called, though `Deref` and a few built-in conversions apply silently. Scala's implicit conversions are the closest relative, with the same benefits and the same hazards. Coercions exist in Lean mainly for mathematics, where a natural number is used as an integer and a subgroup as a set without comment, but the standard library uses them in programs too: a `String` is accepted where a `System.FilePath` is wanted.

### `Coe`

Coercions are instances. The basic class is `Coe α β`, with one method `coe : α → β`:

```lean
#check (3 : Pos) + (5 : Nat)

instance : Coe Pos Nat where
  coe x := x.toNat

#eval [1, 2, 3, 4].drop (2 : Pos)
#check [1, 2, 3, 4].drop (2 : Pos)
```

```text
3 + 5 : Pos
[3, 4]
List.drop (Pos.toNat 2) [1, 2, 3, 4] : List Nat
```

Without the instance, the `#eval` is an "Application type mismatch". With it, the elaborator notices that `List.drop` wants a `Nat`, has a `Pos`, finds the coercion, and inserts it. The `#check` output shows that the inserted term is `Pos.toNat 2` and not a call to `Coe.coe`: coercion functions are unfolded as they are inserted, so they cost nothing at run time beyond the conversion and do not clutter later proofs.

Coercions chain. The library coerces `Nat` to `Int` and any `α` to `Option α`, and instance search composes those with yours:

```lean
def oneInt : Int := Pos.one

def deep : Option (Option (Option String)) := "nested"

#print deep
```

```text
def deep : Option (Option (Option String)) :=
some (some (some "nested"))
```

The chaining is why coercion is spread over a family of classes (`Coe`, `CoeTail`, `CoeHead`, `CoeOut` and others) that fix which coercions may appear where in a chain and keep search from looping. Declare your own with `Coe` unless a library's documentation says otherwise.

### When a Coercion Fires

The elaborator tries a coercion in one situation: it has elaborated a term, the term's type and the expected type are both known, and they fail to unify. Three consequences follow.

A coercion is not tried when the failure is a missing instance. Literals go through `OfNat`, so a bare numeral is not coerced:

```lean,nocheck
def deepNat : Option (Option (Option Nat)) := 392
```

```text
error(lean.synthInstanceFailed): failed to synthesize instance of type class
  OfNat (Option (Option (Option Nat))) 392
…
```

Writing `(392 : Nat)` produces a type mismatch in place of the missing instance, and the coercion then applies.

A coercion is not tried by dot notation. `idahoSpiders.length` looks for `NonEmptyList.length`, finds nothing, and stops. No expected type was violated.

And a coercion needs the expected type to be known in time. When it is not, you can ask for one explicitly with the prefix arrow `↑` (typed `\u`), or with a type ascription:

```lean
instance : Coe (NonEmptyList α) (List α) where
  coe xs := xs.head :: xs.tail

#eval (idahoSpiders : List String).length
#eval List.length (α := String) idahoSpiders
```

```text
5
5
```

`List.length idahoSpiders` with no help fails, because the expected type `List ?α` still contains a metavariable when the argument is checked.

### Coercions That Depend on the Value

A `List` becomes a `NonEmptyList` only if it is not empty, which is a fact about the value. `CoeDep α (x : α) β` is to `Coe` what `OfNat` is to `fromInteger`: the term being coerced is a parameter of the class.

```lean
instance : CoeDep (List α) (x :: xs) (NonEmptyList α) where
  coe := { head := x, tail := xs }

def primes : NonEmptyList Nat := [2, 3, 5, 7]

#eval primes.head
```

```text
2
```

The instance exists only for terms of the form `x :: xs`. A list literal unfolds to that form and is accepted; `[]` is rejected, and so is a variable `xs : List Nat`, whose shape is unknown at compile time. In both cases the error is a plain type mismatch.

### Coercing to Types and to Functions

Two further classes cover positions where the expected thing is not a value of a known type.

`CoeSort` applies where a type is expected and something else was written. (A *sort* is a type of types: `Type`, `Prop` and their universe-polymorphic kin.) The standard use is a structure that bundles a carrier type with operations on it:

```lean
structure Monoid where
  Carrier : Type
  neutral : Carrier
  op : Carrier → Carrier → Carrier

def natMulMonoid : Monoid := { Carrier := Nat, neutral := 1, op := (· * ·) }
def natAddMonoid : Monoid := { Carrier := Nat, neutral := 0, op := (· + ·) }
def stringMonoid : Monoid := { Carrier := String, neutral := "", op := (· ++ ·) }

instance : CoeSort Monoid Type where
  coe m := m.Carrier

def foldMap (M : Monoid) (f : α → M) (xs : List α) : M :=
  let rec go (soFar : M) : List α → M
    | [] => soFar
    | y :: ys => go (M.op soFar (f y)) ys
  go M.neutral xs

#eval foldMap natMulMonoid (· + 1) [1, 2, 3]
#eval foldMap stringMonoid toString [1, 2, 3]
```

```text
24
"123"
```

In `f : α → M` and `soFar : M`, the value `M` stands where a type must be, and the coercion turns it into `M.Carrier`. OCaml and SML readers will see a first-class module with an abstract type member, and a function whose result type depends on which module it was given.

> **Dudley finds the other half**
>
> “Map, reduce. I used to make my living at this. Why must I bring a
> monoid to work?”
>
> Keep `[1, 2, 3]` and `(· + 1)`. The mapped numbers are 2, 3 and 4. Now
> try `foldMap natAddMonoid (· + 1) [1, 2, 3]`. Start at zero and add.
> You get 9. The multiplication version started at one and got 24.
>
> “Same input type. Same answer type. Different instructions.”
>
> He writes *monoid* beside the starting value and the operation. Then
> he checks the spelling against the next chapter.
>
> “Oh, good,” he says. “For a moment there I thought I’d been using a
> monad.”

The library has one `CoeSort` instance that every program uses: from `Bool` to `Prop`, sending `b` to `b = true`. It is the coercion that [*Propositions, Proofs, and Indexing*](04-evidence.md) showed letting `if` take a `Bool`.

`CoeFun` applies where a term is in function position and is not a function. Its second parameter is an out-param computing the function type, possibly from the value:

```lean
structure Adder where
  howMuch : Nat

instance : CoeFun Adder (fun _ => Nat → Nat) where
  coe a := (· + a.howMuch)

def add5 : Adder := ⟨5⟩

#eval add5 3
```

```text
8
```

When the function type does depend on the value, you get structures that carry a type and behave as functions on it. A serializer that knows what it serializes:

```lean
structure Serializer where
  Contents : Type
  serialize : Contents → String

def Str : Serializer :=
  { Contents := String, serialize := fun s => "\"" ++ s ++ "\"" }

instance : CoeFun Serializer (fun s => s.Contents → String) where
  coe s := s.serialize

def field (name : String) (S : Serializer) (value : S.Contents) : String :=
  s!"\"{name}\": {S value}"

#eval field "title" Str "Type Classes"
```

```text
"\"title\": \"Type Classes\""
```

`S value` applies a structure to an argument, and the type of `value` is read from the earlier argument `S`.

### What Coercions Cost

A coercion changes the meaning of code that used to compile. Before `Coe Pos Nat` existed, `(3 : Pos) + (5 : Nat)` had type `Pos`, through the `HAdd Pos Nat Pos` instance, and appending a list to `idahoSpiders` gave a `NonEmptyList`. Ask again now that both types coerce:

```lean
#check (3 : Pos) + (5 : Nat)
#check idahoSpiders ++ ["Trapdoor Spider"]
```

```text
Pos.toNat 3 + 5 : Nat
idahoSpiders.head :: idahoSpiders.tail ++ ["Trapdoor Spider"] : List String
```

The elaborator for arithmetic operators looks at all the operand types first and, if coercions can bring them to a common type, inserts them before it ever searches for a heterogeneous instance. The sum is the same number at a different type, and the appended list has quietly stopped being non-empty: the `HAppend (NonEmptyList α) (List α) (NonEmptyList α)` instance defined under *Appending* is no longer consulted. Nothing warned you. If you did the `HAppend` exercise above, your instance has met the same fate.

Error messages also get harder to read, since a failed coercion is reported as the original mismatch, with no record of the conversions that were considered. And a `Coe` instance, unless declared `local` or `scoped`, reaches everything that imports its module. Reserve coercions for conversions that lose nothing and surprise nobody: an embedding of a smaller type in a larger one, a wrapper to its contents. For anything else, a named function such as `Pos.toNat` costs the reader less.

### Exercise

Write a `CoeDep` instance that coerces a `Nat` of the form `n + 1` to `Pos`. Confirm that `((3 : Nat) : Pos)` elaborates, and explain why `(3 : Pos)` never needed this instance. What happens with `((0 : Nat) : Pos)`, and with a variable `k : Nat`?

## A Structure or a Class?

`Monoid` above is a structure passed explicitly; `Add` is a class found by search. The two are the same kind of object, and `class` versus `structure` is a decision about call sites. You can go either way after the fact: an instance-implicit argument can be given by hand, as `sumWith (inst := …)` showed, and a local `let` or `have` whose type is a class puts a hand-built value within reach of search.

Use a class when a type has one implementation that every caller means, when the argument would otherwise be threaded through many layers, or when notation depends on it. Use an explicit structure when a type has several equally good implementations (`Nat` is a monoid under both `+` and `*`, and `foldMap` asks you to say which), when the implementation is chosen at run time, or when a reader of the call site needs to see the choice. OCaml's habit of passing modules explicitly and Haskell's newtypes such as `Sum` and `Product` are two responses to the second situation. In Lean the explicit argument is usually the simpler one.

A few conveniences shorten work with either:

- `instance : C T := ⟨a, b⟩` builds an instance positionally with the anonymous constructor.
- `export C (method)` inside a namespace re-exports a method name so that users need not open the class.
- `open N in` before a command brings the namespace's names and scoped instances into play for that one command.
- `example : T := e` checks a definition without naming it. `example : C T := inferInstance` is a regression test for an instance, and `#synth C T` is its interactive form.

## What to Keep

- A class is a structure and an instance is a named value of it. `[C α]` is an argument filled in by instance search, placed among the other arguments in a signature.
- Class parameters may be values. `OfNat α n` gives each literal its own instance, so `(0 : Pos)` is a compile-time error. `CoeDep` and `Decidable` are indexed by terms in the same way.
- Operators are notation for heterogeneous classes (`HAdd`, `HMul`, `HAppend`). The result type is an `outParam`: search proceeds without it and the chosen instance fills it in. Nothing checks that the inputs determine the output.
- Search does not start until all input parameters are known. "Stuck" means add a type annotation. "Failed to synthesize" means read the goal and find the missing instance. Lean never infers a class constraint on your behalf.
- `@[default_instance]` instances apply only when elaboration would otherwise be stuck. They are why `2 + 2` is a `Nat`.
- There is no coherence guarantee. Instances can be local, scoped, prioritized, or passed explicitly, and `#synth` tells you which one a goal resolves to.
- `xs[i]` is `GetElem.getElem` with a proof argument. The instance decides what "in bounds" means.
- `==` is a `Bool`-valued function from `BEq`. `=`, `<` and `≤` are propositions, usable in `if` when a `Decidable` instance exists. `Ord.compare` is the computational ordering.
- Laws live in separate classes (`LawfulBEq`, `LawfulFunctor`) whose fields are proofs.
- Coercions are instances of `Coe`, `CoeDep`, `CoeSort` and `CoeFun`, inserted on a type mismatch against a known expected type and unfolded on insertion. They are global and silent, so keep them few.
