# Functors, Applicatives, and Monads

You have threaded an `Option` through a chain of lookups, or a `Result` through
a parser, or state through a tree walk. This chapter does not argue that the
pattern exists. It shows what the pattern is called in Lean, how the classes
are cut, how `do` translates into them, and where Lean's version differs from
the one you know: a thunk in `<*>`, laws that can be stated and proved inside
the language, a class hierarchy built from structure inheritance, and universe
levels in every signature.

Haskell and Scala readers can skim the first section for names. Readers from
OCaml (`let*`), Rust (`?`, `and_then`), Elixir (`with`) or Clojure (`some->`)
have used instances of the pattern without a common interface, and the first
section is the bridge.

## The pattern, in Lean's notation

Four small programs, each with a different thing going on besides the value
being computed.

**Failure.** Indexing a list with `xs[i]?` returns an `Option`. Getting two
elements means checking twice, and the check can be factored into a function
that takes the rest of the program as an argument:

```lean
def andThenO (x : Option α) (f : α → Option β) : Option β :=
  match x with
  | none => none
  | some a => f a

def firstThird (xs : List α) : Option (α × α) :=
  andThenO xs[0]? fun a =>
  andThenO xs[2]? fun c =>
  some (a, c)

#eval firstThird [1, 2, 3]
#eval firstThird [1, 2]
```

```text
some (1, 3)
none
```

A `fun` extends as far to the right as it can, so the chain needs no
parentheses and reads top to bottom. This is `Option::and_then` in Rust and
`Option.bind` in OCaml.

**Failure with a reason.** `Except ε α` is Lean's `Either`/`Result`, with
constructors `Except.error` and `Except.ok`. The same function, with the error
passed along:

```lean
def andThenE (x : Except ε α) (f : α → Except ε β) : Except ε β :=
  match x with
  | .error e => .error e
  | .ok a => f a

def at? (xs : List α) (i : Nat) : Except String α :=
  match xs[i]? with
  | none => .error s!"index {i} out of range (length {xs.length})"
  | some a => .ok a

def firstThirdE (xs : List α) : Except String (α × α) :=
  andThenE (at? xs 0) fun a =>
  andThenE (at? xs 2) fun c =>
  .ok (a, c)

#eval firstThirdE [1, 2]
```

```text
Except.error "index 2 out of range (length 2)"
```

**Logging.** A value paired with a list of things noted along the way. Here
sequencing never stops early; it concatenates the logs.

```lean
structure WithLog (w : Type) (α : Type) where
  log : List w
  val : α
deriving Repr

def andThenL (x : WithLog w α) (f : α → WithLog w β) : WithLog w β :=
  let y := f x.val
  { log := x.log ++ y.log, val := y.val }

def save (entry : w) : WithLog w Unit := { log := [entry], val := () }

def sumAndFindEvens : List Int → WithLog Int Int
  | [] => { log := [], val := 0 }
  | i :: is =>
    andThenL (if i % 2 == 0 then save i else { log := [], val := () }) fun () =>
    andThenL (sumAndFindEvens is) fun sum =>
    { log := [], val := i + sum }

#eval sumAndFindEvens [1, 2, 3, 4]
```

```text
{ log := [2, 4], val := 10 }
```

**State.** A function from a state to a new state and a result. Sequencing
feeds the state that comes out of the first step into the second.

```lean
def State (σ : Type) (α : Type) : Type := σ → σ × α

def andThenS (x : State σ α) (f : α → State σ β) : State σ β :=
  fun s =>
    let (s', a) := x s
    f a s'

def State.get : State σ σ := fun s => (s, s)
def State.set (s : σ) : State σ Unit := fun _ => (s, ())

def tick : State Nat Nat :=
  andThenS State.get fun n =>
  andThenS (State.set (n + 1)) fun () =>
  fun s => (s, n)

#eval tick 5
```

```text
(6, 5)
```

Lean's library has no type called `State`; its own version is `StateM`, a
special case of the transformer `StateT` from
[*Monad Transformers and Imperative `do`*](07-transformers.md). The hand-made
one here keeps the machinery visible.

The four `andThen` functions have one shape, `t α → (α → t β) → t β`, where
`t` is `Option`, `Except ε`, `WithLog w` or `State σ`. Each type also has a
way to wrap a plain value that does nothing else: `some`, `.ok`, an empty log,
an untouched state. A type constructor with those two operations is a monad,
and Lean's class says exactly that:

```lean,nocheck
class Monad (m : Type → Type) where
  pure : α → m α
  bind : m α → (α → m β) → m β
```

This is a simplification of the real declaration, which a later section reads
in full, but instances may be written as if it were the real thing. `Option`
and `Except ε` have library instances. The two home-made types need theirs:

```lean
instance : Monad (WithLog w) where
  pure a := { log := [], val := a }
  bind x f :=
    let y := f x.val
    { log := x.log ++ y.log, val := y.val }

instance : Monad (State σ) where
  pure a := fun s => (s, a)
  bind x f := fun s =>
    let (s', a) := x s
    f a s'
```

`Monad` takes an argument of type `Type → Type`, so the instance for a
two-parameter type fixes the first parameter: `State σ`, `Except ε`. Lean has
higher-kinded types with no ceremony; a type constructor is a function on
types and is passed like any other argument. Rust cannot write this class at
all, which is why `?` is built into the compiler for `Option` and `Result`
(and whatever implements the unstable `Try` trait) instead of being a library
function over all monads.

### Names

| Lean | Meaning | Elsewhere |
|---|---|---|
| `pure` | wrap a value | Haskell `pure`/`return`, Scala `pure` |
| `bind x f`, `x >>= f` | sequence | Scala `flatMap`, Rust `and_then`, OCaml `>>=`/`let*` |
| `f <$> x`, `Functor.map` | map | `fmap`, `map`, OCaml `let+` |
| `x <&> f` | map, arguments flipped | |
| `f <*> x`, `Seq.seq` | apply | Haskell `<*>`, Scala `ap` |
| `x <* y`, `x *> y` | run both, keep left or right result | same in Haskell |
| `f >=> g` | Kleisli composition | same in Haskell |
| `=<<`, `<=<` | the flipped forms | same in Haskell |

There is no function called `return`. The word is a keyword of `do`-notation:
`return e` means "leave the enclosing `do` block now with `pure e`", an early
exit, and the next chapter covers it with the other imperative forms. As the
last statement of a block it coincides with `pure e`, which is why code written
by Haskell programmers in Lean looks right and works. Anywhere else the two
differ, and outside a `do` block the function you want is `pure`.

`pure` and `bind` live in the root namespace, exported from their classes:

```lean
#check @bind
example (xs : List Nat) : Option Nat := xs[0]? >>= fun a => xs[a]?
```

```text
@bind : {m : Type u_1 → Type u_2} → [self : Bind m] → {α β : Type u_1} → m α → (α → m β) → m β
```

Two things in that signature are unexplained so far. The class is `Bind`, not
`Monad`: the hierarchy is cut into one-method pieces. And `m` has type
`Type u_1 → Type u_2`, where the simplified class said `Type → Type`. Both are
dealt with below, the second in the section on universes.

One absence will surprise Haskell and Scala readers: `List` has no `Monad`
instance in Lean's core library, and neither does `Array`. Lists are data, and
nondeterminism by list comprehension is not an idiom here. `Option`, `Except`,
`IO`, `Id`, the transformers, and the elaborator's own monads are where `do` is
used.

## How `do` translates

[*Programs, IO, and Lake*](03-programs.md) used `do` for `IO` and described its
meaning operationally. The notation works for every `Monad` instance, and its
core is four rewriting rules. Write a block as a first statement followed by
the remaining ones, `es`:

| Block | Translation |
|---|---|
| `do e` | `e` |
| `do let x ← e₁; es` | `e₁ >>= fun x => do es` |
| `do e₁; es` | `e₁ >>= fun () => do es` |
| `do let x := e₁; es` | `let x := e₁; do es` |

(`←` is typed `\l` or `<-`, and the subscripts are `\1`, `\2`.) Lean can
confirm each row, because both sides elaborate to the same term and `rfl`
proves equalities that hold by unfolding definitions:

```lean
example [Monad m] (e : m α) : (do e) = e := rfl

example [Monad m] (e₁ : m α) (f : α → m β) :
    (do let x ← e₁; f x) = (e₁ >>= fun x => f x) := rfl

example [Monad m] (e₁ : m Unit) (e₂ : m β) :
    (do e₁; e₂) = (e₁ >>= fun () => e₂) := rfl

example [Monad m] (v : α) (f : α → m β) :
    (do let x := v; f x) = (let x := v; f x) := rfl
```

The third rule has a consequence that Haskell does not share. A statement that
is not the last one must have type `m Unit`, because the continuation matches
on `()`. Dropping a result silently is a type error:

```lean,nocheck
def firstOf (xs : List Nat) : Option Nat := xs[0]?

def bad (xs : List Nat) : Option Nat := do
  firstOf xs
  xs[1]?
```

```text
error: Type mismatch
  firstOf xs
has type
  Option Nat
but is expected to have type
  Option Unit
```

Write `let _ ← firstOf xs` or `discard (firstOf xs)` to say that you meant it.

The pattern on the left of `←` may be any pattern, `let (a, b) ← e` included,
and `let some x ← e | alternative` gives a fallback for a refutable one. A
nested action `(← e)` is a fifth rule in spirit: the action is bound to a fresh
name by a `let … ←` inserted immediately before the statement that contains
it, in left-to-right order when there are several. The lifting stops at the
nearest enclosing `do` and never crosses a binder or a branch: an arrow under
a `fun`, or in one arm of an `if` expression that is an argument and not a
`do` statement, would have to run at a time other than the one its position
suggests, and Lean rejects both.

Here is a function written against the class alone:

```lean
def firstThirdFifth [Monad m] (lookup : List α → Nat → m α) (xs : List α) : m (List α) := do
  let first ← lookup xs 0
  let third ← lookup xs 2
  let fifth ← lookup xs 4
  pure [first, third, fifth]

#eval firstThirdFifth (fun xs i => xs[i]?) [1, 2, 3, 4, 5]
#eval firstThirdFifth at? [1, 2, 3, 4]
#eval firstThirdFifth (m := Id) (fun xs i => xs[i]!) ["a", "b", "c", "d", "e"]
```

```text
some [1, 3, 5]
Except.error "index 4 out of range (length 4)"
["a", "c", "e"]
```

`[Monad m]` is an instance-implicit argument, and `m` itself is bound
automatically as an implicit one. The caller chooses the monad by the lookup
function passed in. The third call uses `Id`, the identity monad: `Id α` is
`α`, `pure` is the identity and `bind` is application. It exists so that code
generic in `m` can be run with no effects, and `Id.run` is the identity
function with a type that states the intent. Because `Id α` unfolds to `α`,
Lean cannot guess `m` from the lookup function's type, hence the named
argument `(m := Id)`.

### A worked example in `State`

The original book's example numbers the nodes of a binary tree in an in-order
traversal. The counter is the state.

```lean
inductive BinTree (α : Type) where
  | leaf : BinTree α
  | branch : BinTree α → α → BinTree α → BinTree α
deriving Repr

def number (t : BinTree α) : BinTree (Nat × α) :=
  let rec helper : BinTree α → State Nat (BinTree (Nat × α))
    | .leaf => pure .leaf
    | .branch left x right => do
      let numberedLeft ← helper left
      let n ← State.get
      State.set (n + 1)
      let numberedRight ← helper right
      pure (.branch numberedLeft (n, x) numberedRight)
  (helper t 0).snd

open BinTree in
#eval number (branch (branch leaf "a" leaf) "b" (branch leaf "c" leaf))
```

```text
BinTree.branch
  (BinTree.branch (BinTree.leaf) (0, "a") (BinTree.leaf))
  (1, "b")
  (BinTree.branch (BinTree.leaf) (2, "c") (BinTree.leaf))
```

`helper t` is a `State Nat …`, which is a function, so it is applied to the
initial counter `0` and the result's second component is kept. With nested
actions and a small combinator the traversal shrinks to its shape:

```lean
def increment : State Nat Nat := do
  let n ← State.get
  State.set (n + 1)
  pure n

def number' (t : BinTree α) : BinTree (Nat × α) :=
  let rec helper : BinTree α → State Nat (BinTree (Nat × α))
    | .leaf => pure .leaf
    | .branch left x right => do
      pure (.branch (← helper left) ((← increment), x) (← helper right))
  (helper t 0).snd
```

The three arrows are lifted in the order written, which is the in-order
traversal.

### Functions generic in the monad

`mapM` is the usual first example. With nested actions it is nearly `map`:

```lean
def mapM' [Monad m] (f : α → m β) : List α → m (List β)
  | [] => pure []
  | x :: xs => do pure ((← f x) :: (← mapM' f xs))

#eval mapM' (fun x => if x > 0 then some (x * 2) else none) [1, 2, 3]
#eval mapM' (fun x => if x > 0 then some (x * 2) else none) [1, 0, 3]
#eval (mapM' (m := State Nat) (fun x => do pure ((← increment), x)) ["a", "b", "c"]) 10
```

```text
some [2, 4, 6]
none
(13, [(10, "a"), (11, "b"), (12, "c")])
```

The library versions are namespaced by collection rather than global:
`List.mapM`, `Array.mapM`, `List.filterM`, `List.foldlM`, `Option.mapM`, used
through dot notation as `xs.mapM f`. `forM` is the exception, a method of a
class `ForM` so that it works on any collection. It takes the collection
first:

```lean
#eval [1, 2, 3].mapM (fun x => if x > 0 then some (x * 2) else none)
#eval [1, 2, 3].forM (fun x => IO.println x)
```

```text
some [2, 4, 6]
1
2
3
```

Haskell's `mapM` versus `traverse` split (monad versus applicative
constraint) has no counterpart in the core library: `mapM` asks for `Monad`,
and there is no `Traversable` class outside Mathlib.

## One evaluator, many effects

The point of a common interface is code written once against it. The
original's demonstration is an arithmetic evaluator that is generic twice
over: in the monad, and in a set of extra operators whose meaning needs that
monad.

```lean
inductive Expr (op : Type) where
  | const : Int → Expr op
  | prim : op → Expr op → Expr op → Expr op

inductive Prim (special : Type) where
  | plus | minus | times
  | other : special → Prim special

def applyPrim [Monad m] (applySpecial : special → Int → Int → m Int) :
    Prim special → Int → Int → m Int
  | .plus, x, y => pure (x + y)
  | .minus, x, y => pure (x - y)
  | .times, x, y => pure (x * y)
  | .other op, x, y => applySpecial op x y

def evaluateM [Monad m] (applySpecial : special → Int → Int → m Int) :
    Expr (Prim special) → m Int
  | .const n => pure n
  | .prim p e₁ e₂ => do
    let v₁ ← evaluateM applySpecial e₁
    let v₂ ← evaluateM applySpecial e₂
    applyPrim applySpecial p v₁ v₂
```

Addition, subtraction and multiplication are total and need nothing from `m`
but `pure`. Everything interesting arrives through `special` and its
interpreter.

**Division that can fail.** One special operator, two interpreters, and the
choice between `Option` and `Except` is made at the call site:

```lean
inductive CanFail where
  | div

def divOption : CanFail → Int → Int → Option Int
  | .div, x, y => if y == 0 then none else pure (x / y)

def divExcept : CanFail → Int → Int → Except String Int
  | .div, x, y =>
    if y == 0 then throw s!"Tried to divide {x} by zero" else pure (x / y)

open Expr Prim in
def fourteenOverZero : Expr (Prim CanFail) :=
  prim (other .div) (prim plus (const 6) (const 8)) (prim minus (const 5) (const 5))

#eval evaluateM divOption fourteenOverZero
#eval evaluateM divExcept fourteenOverZero
```

```text
none
Except.error "Tried to divide 14 by zero"
```

`throw` is not `Except`-specific. It is a method of the class `MonadExcept`,
which the next chapter treats properly; for `Except ε` it is `Except.error`.

**No effects.** If there are no special operators, `special` is the empty type
`Empty`, the interpreter has no cases to handle, and the evaluator runs in
`Id`:

```lean
def applyEmpty [Monad m] (op : Empty) (_ : Int) (_ : Int) : m Int :=
  nomatch op

open Expr Prim in
#eval evaluateM (m := Id) applyEmpty (prim plus (const 5) (const (-14)))
```

```text
-9
```

`nomatch op` is a `match` with zero arms, accepted because `Empty` has zero
constructors.

**An environment.** A reader monad is a function from some configuration. The
special operators are names, looked up in a table supplied when the evaluator
is run:

```lean
def Reader (ρ : Type) (α : Type) : Type := ρ → α

def Reader.ask : Reader ρ ρ := fun env => env

instance : Monad (Reader ρ) where
  pure a := fun _ => a
  bind x f := fun env => f (x env) env

abbrev Env : Type := List (String × (Int → Int → Int))

def applyNamed (op : String) (x y : Int) : Reader Env Int := do
  match (← Reader.ask).lookup op with
  | none => pure 0
  | some f => pure (f x y)

open Expr Prim in
#eval evaluateM applyNamed
  (prim (other "max") (prim plus (const 5) (const 4)) (prim times (const 3) (const 2)))
  [("max", max), ("mod", (· % ·))]
```

```text
9
```

The evaluator's result is a function awaiting the environment, and the last
line of the `#eval` supplies it. The library's `ReaderT` and its `read` play
these roles in real code.

**Nondeterminism.** With no `Monad List`, the original defines a lazy stream of
results. Lean is strict, so laziness is spelled out as a function from `Unit`:

```lean
inductive Many (α : Type) where
  | none : Many α
  | more : α → (Unit → Many α) → Many α

def Many.one (x : α) : Many α := .more x fun () => .none

def Many.union : Many α → Many α → Many α
  | .none, ys => ys
  | .more x xs, ys => .more x fun () => (xs ()).union ys

def Many.fromList : List α → Many α
  | [] => .none
  | x :: xs => .more x fun () => fromList xs

def Many.takeAll : Many α → List α
  | .none => []
  | .more x xs => x :: (xs ()).takeAll

def Many.bind : Many α → (α → Many β) → Many β
  | .none, _ => .none
  | .more x xs, f => (f x).union ((xs ()).bind f)

instance : Monad Many where
  pure := Many.one
  bind := Many.bind
```

A `choose` operator returns either operand, and division by zero is a dead
end instead of an error:

```lean
inductive NeedsSearch where
  | div | choose

def applySearch : NeedsSearch → Int → Int → Many Int
  | .choose, x, y => Many.fromList [x, y]
  | .div, x, y => if y == 0 then .none else pure (x / y)

open Expr Prim in
#eval (evaluateM applySearch
  (prim (other .div) (const 90)
    (prim (other .choose) (const 0) (prim (other .choose) (const 2) (const 5))))).takeAll
```

```text
[45, 18]
```

**Tracing.** A special operator can wrap an ordinary one and record its
operands on the way through:

```lean
inductive ToTrace (α : Type) where
  | trace : α → ToTrace α

def applyTraced : ToTrace (Prim Empty) → Int → Int → WithLog (Int × Int) Int
  | .trace p, x, y => do
    save (x, y)
    applyPrim applyEmpty p x y

open Expr Prim ToTrace in
#eval evaluateM applyTraced
  (prim (other (trace times))
    (prim (other (trace plus)) (const 1) (const 2))
    (prim (other (trace minus)) (const 3) (const 4)))
```

```text
{ log := [(1, 2), (3, 4), (3, -1)], val := -3 }
```

Five behaviors, and `evaluateM` was not edited once. The effect is a parameter,
in two halves: a type constructor with its instance, and an interpreter for
the operations that need it. Haskell and Scala readers will recognize a tagless-final interpreter with the
dictionary passed by hand. Lean code in the wild uses that style heavily, with
classes such as `MonadState` in place of the `applySpecial` argument.

## `IO` is one of these

`IO` has a `Monad` instance like the others, and it is not primitive.
`#print` peels it:

```lean
#print IO
#print EIO
#print EST
#print EST.Out
```

```text
@[reducible] def IO : Type → Type :=
EIO IO.Error
def EIO : Type → Type → Type :=
fun ε α => EST ε IO.RealWorld α
def EST : Type → Type → Type → Type :=
fun ε σ α => Void σ → EST.Out ε σ α
inductive EST.Out : Type → Type → Type → Type
number of parameters: 3
constructors:
EST.Out.ok : {ε σ α : Type} → α → Void σ → EST.Out ε σ α
EST.Out.error : {ε σ α : Type} → ε → Void σ → EST.Out ε σ α
```

Read from the bottom. An `EST ε σ α` is a function that takes a token of type
`Void σ` and returns either `ok` with a value and a token, or `error` with an
exception and a token: `State` and `Except` fused. `EIO ε` fixes the state index
to `IO.RealWorld`, and `IO` fixes the exception type to `IO.Error`. There is
also `BaseIO`, the same thing with no `error` case, for actions that cannot
throw.

The token is the entire trick. `Void σ` is an opaque type with no operations:
a program cannot make one, copy one usefully, or look inside. `main` receives
the only one from the run-time system, each primitive consumes it and hands
back its successor, and the data dependency this creates forces the
primitives to run in order, once each. Nothing is stored in the token and the
compiler erases it. GHC gives the same account of its `IO` (`State#
RealWorld`).

Treat all of this as an implementation detail. The definitions have changed
between Lean releases (earlier versions built `EIO` on `EStateM`, a general
state-and-exception monad that is still in the library), and nothing in your
programs should mention `EST.Out` or `Void`. What survives every revision is the
interface: `IO` is a monad with state you cannot see and exceptions of type
`IO.Error`.

### Exceptions

`IO.Error` is an inductive type with a constructor per class of operating
system failure (`noFileOrDirectory`, `permissionDenied`, and so on), each
carrying details, and one catch-all for your own use: `IO.userError : String →
IO.Error`. `throw` raises, and `try … catch … finally` is `do` syntax over the
`MonadExcept` method `tryCatch`:

```lean
def parseAge (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw (IO.userError s!"not a number: {s}")

def report (s : String) : IO Unit := do
  try
    let n ← parseAge s
    IO.println s!"age {n}"
  catch e =>
    IO.eprintln s!"recovered: {e}"
  finally
    IO.println "done"

#eval report "42"
#eval report "forty-two"
```

```text
age 42
done
recovered: not a number: forty-two
done
```

The handler can match on constructors, `catch | .noFileOrDirectory f .. =>
…`, and rethrow what it does not handle. An uncaught error in `main` prints
the message to standard error and exits with code 1. Because the exception
type is part of `EIO`'s type, a function of type `EIO Empty α` provably throws
nothing, and `EIO.toBaseIO : EIO ε α → BaseIO (Except ε α)` converts an action
that may throw into one that returns the outcome as data.

Rust and OCaml readers should note that errors in `IO` are not in each
function's result type and there is no `?` at each call; the monad carries
them. For the `Result` style use `Except ε` or the transformer `ExceptT ε IO`,
where the same `throw` and `try` work.

### Exercises

1. Write `mapM'` using `>>=` and no `do`, then prove with `rfl` that the cons
   case of your version equals the `do` version applied to the same
   arguments. If `rfl` fails, find which of the four rules you applied
   differently.
2. Define `BinTree.mapM [Monad m] : (α → m β) → BinTree α → m (BinTree β)` that
   visits the left subtree, the node, then the right subtree, and re-implement
   `number` with it and `increment`. Then change the visiting order and
   observe the numbering change.
3. Write an `IO` action that reads a file whose name may not exist, catching
   only `IO.Error.noFileOrDirectory` and returning `none` for it, and letting
   every other error propagate.

## Structures that extend structures

The simplified `Monad` class above hid the fact that Lean's `Monad` is
assembled from smaller classes by inheritance. A class is a structure (see
[*Type Classes*](05-classes.md)), so class inheritance is structure
inheritance, and that is a feature of its own.

```lean
structure MythicalCreature where
  large : Bool
deriving Repr

structure Monster extends MythicalCreature where
  vulnerability : String
deriving Repr

def troll : Monster where
  large := true
  vulnerability := "sunlight"
```

A `Monster` has the fields of a `MythicalCreature` and one more. Structure
instance syntax, with `where` or with braces, lets you write them flat. The
constructor shows how it is done:

```lean
#check Monster.mk
#check @Monster.toMythicalCreature
#eval troll.toMythicalCreature
```

```text
Monster.mk (toMythicalCreature : MythicalCreature) (vulnerability : String) : Monster
Monster.toMythicalCreature : Monster → MythicalCreature
{ large := true }
```

Inheritance is composition. A `Monster` contains a `MythicalCreature` in a
field named `toMythicalCreature`, and the projection of that field is the
"upcast". It is not a cast in the object-oriented sense. Nothing remembers
that the creature came from a monster; the other fields are gone, and there is
no downcast. Scala readers: this is a case class holding another case class,
with sugar, and not `extends` on a trait.

Three pieces of sugar make the nesting invisible most of the time, and one
place exposes it:

- Field access sees through parents. `troll.large` works, and elaborates to
  `troll.toMythicalCreature.large`.
- So does dot notation for functions in the parent's namespace. Given `def
  MythicalCreature.small (c : MythicalCreature) : Bool := !c.large`, the call
  `troll.small` inserts the projection.
- Structure instance notation accepts inherited fields by name.
- The anonymous constructor does not flatten: `⟨true, "sunlight"⟩` is a type
  error, and `⟨⟨true⟩, "sunlight"⟩` is what `Monster.mk` wants. So is ordinary
  application: `MythicalCreature.large troll` fails with a mismatch between
  `Monster` and `MythicalCreature`, because no coercion is registered. Only
  the dot inserts the projection.

### Diamonds

A structure can extend several parents, and the parents can share an
ancestor.

```lean
def MythicalCreature.small (c : MythicalCreature) : Bool := !c.large

structure Helper extends MythicalCreature where
  assistance : String
  payment : String
deriving Repr

structure MonstrousAssistant extends Monster, Helper where
deriving Repr

def domesticatedTroll : MonstrousAssistant where
  large := true
  assistance := "heavy labor"
  payment := "toy goats"
  vulnerability := "sunlight"

#check MonstrousAssistant.mk
#print MonstrousAssistant.toHelper
```

```text
MonstrousAssistant.mk (toMonster : Monster) (assistance payment : String) : MonstrousAssistant
@[reducible] def MonstrousAssistant.toHelper : MonstrousAssistant → Helper :=
fun self => { toMythicalCreature := self.toMythicalCreature, assistance := self.assistance, payment := self.payment }
```

There is one `large` field, not two. The first parent, `Monster`, is embedded
whole. The second parent would bring a second copy of `MythicalCreature`, so
instead Lean copies only the fields of `Helper` that are not already present,
and `toHelper` is a function that rebuilds a `Helper` from the pieces. No
choice between two paths to `large` ever arises, because there is one stored
value and both projections read it. Fields with the same name coming from
different parents must have the same type, and are merged.

### Defaults that refer to other fields

A field can have a default value, and a child structure can supply a default
for a field it inherits, computed from its own fields:

```lean
inductive Size where
  | small | medium | large
deriving BEq

structure SizedCreature extends MythicalCreature where
  size : Size
  large := size == Size.large

def huldre : SizedCreature where
  size := .medium

#eval huldre.large
```

```text
false
```

A default is only a default. `{ size := .large, large := false }` is accepted,
and the two fields then disagree. Nothing ties them together unless you add a
field whose type is the proposition that they agree (the technique of the
`Lawful` classes below), or avoid storing the redundant field. This matters
for reading the class hierarchy: the default method bodies in `Monad` are
conveniences an instance may override with anything of the right type.

## The hierarchy as it is

With `extends` readable, here is the family. Universe annotations are omitted
for now.

```lean,nocheck
class Functor (f : Type → Type) where
  map : (α → β) → f α → f β
  mapConst : α → f β → f α := Function.comp map (Function.const _)

class Pure (f : Type → Type) where
  pure : α → f α

class Seq (f : Type → Type) where
  seq : f (α → β) → (Unit → f α) → f β

class SeqLeft (f : Type → Type) where
  seqLeft : f α → (Unit → f β) → f α

class SeqRight (f : Type → Type) where
  seqRight : f α → (Unit → f β) → f β

class Bind (m : Type → Type) where
  bind : m α → (α → m β) → m β

class Applicative (f : Type → Type) extends Functor f, Pure f, Seq f, SeqLeft f, SeqRight f where
  map      := fun x y => Seq.seq (pure x) fun _ => y
  seqLeft  := fun a b => Seq.seq (Functor.map (Function.const _) a) b
  seqRight := fun a b => Seq.seq (Functor.map (Function.const _ id) a) b

class Monad (m : Type → Type) extends Applicative m, Bind m where
  map      f x := bind x (Function.comp pure f)
  seq      f x := bind f fun y => Functor.map y (x ())
  seqLeft  x y := bind x fun a => bind (y ()) (fun _ => pure a)
  seqRight x y := bind x fun _ => y ()
```

Each operator has a class of its own, so that notation such as `>>=` or `<*>`
can be given to a type that supports that operation and nothing else.
`Applicative` and `Monad` add no methods. They bundle parents and supply
defaults for inherited fields, the `SizedCreature` technique.

Trace what an instance must provide. `Monad` has fields `map`, `mapConst`,
`pure`, `seq`, `seqLeft`, `seqRight` and `bind`. Its own defaults cover `map`,
`seq`, `seqLeft` and `seqRight` in terms of `bind` and `pure`; `Functor`'s
default covers `mapConst` in terms of `map`. Two remain, which is why the
instances for `State σ` and `WithLog w` earlier were complete. They received
`<$>`, `<*>`, `<*` and `*>` without asking:

```lean
#eval (· + ·) <$> some 1 <*> some 2
#eval (increment *> increment <* increment) 0
```

```text
some 3
(3, 1)
```

An `Applicative` instance needs `pure` and `seq`, and gets `map` as `pure f
<*> x`. In Haskell the superclass instances must be written out separately
(`instance Functor`, `instance Applicative`, then `instance Monad`). In Lean
one instance declaration fills the whole record, and the
parent instances `Applicative m`, `Functor m` and the rest are found by
instance search through the `toApplicative`, `toFunctor` projections. You
override a default when you have something faster: `Functor.mapConst` exists
only for that, and `seqRight` for a state monad can skip building the
discarded result.

When you do define `Functor` and `Monad` separately for one type, the two
`map`s can differ, as a creature's `size` and `large` can. The compiler will
not object. The laws below say they must agree.

### Why `seq` takes a thunk

```lean,nocheck
seq : f (α → β) → (Unit → f α) → f β
```

The second argument is not an `f α` but a function producing one. Lean is a
strict language: arguments are evaluated before the call. With a plain `f α`
argument, `none <*> expensive` would compute `expensive` and then discard it,
and for a parser or any other short-circuiting applicative "discard" could
mean seconds of work or an infinite descent. The function delays the argument
until `seq` decides it is needed. Haskell gets this from laziness without a
mark in the type; OCaml and Scala programmers will recognize the manual thunk
(`unit -> 'a`, a by-name `=> A`).

You do not write the thunk. The operator is a macro, and `f <*> x` expands to
`Seq.seq f fun _ : Unit => x`. The same holds for `<*`, `*>`, and for `<|>`
below. `dbgTrace` prints when its result is evaluated, which makes the delay
visible:

```lean
def loud (n : Nat) : Option Nat :=
  dbgTrace s!"evaluating argument {n}" fun _ => some n

#eval (none : Option (Nat → Nat)) <*> loud 1
#eval some (· + 1) <*> loud 1
```

```text
none
evaluating argument 1
some 2
```

The first call prints no trace line. `bind` needs no such treatment, since its
second argument is already a function, and this is one reason `do` blocks
behave the way a strict programmer expects with no annotations. The price is
at instance definitions: when you implement `seq` yourself, the parameter is a
function and you call it with `x ()` at the moment you want the effects.

### Laws, and classes that hold proofs

The laws are the standard ones. For a functor:

```text
id <$> x = x
(h ∘ g) <$> x = h <$> g <$> x
```

For an applicative:

```text
pure id <*> v = v
pure (· ∘ ·) <*> u <*> v <*> w = u <*> (v <*> w)
pure f <*> pure x = pure (f x)
u <*> pure x = pure (fun f => f x) <*> u
```

For a monad:

```text
pure a >>= f = f a
m >>= pure = m
m >>= f >>= g = m >>= fun x => f x >>= g
```

(`∘`, typed `\o`, is function composition.) The `Functor`, `Applicative` and
`Monad` classes do not mention them. An instance that breaks every law is
accepted, as in any language with these classes.

Lean differs in what comes next. An equation between programs is a
proposition, a proposition is a type, and so a law can be a field. The library
has a second family of classes, parallel to the first, whose fields are
proofs:

```lean,nocheck
class LawfulFunctor (f : Type u → Type v) [Functor f] : Prop where
  map_const : (Functor.mapConst : α → f β → f α) = Functor.map ∘ Function.const β
  id_map (x : f α) : id <$> x = x
  comp_map (g : α → β) (h : β → γ) (x : f α) : (h ∘ g) <$> x = h <$> g <$> x
```

`LawfulFunctor f` takes the `Functor f` instance as an instance-implicit
argument and states three facts about it. An instance of `LawfulFunctor` is a
bundle of three proofs. `LawfulApplicative` extends `LawfulFunctor`, and
`LawfulMonad` extends `LawfulApplicative`:

```lean
#print LawfulMonad
```

```text
class LawfulMonad.{u, v} (m : Type u → Type v) [Monad m] : Prop
number of parameters: 2
parents:
  LawfulMonad.toLawfulApplicative : LawfulApplicative m
fields:
  …
  LawfulFunctor.id_map : ∀ {α : Type u} (x : m α), id <$> x = x
  …
  LawfulMonad.bind_pure_comp : ∀ {α β : Type u} (f : α → β) (x : m α),
      (do
          let a ← x
          pure (f a)) =
        f <$> x
  LawfulMonad.bind_map : ∀ {α β : Type u} (f : m (α → β)) (x : m α),
      (do
          let x_1 ← f
          x_1 <$> x) =
        f <*> x
  LawfulMonad.pure_bind : ∀ {α β : Type u} (x : α) (f : α → m β), pure x >>= f = f x
  LawfulMonad.bind_assoc : ∀ {α β γ : Type u} (x : m α) (f : α → m β) (g : β → m γ),
      x >>= f >>= g = x >>= fun x => f x >>= g
…
```

Beyond the textbook laws, the fields pin down the redundancy in the
hierarchy. `bind_pure_comp` says `map` is what `bind` and `pure` would make
it, and `bind_map` says the same of `seq`. These are the "the two `map`s must
agree" obligations, written down. The right-identity law is absent as a field
because it follows from `bind_pure_comp` and `id_map`.

Proving the laws for the function-shaped monads of this chapter takes no
effort. Every equation holds by unfolding definitions, so `rfl` proves each,
and the helper constructor `LawfulMonad.mk'` asks for the three essential
laws and derives the remaining fields when the instance used the default
methods:

```lean
instance : LawfulMonad (Reader ρ) := LawfulMonad.mk' _
  (id_map := fun _ => rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun _ _ _ => rfl)

instance : LawfulMonad (State σ) := LawfulMonad.mk' _
  (id_map := fun _ => rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun _ _ _ => rfl)
```

For `Option` or `Except` the proofs need a case split on the argument, a
tactic from [*Tactics, Induction, and Proofs*](09-tactics.md); the library
already contains them, along with instances for the transformers.

Proofs are what use a `LawfulMonad` instance. A theorem about a function
generic in `m` assumes `[Monad m] [LawfulMonad m]` and may then rewrite with
`bind_assoc`, and `simp` knows the laws as rewrite rules under that
assumption. Programs never need the instance and the compiler erases it. This
is the first appearance of a pattern that the last third of the book relies
on: the specification of an interface is one more class, stated in the same
language as the code, optional for running and required for reasoning.

## An applicative that is not a monad

`<*>` earns a class of its own when a type supports it and cannot support
`bind`. The standard example is validation that reports every problem with a
form instead of the first. [*Type Classes*](05-classes.md) defined
`NonEmptyList`; here it is again with the one instance needed.

```lean
structure NonEmptyList (α : Type) where
  head : α
  tail : List α
deriving Repr

instance : Append (NonEmptyList α) where
  append xs ys := { head := xs.head, tail := xs.tail ++ ys.head :: ys.tail }

inductive Validate (ε α : Type) : Type where
  | ok : α → Validate ε α
  | errors : NonEmptyList ε → Validate ε α
deriving Repr

instance : Functor (Validate ε) where
  map f
    | .ok x => .ok (f x)
    | .errors errs => .errors errs

instance : Applicative (Validate ε) where
  pure := .ok
  seq f x :=
    match f with
    | .ok g => g <$> x ()
    | .errors errs =>
      match x () with
      | .ok _ => .errors errs
      | .errors errs' => .errors (errs ++ errs')
```

`Validate` is `Except` with a non-empty list of errors. The difference is in
`seq`: when the function side has failed, the argument side is run anyway,
and its errors are appended. Note the explicit `x ()`.

### Subtypes

The validated form should have types that record what was checked. Lean's
tool for "a value that satisfies a predicate" is `Subtype`:

```lean,nocheck
structure Subtype {α : Sort u} (p : α → Prop) where
  val : α
  property : p val
```

A value of `Subtype p` is a pair of a value and a proof that `p` holds of it,
written `{ x : α // p x }`. The second field's type mentions the first field,
which makes this a dependent pair and something a Hindley-Milner language
cannot express; refinement types in Liquid Haskell or F* are the nearest
relatives. Proofs are erased, so at run time a `{ n : Nat // n > 0 }` is a
`Nat`. There is a coercion from the subtype to the underlying type, and `.val`
and `.property` when you want them by name. Constructing one requires the
evidence:

```lean
def two : { n : Nat // n > 0 } := ⟨2, by decide⟩

#eval two.val + 1
#check two.property
```

```text
3
two.property : two.val > 0
```

The raw form is strings. The checked form depends on the current year, a
value, which appears in the type of a field:

```lean
structure RawInput where
  name : String
  birthYear : String

structure CheckedInput (thisYear : Nat) : Type where
  name : { n : String // n ≠ "" }
  birthYear : { y : Nat // y > 1900 ∧ y ≤ thisYear }
deriving Repr
```

(`≠` is `\ne`, `∧` is `\and` or `/\`, `≤` is `\le` or `<=`.) Each check returns
its value packaged with the evidence. `if h : c then … else …` is the form of
`if` that names the proof: in the first arm `h : c`, in the second `h : ¬c`.

```lean
abbrev Field := String

def reportError (f : Field) (msg : String) : Validate (Field × String) α :=
  .errors { head := (f, msg), tail := [] }

def checkName (name : String) : Validate (Field × String) { n : String // n ≠ "" } :=
  if h : name = "" then reportError "name" "Required"
  else pure ⟨name, h⟩

def checkYearIsNat (year : String) : Validate (Field × String) Nat :=
  match year.trimAscii.toNat? with
  | none => reportError "birth year" "Must be digits"
  | some n => pure n

def checkBirthYear (thisYear year : Nat) :
    Validate (Field × String) { y : Nat // y > 1900 ∧ y ≤ thisYear } :=
  if h : year > 1900 then
    if h' : year ≤ thisYear then pure ⟨year, by simp [*]⟩
    else reportError "birth year" s!"Must be no later than {thisYear}"
  else reportError "birth year" "Must be after 1900"
```

In `checkName` the `else` arm has `h : ¬name = ""`, which is what `n ≠ ""`
unfolds to, so `⟨name, h⟩` type checks as written. In `checkBirthYear` the
conjunction is proved by `simp [*]`, which uses every hypothesis in scope.

The year checks are sequential by nature. There is no number to range-check
until the string has parsed. That dependency is `bind`-shaped, so `Validate`
gets a plain function for it, pointedly not an instance:

```lean
def Validate.andThen (val : Validate ε α) (next : α → Validate ε β) : Validate ε β :=
  match val with
  | .errors errs => .errors errs
  | .ok x => next x

def checkInput (year : Nat) (input : RawInput) : Validate (Field × String) (CheckedInput year) :=
  CheckedInput.mk <$>
    checkName input.name <*>
    (checkYearIsNat input.birthYear).andThen fun birthYearAsNat =>
      checkBirthYear year birthYearAsNat

#eval checkInput 2026 { name := "David", birthYear := "1984" }
#eval checkInput 2026 { name := "", birthYear := "2045" }
#eval checkInput 2026 { name := "", birthYear := "syzygy" }
```

```text
Validate.ok { name := "David", birthYear := 1984 }
Validate.errors { head := ("name", "Required"), tail := [("birth year", "Must be no later than 2026")] }
Validate.errors { head := ("name", "Required"), tail := [("birth year", "Must be digits")] }
```

The independent checks are joined with `<*>` and both report. The dependent
ones are joined with `andThen` and the first failure wins. In `f <$> a <*> b`
the shape of the computation is fixed before any of it runs, so the instance
may inspect both `a` and `b`, where `bind` hides everything after the first
step inside a function.

Why can `andThen` not be `bind` in a `Monad (Validate ε)` instance? It type
checks. But `LawfulMonad.bind_map` requires `f <*> x` to equal `do let g ← f;
g <$> x`, and with `andThen` as `bind` the right side stops at the first
`errors` while the `seq` above collects both. No `bind` can do better: to run
the continuation it needs an `α`, and a failed first step has none to give.
So the type admits a lawful `Applicative` that accumulates, or a lawful
`Monad` that does not (which is `Except`), and never both.

## `Alternative` and `<|>`

Recovery from failure has its own operator. `<|>` is overloaded through
`OrElse`, a class on plain types whose method takes its second argument as a
thunk for the same reason `seq` does:

```lean,nocheck
class OrElse (α : Type u) where
  orElse : α → (Unit → α) → α
```

`Validate` can use it to try a second validation strategy when the first
fails, reporting both sets of errors if neither works:

```lean
instance : OrElse (Validate ε α) where
  orElse
    | .ok x, _ => .ok x
    | .errors errs₁, y =>
      match y () with
      | .ok x => .ok x
      | .errors errs₂ => .errors (errs₁ ++ errs₂)

#eval (reportError "a" "bad" <|> reportError "b" "worse" : Validate (Field × String) Nat)
```

```text
Validate.errors { head := ("a", "bad"), tail := [("b", "worse")] }
```

An applicative with a failure value and a choice, for every result type at
once, is an `Alternative`:

```lean,nocheck
class Alternative (f : Type → Type) extends Applicative f where
  failure : f α
  orElse : f α → (Unit → f α) → f α
```

Every `Alternative f` yields `OrElse (f α)`, so `<|>` works. `Validate ε` is
not one, since `failure` would need an error out of nowhere. `Option` is, with
`none` and first-success, and `Many` is, with the empty stream and union:

```lean
#eval (none <|> some 2 <|> some 3 : Option Nat)

instance : Alternative Many where
  failure := .none
  orElse xs ys := Many.union xs (ys ())
```

```text
some 2
```

The library function to know is `guard`, which fails unless a condition
holds. Its argument is a decidable proposition such as `k % 2 = 0`; a `Bool` test
with `==` is also accepted, by coercion:

```lean
#check @guard

def Many.countdown : Nat → Many Nat
  | 0 => .none
  | n + 1 => .more n fun () => countdown n

def evenDivisors (n : Nat) : Many Nat := do
  let k ← Many.countdown (n + 1)
  guard (k % 2 = 0)
  guard (n % k = 0)
  pure k

#eval (evenDivisors 20).takeAll
```

```text
@guard : {f : Type → Type u_1} → [Alternative f] → (p : Prop) → [Decidable p] → f Unit
[20, 10, 4, 2]
```

This is the list-comprehension idiom (Haskell's `guard`, a Scala `for` with
`if`), available in any monad that is also an `Alternative`.

## Universes

Signatures in this chapter kept saying `Type u_1 → Type u_2`. The numbers are
universe levels, and they exist because of a question a language with types as
values must answer: what is the type of `Type`?

```lean
#check Nat
#check Type
#check Type 1
#check List
```

```text
Nat : Type
Type : Type 1
Type 1 : Type 2
List.{u} (α : Type u) : Type u
```

`Type : Type` would be the short answer, and it makes the logic inconsistent
(Girard's paradox, a type-theoretic form of Russell's), which in a proof
assistant means every proposition becomes provable. So types are stratified.
`Type`, also written `Type 0`, contains the ordinary data types. `Type 1`
contains `Type` itself and anything built from it, such as `Nat → Type` or a
structure with a field of type `Type`. Each level is too big to live in
itself.

The rule for inductive types is that a constructor's arguments must fit in
the universe of the type being defined. This is rejected:

```lean,nocheck
inductive Bad : Type where
  | mk : Type → Bad
```

```text
error: Invalid universe level in constructor `Bad.mk`: Parameter has type
  Type
at universe level
  2
which is not less than or equal to the inductive type's resulting universe level
  1
```

(The message counts in `Sort` levels, explained below, which are one higher:
`Type` is level 1 there.) Declaring `Bad : Type 1` fixes it. A list type fixed at one level would be
equally limiting, in the other direction: `List (α : Type) : Type` could hold
numbers and never types. So `List` is universe polymorphic. The `.{u}` in its
`#check` output is a level parameter, `List Nat` instantiates `u` to 0,
`List Type` instantiates it to 1, and the level is inferred at each use like
an implicit argument. Your own definitions get the same treatment either by
declaring levels with `universe u` or by letting automatic binding introduce
them:

```lean
inductive MyList (α : Type u) : Type u where
  | nil : MyList α
  | cons : α → MyList α → MyList α

def types : MyList Type := .cons Nat (.cons Bool .nil)

#check @Prod
```

```text
Prod : Type u_1 → Type u_2 → Type (max u_1 u_2)
```

`Prod` shows the general pattern: two independent levels for the two
components, and the pair lives at the larger. Giving each type argument its
own level, and putting the result at the smallest level that fits, is the
convention to follow in library code.

Two more names complete the picture. `Prop`, the type of propositions, sits
beside `Type` at the bottom. And `Sort` unifies them: `Sort 0` is `Prop` and
`Sort (u + 1)` is `Type u`. A signature that says `Sort u`, as `Subtype`'s
does, means "any type or any proposition". `Prop` has one special rule: a
function type that returns a proposition is a proposition, whatever it
quantifies over, so `∀ α : Type, …` is still in `Prop`.

Now `Functor (f : Type u → Type v)` can be read. `f` takes types at level `u`
and may return types at a different level `v`; most do not, and for `Option`
or `List` both are the same. The practical content is in what is *not*
polymorphic: within one use of `map` or `bind`, `α` and `β` are both in
`Type u`. A monad over `Type → Type`, which `IO` is, cannot return a type as
its result:

```lean,nocheck
#check (IO Type)
```

```text
error: Application type mismatch: The argument
  Type
has type
  Type 1
of sort `Type 2` but is expected to have type
  Type
of sort `Type 1` in the application
  IO Type
```

This is the commonest way an application programmer meets a universe error,
and the fix is almost never to add level annotations. It is to notice that a
type got somewhere only values can go. Otherwise you will read levels far
more than you write them: in `#check` output, in library source, and in the
occasional message mentioning `max`. When writing ordinary programs, `Type`
with no level is fine, and automatic binding of `α` generalizes for you.

### The real declarations

With levels in hand, the library's text holds nothing unexplained:

```lean,nocheck
class Functor (f : Type u → Type v) : Type (max (u+1) v) where
  map : {α β : Type u} → (α → β) → f α → f β
  mapConst : {α β : Type u} → α → f β → f α := Function.comp map (Function.const _)

class Monad (m : Type u → Type v) : Type (max (u+1) v) extends Applicative m, Bind m where
  map      f x := bind x (Function.comp pure f)
  seq      f x := bind f fun y => Functor.map y (x ())
  seqLeft  x y := bind x fun a => bind (y ()) (fun _ => pure a)
  seqRight x y := bind x fun _ => y ()
```

The instance is itself a value and needs a universe. A `Functor f` stores a
function that quantifies over all `α β : Type u`, which pushes it up to level
`u + 1`, and it mentions `f α : Type v`, hence `max (u+1) v`. The `{α β : Type
u}` binders that the simplified versions left to automatic binding are
written out, and they are per-method: each call to `map` picks its own `α`
and `β`, at the one level `u` fixed by the instance. `Function.const _ a` is
the function that ignores its argument and returns `a`, so the default
`mapConst a` is `map (fun _ => a)`. `Applicative` and the one-method classes
follow the same template, exactly as listed earlier with `Type u → Type v`
in place of `Type → Type`.

### Exercises

1. Define `Functor` and `Applicative` instances for `WithLog w` directly,
   without `bind`, then check with `example … := rfl` on a few concrete values
   that `<*>` agrees with the one the `Monad` instance derives. Which of the
   two would a `LawfulMonad (WithLog w)` instance force you to keep?
2. Write a `Monad (Validate ε)` instance using `Validate.andThen`, in a
   namespace so it does not escape. Find concrete `f` and `x` for which
   `f <*> x` computed by the `Applicative` instance above differs from
   `f >>= fun g => g <$> x`, and state which field of `LawfulMonad` cannot be
   proved.
3. Declare `structure C extends A, B` where `A` and `B` both have a field `n :
   Nat`: predict the constructor's signature, then check it. Change one `n`
   to `Int` and read the error.
4. Add a field `email : { s : String // s.contains '@' }` to `CheckedInput`
   and a check for it. What does `if h : …` give you in each arm, and what
   proof term closes the obligation?
5. Without running it, give the universe level of each of `Nat → Nat`,
   `List Type`, `Type → Type`, `(α : Type) → α → α`, and `∀ n : Nat, n = n`.
   Check with `#check`.

## What to keep

- The names are `pure`, `bind`/`>>=`, `<$>`, `<*>`, `<*`, `*>`, `>=>`, `<|>`.
  `return` is `do` syntax for early exit, not a function. Monadic list
  functions are `xs.mapM`, `xs.forM`, `xs.filterM`, `xs.foldlM`.
- `do` is four rewriting rules over `>>=` and `let`, plus lifting of `(← e)`
  to the nearest enclosing `do`. A non-final statement must have type
  `m Unit`.
- `List` and `Array` are not monads in core Lean. `Id` is the monad for "no
  effects"; `IO` is state plus exceptions over an opaque token, and its
  internals are not an interface.
- Each operator has a one-method class. `Applicative` and `Monad` add no
  methods, only parents and defaults, so a `Monad` instance needs `pure` and
  `bind` alone and the parent instances come with it.
- `Seq.seq`, `seqLeft`, `seqRight` and `orElse` take their second argument as
  `Unit → f α` because Lean is strict. The operators insert the thunk; your
  instances call it.
- `structure B extends A` embeds an `A` as the field `toA`. Dot notation and
  structure instance syntax see through it; anonymous constructors and plain
  application do not. Diamonds are merged by copying fields. A default for a
  field is overridable and guarantees nothing.
- Laws are not checked by `Functor`, `Applicative` or `Monad`. They are the
  fields of `LawfulFunctor`, `LawfulApplicative` and `LawfulMonad`, classes
  in `Prop` that proofs assume and programs ignore.
- `{ x : α // p x }` is `Subtype`: a value with a proof, erased to the value
  at run time. `if h : c then … else …` hands the proof to each arm.
- `Validate` accumulates errors through `<*>` and has no lawful `bind`.
- `Type : Type 1 : Type 2 …`; `Prop` is `Sort 0` and `Type u` is
  `Sort (u + 1)`. Library signatures are universe polymorphic. Within one
  `Functor` or `Monad` instance all the element types share one level, which
  is why `IO Type` is an error.
