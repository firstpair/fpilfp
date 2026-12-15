# Lean from Where You Stand

Here's a small challenge. Break a program, leave its proof alone, and
see if you can get away with it.

If you have Lean running, open a fresh `Scratch.lean` and go straight to
*The counterfeit sum*. You can also play on paper. There's only one line
to change.

## Setting up

Lean toolchains are managed by `elan`, which does what `rustup` and `ghcup`
do: it installs compilers side by side and picks one per project. On Linux
and macOS:

```sh
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
```

On Windows, and for current instructions on every platform, see
<https://lean-lang.org/install/>. The easiest route is to install Visual
Studio Code and its *Lean 4* extension, which offers to install `elan` for
you. Emacs (`lean4-mode`) and Neovim (`lean.nvim`) are supported through the
same language server.

A toolchain contains `lean` (the compiler and language server), `lake` (the
build tool and package manager, covered in
[*Programs, IO, and Lake*](03-programs.md)), and the standard library. This
book is checked against Lean 4.36.0:

```sh
elan toolchain install leanprover/lean4:v4.36.0
elan default leanprover/lean4:v4.36.0
lean --version
```

```text
Lean (version 4.36.0, …)
```

A project pins its version with a one-line file named `lean-toolchain`
containing `leanprover/lean4:v4.36.0`; `elan` reads it and fetches that
toolchain on demand. Lean changes between releases, mostly in library names,
so use the same version while you read.

To try a listing, create a file ending in `.lean`, open it in the editor,
and type. A `#eval` or `#check` gets a blue underline when it has an answer;
the answer shows on hover and in the *Lean InfoView* panel when the cursor
is on that line. Errors are underlined in red at the offending term. The
whole file is rechecked from the edit point down on each change, which
includes rerunning every `#eval` below it, so do not `#eval` an `IO` action
you would mind running many times. From a shell, `lean File.lean` prints the
same messages to standard output.

Non-ASCII symbols are typed with a backslash abbreviation that the editor
expands: `\to` for `→`, `\a` for `α`, `\x` for `×`, `\.` for `·`. Hovering
over a symbol in VS Code shows how to type it.

If you're trying a listing from the middle of a chapter and Lean
doesn't recognize a name, look back for the definition earlier in
the chapter. Each chapter's checked listings share one file. Starting
fresh at the next chapter saves you from keeping several definitions
of `sum` on speaking terms.

## The counterfeit sum

The first definition adds up a list of natural numbers (`Nat`). The second makes
a promise about it. Cut the list anywhere, add up the two pieces separately,
and add the answers. You get the same result as adding up the whole list.

Copy the whole block. Read the theorem as far as `by`. After that comes
the proof, and for the duration of the game you're forbidden to touch it.

```lean
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) :
    sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp [sum, ih, Nat.add_assoc]

#eval sum [0, 1, 2]
#check sum_append
```

```text
3
sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys
```

If the two lines starting with `#` seem to have done nothing, put
the cursor on each one. In the editor the answers live in the
InfoView, even when the terminal is silent.

The `#eval` line runs the program. The `#check` line asks for the type
of `sum_append`. Its type is the promise itself. Lean checked the proof
when it accepted the theorem.

Replace the last line of `sum` with this one, keeping the indentation.

```lean,nocheck
  | _ :: xs => 1 + sum xs
```

Check the answer to `#eval` again. Did Lean object to the proof? If
everything looks fine, keep the change. Find the shortest input you
can that will give the game away. You can edit the list on the `#eval`
line as often as you like.

### A list of one

I used `[7]`. The new function gives `1`. If you happened to pick `[1]`,
you've had a run of bad luck.

We wrote a perfectly good length function. Length obeys the rule about
cutting a list, too. And by a stroke of remarkably convenient luck,
`[0, 1, 2]` has both length three and sum three. The proof and the
example survived for quite different reasons.

Try adding one more demand. On a list containing a single number `n`,
the answer has to be `n`.

```lean
example (n : Nat) : sum [n] = n := rfl
```

With the counterfeit still in place, Lean objects at `rfl`. Here `rfl`
asks Lean to compute the two sides until they agree. The left side
computes to `1`, and `n` could be anything. Put back the original line
`| x :: xs => x + sum xs`. The left side now computes to `n + 0`, which
Lean reduces to `n`. The error disappears.

> **Dudley disputes the bill**
>
> “Length is a perfectly good sum,” says Dudley. “You’ve added up the
> wrong column.”
>
> He writes two prices, 4 and 7. Beside each he puts a 1. Reduce the
> prices by addition and the bill is 11. Reduce the ones and we’ve
> ordered two things. Split the check between us and either column still
> adds up.
>
> “Then what did the proof buy me?”
>
> You can total the two halves separately. To find out *which* column
> the program uses, order one thing that costs more than a dollar.
>
> He circles the 7. “I’d like to keep this receipt.”

Here's a puzzle to take along. With both demands in force, is there
still a way to cheat? Try cutting off the first element. And spare a
thought for the empty list. We'll come back to this in
[*Programs, Proofs, and Performance*](10-performance.md).

## What Lean is

That file is a small sample of what it means for Lean to be both a
programming language and a proof assistant. You can write programs for
quite a while without writing a theorem. Even then you'll sometimes
meet a request for a proof in the middle of ordinary code. Indexing an
array is one such occasion.

A few facts about the implementation will help you get your bearings.

- **Strict.** Arguments are evaluated before the call, as in ML, Scala, and
  Rust, and unlike Haskell.
- **Pure.** A function of type `Nat → Nat` cannot print, mutate, or throw.
  Effects live in `IO` and other monads, as in Haskell.
- **Compiled.** Lean emits C, which a bundled C compiler turns into a native
  executable. The runtime manages memory by reference counting rather than a
  tracing collector, and the compiler exploits the counts: a value with one
  reference is updated in place.
- **Total by default.** Functions must cover every case and must terminate,
  and Lean checks both.
- **One language.** Programs, types, proofs, tactics, and macros are all
  written in Lean. The compiler is written in Lean too.

Lean began at Microsoft Research and is now developed by the Lean Focused
Research Organization. This book describes Lean 4, which is not
source-compatible with Lean 3.

## What carries over

Use this list as a menu. If you recognize an entry, the Rosetta tables
below may give you all the syntax you need. Leave the unfamiliar entries
for the chapters that use them.

- Inductive types (algebraic data types), with exhaustive pattern matching.
- Structures (records) with field access and functional update.
- Curried functions, partial application, lambdas, operator sections.
- Parametric polymorphism.
- Type classes with instances, superclasses, default methods, and `deriving`.
- `Option`, `Except`, `List`, tuples, `Unit`.
- `Functor`, `Applicative`, `Monad`, monad transformers, and `do`-notation.
- Immutable data and persistent sharing.
- Namespaces, a package manager with a build system (Lake), a language
  server.

If you're coming from Erlang, Elixir or Clojure, you may be meeting a
static type system here too. Try changing `#eval` to `#check` on a line
you understand. You're asking Lean what it can tell about the expression
before it runs. That's a useful habit even after years of writing types.

## What is new

Feel free to jump to your language below and come back here when a
difference catches you by surprise. Each entry points to a chapter where
you can try it in a larger program.

### Every function terminates

A Lean definition must handle every input and return on every input. A
missing case in a `match` is an error, not a warning. Recursion must be
visibly decreasing: either structural (the recursive call is on a piece of
the argument) or accompanied by a measure that shrinks.

```lean,nocheck
def collatz (n : Nat) (steps : Nat := 0) : Nat :=
  if n ≤ 1 then steps
  else if n % 2 == 0 then collatz (n / 2) (steps + 1)
  else collatz (3 * n + 1) (steps + 1)
```

```text
error: fail to show termination for
  collatz
with errors
failed to infer structural recursion:
…
Could not find a decreasing measure.
The basic measures relate at each recursive call as follows:
(<, ≤, =: relation proved, ? all proofs failed, _: no proof attempted)
           n steps
1) 3:26-53 <     ?
2) 4:7-38  ?     _
Please use `termination_by` to specify a decreasing measure.
```

Lean proved by itself that `n / 2 < n` at the first call and gave up at the
second, which is fair, since nobody knows whether this function terminates.
The escape hatch is the keyword `partial`:

```lean
partial def collatz (n : Nat) (steps : Nat := 0) : Nat :=
  if n ≤ 1 then steps
  else if n % 2 == 0 then collatz (n / 2) (steps + 1)
  else collatz (3 * n + 1) (steps + 1)

#eval collatz 27
```

```text
111
```

A `partial` function compiles and runs like any other, but the logic treats
it as an opaque constant, so you cannot unfold it in a proof or in a type.
The reason for the rule is that types can contain function calls, and a
proof is a program: a loop of type `2 + 2 = 5` would be a proof of it.
Totality arrives in [*The Core Language*](02-core.md), `partial` in
[*Programs, IO, and Lake*](03-programs.md), and termination arguments in
[*Programs, Proofs, and Performance*](10-performance.md).

### Types are values

A type is an ordinary expression. Functions take types as arguments (that is
all polymorphism is) and can return them, and a type can mention a value.

```lean
def Pair (α : Type) : Type := α × α

def Tuple (α : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => α × Tuple α n

def three : Tuple Nat 3 := (1, 2, 3, ())

#check Tuple
```

```text
Tuple (α : Type) : Nat → Type
```

`Tuple` is defined by recursion on a number and returns a type; `Tuple Nat 3`
computes to `Nat × Nat × Nat × Unit`. There is no separate type-level
language, no kind system, no promotion of data to the type level. A
*dependent type* is a type in which a value appears, such as the `3` here, or
a function type whose result type depends on the argument's value. Haskell's
GADTs, type families, and `DataKinds`, Scala's path-dependent and match
types, and Rust's const generics each cover part of this ground.
[*Programming with Dependent Types*](08-dependent.md) covers the rest.

### Propositions are types, proofs are values

`Prop` is the type of propositions. A proposition such as `2 + 2 = 4` is
itself a type, and its inhabitants are its proofs. A function that needs a
fact to hold takes a proof of it as an argument.

```lean
#check 2 + 2 = 4

theorem two_plus_two : 2 + 2 = 4 := rfl

def third (xs : Array Nat) (ok : xs.size > 2) : Nat := xs[2]

#eval third #[10, 20, 30] (by decide)
```

```text
2 + 2 = 4 : Prop
30
```

`xs[2]` compiles because a proof that `2` is in bounds is in scope; without
the `ok` argument the definition is rejected. The caller discharges the
obligation with `by decide`, a tactic that evaluates a decidable
proposition. Proofs are erased by the compiler, so `third` takes one
argument at run time. [*Propositions, Proofs, and Indexing*](04-evidence.md)
introduces this, and [*Tactics, Induction, and Proofs*](09-tactics.md) shows
how proofs like `sum_append` are built.

### Definitional equality

When types contain expressions, the checker must decide when two types are
the same, and it does so by computing. Two expressions that evaluate to a
common form are *definitionally equal*, and Lean treats them as
interchangeable without being asked. Even a familiar equation can need a proof
if Lean cannot get there by computing.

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

Addition on `Nat` recurses on its second argument, so `n + 0` reduces to `n`
and `0 + n` is stuck on the variable. The second statement is true and has a
one-line proof by induction, but it is a *propositional* equality: a
theorem, not a computation. This asymmetry is the main source of surprise in
dependently typed programming, since a `Vect α (n + 0)` is a `Vect α n` and
a `Vect α (0 + n)` is not until you say why. See
[*Programming with Dependent Types*](08-dependent.md).

### Universes

If types are values, `Nat` has a type, and so does that type.

```lean
#check Nat
#check Type
#check Prop
#check List
```

```text
Nat : Type
Type : Type 1
Prop : Type
List.{u} (α : Type u) : Type u
```

`Type : Type` would make the logic inconsistent, so there is a ladder of
*universes*: `Type`, `Type 1`, `Type 2`, and so on. Library definitions are
polymorphic over the universe level, which is the `u` in the signature of
`List`. You can ignore universes until an error message mentions one, which
tends to happen when you define a class like `Functor` or store types in a
data structure. [*Functors, Applicatives, and Monads*](06-monads.md) and
[*Programming with Dependent Types*](08-dependent.md) explain them when they
are needed.

### Implicit arguments and the elaborator

Because type arguments are ordinary arguments, writing them all out would be
tedious. Lean has three kinds of binder: explicit `(x : α)`, implicit
`{α : Type}` (solved by unification), and instance-implicit `[Monad m]`
(solved by type class search). An unbound identifier in a signature, such as
the `α` below, becomes an implicit argument automatically.

```lean
def firstOr (xs : List α) (fallback : α) : α :=
  match xs with
  | [] => fallback
  | x :: _ => x

#check @firstOr
#eval firstOr (α := String) [] "none"
```

```text
@firstOr : {α : Type u_1} → List α → α → α
"none"
```

The component that fills these in is the *elaborator*. It turns the source
you write into fully explicit core terms, resolving overloaded literals,
instances, coercions, and implicit arguments on the way; a small *kernel*
then rechecks the result. Type inference in Lean is therefore not
Hindley-Milner. It is bidirectional and never generalizes: write signatures
on top-level definitions, and expect local `let`-bound functions to be
monomorphic.
[*The Core Language*](02-core.md) covers implicit arguments and
[*Type Classes*](05-classes.md) covers instance search.

> **Dudley crosses something out**
>
> He draws a neat line through `(α := String)`. “There. I’ve given you
> an empty list. How could you possibly know what I usually keep in it?”
>
> Try `#check firstOr [] "none"`. Draw a little square everywhere `α`
> occurs in `List α → α → α`. The list leaves the square blank. The
> second argument is a string, so write `String` in *all three* squares.
> Even the empty list now has a type.
>
> “Does it matter that I never get as far as the fallback on a full
> list?”
>
> Try `firstOr [true] "none"`. Both arguments have to fit before we run
> a single line.

### Strict evaluation

Arguments are evaluated before a function is called, and `let` bindings are
evaluated in order. `if`, `&&`, and `||` still short-circuit. Laziness is
opt-in through `Thunk`. If you rely on laziness in Haskell, try sketching
where you would put a `Thunk` in a stream. A plain Lean list has to
end. And a function that recurses down the list with work left to do
after each call can use stack in proportion to its length.

### `Nat` first

The default numeric type is `Nat`, the natural numbers, with arbitrary
precision. An unannotated literal is a `Nat`, and subtraction on `Nat` stops
at zero.

```lean
#eval 2 - 5
#eval (2 - 5 : Int)
#eval 2 ^ 100
#eval 7 / 0
```

```text
0
-3
1267650600228229401496703205376
0
```

Division by zero returns zero for the same reason subtraction truncates:
the functions must be total, and returning a junk value keeps their types
plain. `Int` is also arbitrary-precision; fixed-width types such as `UInt8`
and `UInt64` wrap on overflow; `Float` is an IEEE double. Small `Nat` values
are machine words at run time, so the default costs less than its definition
as a unary inductive type suggests. See [*The Core Language*](02-core.md)
and [*Programs, Proofs, and Performance*](10-performance.md).

### Arrays that update in place

`List` is the usual immutable linked list. `Array` is a contiguous dynamic
array, written `#[1, 2, 3]`, and it is the workhorse.

```lean
#eval #[1, 2, 3].push 4
#eval #[1, 2, 3].set! 0 10
```

```text
#[1, 2, 3, 4]
#[10, 2, 3]
```

Semantically `push` and `set!` return new arrays. Operationally, if the
array's reference count is one, the runtime mutates it and returns the same
memory. Code that threads an array linearly through a loop runs at the speed
of imperative code with no annotations; code that keeps an old reference
alive pays for a copy and gets no warning. The same applies to structures
and constructors generally. [*Programs, Proofs, and
Performance*](10-performance.md) shows how to see which case you are in.

### Imperative `do`

Lean's `do`-notation includes mutable local variables, `for` and `while`
loops, `break`, `continue`, and early `return`.

```lean
def sumEvens (xs : Array Nat) : Nat := Id.run do
  let mut total := 0
  for x in xs do
    if x % 2 == 0 then
      total := total + x
  return total

#eval sumEvens #[1, 2, 3, 4]
```

```text
6
```

This is a pure function. `let mut` is not a memory cell: the block desugars
to state passing and a fold over the collection, in whatever monad the block
is in (here the identity monad). The same notation lifts actions through a
transformer stack without explicit `lift`. [*Monad Transformers and
Imperative `do`*](07-transformers.md) gives the translation.

### Extensible syntax

The parser is extensible from user code. Infix operators, notations, and
whole embedded languages are declared in ordinary Lean files and take effect
on the next line.

```lean
macro "twice! " e:term : term => `(($e, $e))

#eval twice! (1 + 1)
```

```text
(2, 2)
```

Macros are hygienic and work on syntax trees with quotation and
antiquotation, in the Scheme tradition. Much of what looks built in,
including list literals, the infix operators, and many tactics, is defined
this way. This book uses the facility lightly;
[*Next Steps*](11-next-steps.md) points to the metaprogramming literature.

### The editor is the REPL

Lean has no read-eval-print loop in the usual sense. You work in a source
file, and the language server re-elaborates it as you type. Commands that
start with `#` ask questions in place: `#eval` runs an expression, `#check`
reports a type, `#print` shows a definition. Their answers appear next to
the code. The file is the session, so there is no hidden state to get out of
sync with the source, and no way to redefine a name interactively.

## Rosetta

The tables give the nearest equivalent, not an exact one; the differences
are in the sections that follow. OCaml stands for the ML family, with
Standard ML noted where it diverges. Scala means Scala 3.

### Definitions and expressions

| | Haskell | OCaml | Scala | Rust | Lean |
|---|---|---|---|---|---|
| Function | `add x y = x + y` | `let add x y = x + y` | `def add(x: Int, y: Int) = x + y` | `fn add(x: i64, y: i64) -> i64 { x + y }` | `def add (x y : Nat) : Nat := x + y` |
| Type of it | `Int -> Int -> Int` | `int -> int -> int` | `(Int, Int) => Int` | `fn(i64, i64) -> i64` | `Nat → Nat → Nat` |
| Application | `add 1 2` | `add 1 2` | `add(1, 2)` | `add(1, 2)` | `add 1 2` |
| Local binding | `let x = 5 in x + 1` | `let x = 5 in x + 1` | `val x = 5; x + 1` | `let x = 5; x + 1` | `let x := 5; x + 1` |
| Conditional | `if c then a else b` | `if c then a else b` | `if c then a else b` | `if c { a } else { b }` | `if c then a else b` |
| Tuple | `(1, "a")` | `(1, "a")` | `(1, "a")` | `(1, "a")` | `(1, "a")` |
| Tuple type | `(Int, String)` | `int * string` | `(Int, String)` | `(i32, &str)` | `Nat × String` |
| Unit | `()` | `()` | `()` | `()` | `()` |
| Unit type | `()` | `unit` | `Unit` | `()` | `Unit` |
| Field access | `x p` | `p.x` | `p.x` | `p.x` | `p.x` |
| Record update | `p { y = 5 }` | `{ p with y = 5. }` | `p.copy(y = 5)` | `P { y: 5.0, ..p }` | `{ p with y := 5 }` |
| Interpolation | (library) | `Printf.sprintf "%d items" n` | `s"$n items"` | `format!("{n} items")` | `s!"{n} items"` |
| Line comment | `-- …` | (none) | `// …` | `// …` | `-- …` |
| Block comment | `{- … -}` | `(* … *)` | `/* … */` | `/* … */` | `/- … -/` |

Standard ML writes `fun add x y = x + y` and `val x = 5`. Lean's `:=`
defines and `=` is the equality proposition. `→` can be written `->`, and
`×` is typed `\x`. A documentation comment is `/-- … -/` before the
declaration, and block comments nest.

### Types, polymorphism, and classes

| | Haskell | OCaml | Scala | Rust | Lean |
|---|---|---|---|---|---|
| Optional value | `Maybe a` | `'a option` | `Option[A]` | `Option<T>` | `Option α` |
| Its constructors | `Just x`, `Nothing` | `Some x`, `None` | `Some(x)`, `None` | `Some(x)`, `None` | `some x`, `none` |
| Success or error | `Either e a` | `('a, 'e) result` | `Either[E, A]` | `Result<T, E>` | `Except ε α` |
| Its constructors | `Right x`, `Left e` | `Ok x`, `Error e` | `Right(x)`, `Left(e)` | `Ok(x)`, `Err(e)` | `.ok x`, `.error e` |
| List type | `[a]` | `'a list` | `List[A]` | (`Vec<T>`) | `List α` |
| List literal | `[1, 2, 3]` | `[1; 2; 3]` | `List(1, 2, 3)` | `vec![1, 2, 3]` | `[1, 2, 3]` |
| Cons | `x : xs` | `x :: xs` | `x :: xs` | (none) | `x :: xs` |
| Has type | `e :: t` | `e : t` | `e: T` | `e: T` | `e : t` |
| Generic function | `swap :: (a, b) -> (b, a)` | `'a * 'b -> 'b * 'a` | `def swap[A, B](p: (A, B)): (B, A)` | `fn swap<A, B>(p: (A, B)) -> (B, A)` | `def swap (p : α × β) : β × α` |
| Class | `class Show a where` | module signature | `trait Show[A]` | `trait Show` | `class Show (α : Type) where` |
| Instance | `instance Show Bool where` | module | `given Show[Boolean]` | `impl Show for bool` | `instance : Show Bool where` |
| Constraint | `Show a => …` | functor argument | `[A: Show]` | `<T: Show>` | `[Show α]` |
| Namespace | `module M where` | `module M = struct … end` | `object M` | `mod m { … }` | `namespace M … end M` |
| Bring into scope | `import M` | `open M` | `import M.*` | `use m::*;` | `open M` |

`Show` is a stand-in; Lean's own classes for this job are `ToString` and
`Repr`. The unbiased sum that Haskell calls `Either` also exists in Lean as
`Sum α β`, written `α ⊕ β`, with constructors `inl` and `inr`; `Except` is
the one with a `Monad` instance for errors, and its error type comes first.
In Lean a namespace is not tied to a file: `import` loads a file, `open`
shortens names.

### Sum types and matching

The same small program in each language:

```haskell
data Shape = Circle Double | Rect Double Double

area :: Shape -> Double
area (Circle r) = pi * r * r
area (Rect w h) = w * h
```

```ocaml
type shape = Circle of float | Rect of float * float

let area = function
  | Circle r -> Float.pi *. r *. r
  | Rect (w, h) -> w *. h
```

```scala
enum Shape:
  case Circle(r: Double)
  case Rect(w: Double, h: Double)

def area(s: Shape): Double = s match
  case Shape.Circle(r) => math.Pi * r * r
  case Shape.Rect(w, h) => w * h
```

```rust
enum Shape { Circle(f64), Rect(f64, f64) }

fn area(s: &Shape) -> f64 {
    match s {
        Shape::Circle(r) => std::f64::consts::PI * r * r,
        Shape::Rect(w, h) => w * h,
    }
}
```

```lean
inductive Shape where
  | circle (r : Float)
  | rect (w h : Float)
deriving Repr

def Shape.area : Shape → Float
  | .circle r => 3.14159 * r * r
  | .rect w h => w * h

def describe (s : Shape) : String :=
  match s with
  | .circle _ => "round"
  | .rect w h => if w == h then "square" else "oblong"

#eval (Shape.rect 2 3).area
#eval describe (.circle 1)
```

```text
6.000000
"round"
```

Three things in the Lean version need comment. Constructors live in the
type's namespace (`Shape.circle`), as in Scala and Rust, and a leading dot
lets the expected type supply that namespace. Defining `Shape.area` in the same
namespace makes `s.area` work on any `s : Shape`, which is how Lean gets
method-call syntax without methods. And `match` arms have no guards, unlike
all four languages above: a condition goes in the arm's body.

> **Dudley sees spots**
>
> “Excuse me. You’ve moved the dot.”
>
> He means `.circle` in `describe (.circle 1)` and `.area` in
> `(Shape.rect 2 3).area`.
>
> Cover up `.circle 1`. What has to fit in the gap? A `Shape`, because
> that’s what `describe` takes. That gives Lean a place to look for
> `circle`. Now cover up `.area`. The expression to its left already has
> type `Shape`. That gives Lean a place to look for `area`.
>
> “One takes its hint from the empty chair,” he says. “The other from
> the gentleman sitting in it.”

Structures, an error monad, and a class with a conditional instance:

```lean
structure Point where
  x : Float
  y : Float
deriving Repr

def p : Point := { x := 1.0, y := 2.0 }

#eval { p with y := 5.0 }

def parseAge (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"not a number: {s}"

def addAges (a b : String) : Except String Nat := do
  let x ← parseAge a
  let y ← parseAge b
  return x + y

#eval addAges "40" "2"
#eval addAges "40" "two"

class Describable (α : Type) where
  describe : α → String

instance : Describable Bool where
  describe b := if b then "yes" else "no"

instance [Describable α] : Describable (List α) where
  describe xs := ", ".intercalate (xs.map Describable.describe)

def shout [Describable α] (x : α) : String :=
  (Describable.describe x).toUpper

#eval shout [true, false]
```

```text
{ x := 1.000000, y := 5.000000 }
Except.ok 42
Except.error "not a number: two"
"YES, NO"
```

### Lambdas and pipelines

```haskell
map (\x -> x + 1) xs              -- or (+ 1)
length . filter even $ xs
```

```ocaml
List.map (fun x -> x + 1) xs
xs |> List.filter (fun x -> x mod 2 = 0) |> List.length
```

```scala
xs.map(x => x + 1)                // or _ + 1
xs.filter(_ % 2 == 0).length
```

```rust
xs.iter().map(|x| x + 1)
xs.iter().filter(|x| *x % 2 == 0).count()
```

```lean
def xs := [1, 2, 3, 4]

#eval xs.map (fun x => x + 1)                         -- or (· + 1)
#eval xs.filter (· % 2 == 0) |>.length                -- method chain
#eval xs |> List.filter (· % 2 == 0) |> List.length   -- ML's |>
#eval List.length <| List.filter (· % 2 == 0) xs      -- Haskell's $
#eval (List.length ∘ List.filter (· % 2 == 0)) xs     -- Haskell's .
```

```text
[2, 3, 4, 5]
2
2
2
2
```

The centered dot `·` (typed `\.`) marks the hole in a section; `∘` is typed
`\o`. `x |>.f` is `x.f` with pipeline precedence.

## If you come from Haskell

Lean will look like Haskell with different keywords, and that resemblance is
where the traps are.

- **Strict, not lazy.** `where` and `let` exist, but a binding is not a
  thunk. Infinite structures, `fix`-style definitions, and guarded
  corecursion are out, both because evaluation is eager and because the
  termination checker rejects them. Laziness is explicit: `Thunk α`.
- **`:` is typing and `::` is cons**, the reverse of Haskell.
- **Totality.** `head` on a list has no honest total type, so the library
  offers `head?` (returns `Option`), `head!` (panics), `headD` (takes a
  default), and `head` (takes a proof that the list is non-empty). You will
  see this family of suffixes everywhere.
- **Kinds are types.** `Type` plays the role of `Type` (formerly `*`), and
  `List : Type → Type` is an ordinary function type. GHC has `Type :: Type`;
  Lean has `Type : Type 1`. Most of what you reach for `GADTs`,
  `TypeFamilies`, `DataKinds`, and singletons to do is done with ordinary
  functions and indexed families.
- **Instances are not globally coherent.** An instance is a named
  definition. Two instances of one class at one type may coexist, instances
  can be local or scoped to a namespace, and there is no orphan rule. Do not
  design APIs that rely on "the" `Ord` instance being unique.
- **`return` is control flow.** In a `do` block it exits the block early.
  The function is `pure`. `>>=`, `<$>`, and `<*>` keep their names; `$` is
  `<|`, `.` is `∘`, and `\x ->` is `fun x =>`.
- **Different defaults for numbers and text.** A literal is a `Nat`, `Int`
  is unbounded like `Integer`, and `String` is a packed UTF-8 array, not a
  list of `Char`.
- **Declaration order matters.** A definition can use only what precedes it
  in the file; mutual recursion needs a `mutual` block. There is no
  `newtype`, and none is needed: a structure with one field is represented
  as that field at run time.

## If you come from OCaml or Standard ML

If you write F#, start here too. Your familiar `|>` works in Lean.
Try `[0, 1, 2] |> sum` in the file from the opening experiment. The
place to slow down is the first recursive function that Lean questions,
even though you've written its twin many times.

The evaluation model is yours already. The differences are purity, the
module system, and how much the type checker infers.

- **No effects outside monads.** There is no `ref`, no `raise`, and no
  printing in a function whose type does not say so. Mutable cells are
  `IO.Ref` or `ST.Ref`; exceptions are `throw` and `try … catch` inside a
  monad that supports them. `let mut` in `do` recovers the imperative style
  for local state.
- **No ML modules.** Namespaces organize names and nothing more. The work of
  signatures and functors is split between type classes (for canonical
  structure) and structures whose fields may be types (for explicit,
  first-class structure). Since a structure can contain types and a function
  can take and return structures, a functor is a function.
- **Type application is prefix.** `List Nat`, not `nat list`; type variables
  are `α β` or any identifier, not `'a`.
- **Constructors are curried functions.** `Shape.rect 2 3` takes two
  arguments, `Shape.rect 2` is a function, and by convention constructors
  are lower-case while types are capitalized.
- **Inference is not Hindley-Milner.** Local `let` bindings are not
  generalized, and top-level definitions conventionally carry full
  signatures. In exchange, overloading works: `+` is the same operator on
  `Nat`, `Int`, and `Float`, with no `+.`.
- **Equality is not built in.** `==` needs a `BEq` instance, usually from
  `deriving BEq`. SML programmers can read `[BEq α]` as the explicit form of
  an equality type variable `''a`. The single `=` is a proposition.
- **Recursion is checked.** `def` is recursive without `rec` (a local
  function needs `let rec`), but each recursive definition must be shown to
  terminate, and an inexhaustive `match` is an error where OCaml warns.
- **Integers are unbounded.** `Nat` and `Int` never overflow; use `UInt64`
  and friends when you want machine arithmetic.

OCaml's GADTs correspond to Lean's indexed families, and labeled and
optional arguments have equivalents: any argument can be passed by name as
`(x := v)`, and a binder can carry a default, as `steps` did in `collatz`.

## If you come from Scala

Lean has the Scala 3 feature list with the object system removed.

- **No subtyping.** There is no `Any`, no variance, no upper or lower
  bounds. A structure can `extend` another, which gives it the parent's fields
  and a projection to the parent, and coercions insert conversions
  where the types demand them, but a `List Dog` is never a `List Animal`.
- **No objects.** `x.f y` is syntax for `T.f x y`, where `T` is the type of
  `x`. Any function you define in a type's namespace becomes callable this
  way, as with Scala's extension methods.
- **Two kinds of implicit.** Scala's `using` parameters are Lean's
  instance-implicit arguments, written `[Monad m]`, and a `given` is an
  `instance`. Lean's *implicit* arguments, in braces, are a different
  thing: arguments filled by unification, as Scala infers type parameters.
  Implicit conversions correspond to the `Coe` classes.
- **Higher kinds need no ceremony.** `F[_]` is `(f : Type → Type)`.
- **`for` is a loop.** Scala's `for … yield` comprehension corresponds to
  Lean's `do` with `←`. Lean's `for x in xs do` is an imperative loop inside
  a monad: it produces no value, and its results leave through `let mut`
  variables or an early `return`.
- **Effects are tracked.** No exceptions escape a pure function and there
  is no `null`. `IO` is built into the language, with the role a library
  effect type such as Cats Effect's `IO` plays in Scala.
- **No JVM.** Programs compile to native code through C. Self tail calls
  become loops, and there is no `@tailrec` to verify that one did.
- **Matching is plainer.** There are no guards in arms and no custom
  extractors.

## If you come from Rust

You already think about who holds a reference. Lean makes the same facts
matter for speed and removes them from the type system.

- **No ownership, borrowing, or lifetimes in types.** Every value is
  immutable and reference-counted. Sharing is always allowed and never
  written; there is no `clone()`, no `&`, no `Box` for recursive types.
- **In-place mutation is an optimization you can rely on.** `arr.push x`
  mutates when `arr` is unshared and copies when it is not. Rust rejects the
  shared case at compile time; Lean accepts it and runs slower. The habit of
  keeping values uniquely referenced transfers directly.
- **`let mut` is local and pure.** It exists only inside `do` blocks and
  desugars to state passing. Nothing can alias it, and there is no `&mut`.
- **Traits are type classes.** `impl Show for T` is `instance : Show T`.
  There is no orphan rule and no coherence check. Associated types
  correspond to output parameters of a class. Inherent `impl` blocks
  correspond to functions in the type's namespace.
- **`Result<T, E>` is `Except ε α`**, with the error type first, and `?` is
  the `←` of `do`-notation in the `Except` monad. `Option` has lower-case
  `some` and `none`.
- **Integers are unbounded by default.** `Nat` cannot overflow, and `a - b`
  on `Nat` truncates at zero silently where Rust's unsigned subtraction
  panics in debug builds. `UInt8` through `UInt64` and `USize` wrap.
- **Generics are not monomorphized as the compilation model.** Polymorphic
  code is compiled once over a uniform representation, with specialization
  applied as an optimization.
- **Macros share a name and little else.** Lean has `macro_rules`, also
  hygienic, but it extends the grammar itself: new syntax needs no `!` and
  can define new binding forms, operators, and commands.

Panics exist (`panic!`, `xs[i]!`), but the preferred way to rule out a
failure is to make the caller prove it cannot happen.

## If you come from Erlang or Elixir

Pattern matching, immutable data, and recursion as the loop are home ground.
The type system is the new country, and the concurrency model stays behind.

- **Everything is typed before it runs.** There is no dynamic fallback, and
  checking is not an optional pass in the manner of Dialyzer. A list holds one type of
  element; a tuple's type lists the type of each component.
- **Tagged tuples become inductive types.** `{:ok, v}` and `{:error, e}`
  are the constructors `.ok v` and `.error e` of `Except`. An atom used as a
  tag becomes a constructor of a type you declare, and the compiler then
  knows the full set of cases and insists that you handle each.
- **The type checker is also the proof checker.** Types can state that an
  index is in bounds or that two lists have equal length, and the compiler
  verifies it. This is where the book spends its effort.
- **Matching is weaker in places.** A variable may appear once in a pattern
  (no `{x, x}` to test equality), there are no guards, and there is no
  binary pattern syntax. Multiple function clauses are written as arms.
- **No processes.** No mailboxes, links, supervisors, or hot code loading.
  Lean has tasks that run on a thread pool, and `IO`. A crash is not a
  recovery strategy; errors are values in `Except` or exceptions in `IO`.
- **Server loops need a word.** A function that recurses forever by design
  fails the termination check. Mark it `partial`.
- **`|>` pipes into the last position.** `x |> f a` is `f a x`, where
  Elixir would give `f(x, a)`. `x |>.f a` puts `x` first when `f` lives in
  the namespace of `x`'s type.
- **Strings are UTF-8 `String` values**, like Elixir's binaries and unlike
  Erlang's charlists, and a `Char` is a Unicode scalar value.

Elixir programmers will find Lean's macros familiar in spirit: quotation,
unquoting (spelled `$x`), and hygiene by default.

## If you come from Clojure

Clojure's values and Lean's values agree: both are immutable and freely
shared. The disagreements are about when things are known.

- **Static types, closed data.** A map with keyword keys becomes a
  structure with declared fields; a value that may take several shapes
  becomes an inductive type. Nothing is open by default, and there is no
  `nil`: absence is `Option`, and a function must say in its type that it
  may return `none`.
- **Types do the work of specs, at compile time.** Where a spec or schema
  validates data when asked, a Lean type is checked before the program runs,
  and since the type checker is also a proof checker, a type can carry
  conditions as precise as a predicate.
- **The file replaces the REPL.** You get immediate feedback on every form,
  but there is no running image to redefine functions in. A name is defined
  once.
- **Strict collections.** `List.map` builds its whole result. There are no
  lazy sequences by default; pipelines over `Array` are the usual tool.
- **`Array` is a flat array, not a persistent vector.** It is copied on
  write when shared and mutated in place when not. Think of a transient
  that the runtime enters and leaves for you, based on the reference count.
- **Macros work on typed syntax, not lists.** Code is not data in the
  s-expression sense, but quotation and antiquotation exist, hygiene is
  automatic (no `x#`), and macros can add new surface syntax. `->` and `->>`
  correspond to `|>.` and `|>`.
- **Dispatch is static.** Protocols and multimethods give way to type
  classes, whose instances are chosen by the compiler from the types.
- **No `recur`.** Self tail calls compile to loops without a marker. Numbers
  are unbounded `Nat` and `Int` unless you ask for machine integers. State
  lives in `IO.Ref` or in a state monad.

## A few experiments

> **Dudley asks for a smaller table**
>
> “I’ve forgotten which language I’m coming from.”
>
> There’s a Haskell type signature in his notebook and an ML list on the
> facing page. He’s written `7 : []` and `7 :: Nat` in his Lean file.
>
> Keep the sevens. In Lean, `7 :: []` builds a list and `(7 : Nat)`
> tells Lean how to read the seven. Combine them in
> `#check ((7 : Nat) :: [])`. Now erase `:: []` and ask again. Which
> part of the answer went away?
>
> He folds the big table shut. On the back he writes `List`.

Try one in your scratch file. Pick whichever result you feel least sure of.

1. Evaluate `2 - 5`,
   `(2 - 5 : Int)`, and `2 ^ 100`. Then `#check` each of the three
   expressions and account for the types.
2. Evaluate `[1, 2, 3][7]` and read the error. It proposes four ways out;
   find the one that returns an `Option` and the one that can panic.
3. Remove `partial` from `collatz` and read the table in the error message.
   Which recursive call did Lean manage to justify, and by which argument?

## What to keep

- Lean is strict and pure; effects are in monads, laziness is `Thunk`.
- Functions must be total. `partial` opts out and makes the function opaque
  to proofs and types.
- Types are values. Polymorphism is passing a type; a dependent type
  mentions a value. Kinds are replaced by a hierarchy of universes.
- A proposition is a type in `Prop`, a proof is a value of it, and proofs
  are erased at run time.
- Definitional equality is what the checker computes for free; everything
  else needs a proof. `n + 0` reduces, `0 + n` does not.
- Binders come in three kinds: `(explicit)`, `{implicit}`, and
  `[instance-implicit]`. The elaborator fills in the last two.
- `:` is "has type", `::` is cons, `:=` defines, `=` is a proposition, `==`
  is a Boolean test.
- Literals default to `Nat`: unbounded, with truncating subtraction.
- `Array` updates in place when its reference count is one.
- `do` has `let mut`, `for`, and early `return`, and stays pure.
- Instances are named values with no global coherence.
- There is no REPL: `#eval` and `#check` in the editor are the interaction.
