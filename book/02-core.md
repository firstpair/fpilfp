# The Core Language

Try this before you read the section on numbers. In a fresh Lean file,
ask for `#eval 2 - 5 + 5`. If you have an answer in mind, write it in a
comment first. I like to keep my predictions around. Every so often the
comment turns out to describe a program in a different language.

Everything here runs in one file with no imports. You can skim familiar
syntax. The places to linger are the ones where Lean surprises you, even
if the surprise is a program it quietly accepts.

## Asking Lean Questions

A Lean file is a sequence of commands. Most commands add a definition to the environment. Those beginning with `#` ask a question and leave the environment alone; they stand in for the REPL that Lean does not have.

`#eval` compiles an expression and runs it:

```lean
#eval 1 + 2 * 5
#eval String.append "Hello, " "Lean"
#eval String.append "it is " (if 1 > 2 then "yes" else "no")
```

```text
11
"Hello, Lean"
"it is no"
```

Application is juxtaposition and associates to the left, as in ML and Haskell. `if … then … else` is an expression. There are no statements.

`#check` elaborates an expression and reports its type without running anything:

```lean
#check 1 + 2 * 5
#check String.append "Hello, "
```

```text
1 + 2 * 5 : Nat
"Hello, ".append : String → String
```

Functions are curried, so the partial application in the second line is a function `String → String`. The arrow is typed `\to` or `\r` in the editor, and the ASCII `->` means the same thing. Lean printed `String.append "Hello, "` back as `"Hello, ".append`, a notation explained under Structures below.

The third query is `#reduce`, which normalizes a term by the kernel's reduction rules rather than by running compiled code:

```lean
#reduce (fun (x : Nat) => x + 2) 1
#reduce fun (x : Nat) => x + 2
```

```text
3
fun x => x.succ.succ
```

The second line unfolded `+ 2` into two applications of the successor
constructor even with `x` still unknown. Use `#eval` to see what a program
does and `#reduce` to investigate what the type checker can compute.
Start small with `#reduce`. Try `#reduce "a" ++ "b"` once and you'll see
why.

### When Lean can't print the answer

Try leaving off the second argument here. Partial application worked a
moment ago, so there's every reason to expect it to work again.

```lean,nocheck
#eval String.append "it is "
```

```text
error: could not synthesize a `Repr` or `ToString` instance for type
  String → String
```

If you meant to make a function, you succeeded. Try asking for its type.
If you meant to make a greeting, give it the other argument.

```lean
#check String.append "it is "
#eval String.append "it is " "alive"
```

```text
"it is ".append : String → String
"it is alive"
```

The problem was the last step of `#eval`. It needs a way to display the
result. `Repr` and `ToString` are the type classes it looks for, the
counterparts of Haskell's `Show` and Rust's `Debug` and `Display`. Lean
has neither for arbitrary functions. Keep `#check` handy when a message
mentions one of these classes. The type can tell you what you built even
when Lean can't print the value.

### When arguments run

Evaluation is strict, as in OCaml, Scala, or Rust: a `let` or an argument is computed when it is reached. `if`, `&&`, and `||` evaluate only what they need, and explicit laziness is available through functions from `Unit` and the library type `Thunk`. Haskell programmers lose the idiom of building an infinite structure and taking a prefix.

## Numbers

Time to check that prediction. Read the second and third results
together. Which step decides whether you get back to `2`?

```lean
#eval 2 ^ 100
#eval 2 - 5
#eval 2 - 5 + 5
#eval 10 / 3
#eval 1 / 0
```

```text
1267650600228229401496703205376
0
5
3
0
```

A bare natural number literal defaults to `Nat`. `Nat` never overflows. Small values are machine words at run time and large ones switch to a bignum representation. Subtraction on `Nat` truncates at zero, so `2 - 5` is `0` and `2 - 5 + 5` is `5`. Division rounds down, and division by zero returns `0`. None of these throws, because a Lean function is total: `Nat → Nat → Nat` promises a `Nat` for every pair of inputs, and the library keeps the promise by picking a value. Theorems about subtraction and division then carry side conditions such as `k ≤ n` or `k ≠ 0` where the conventional value would matter.

To get integers, say so. A type ascription is written `(e : T)` and tells the elaborator what type to expect:

```lean
#eval (2 - 5 : Int)
#eval (2 - 5 : Int) + 5
#check (2 : Int) - 5
#eval (-7 : Int) / 2
#check -5
```

```text
-3
2
2 - 5 : Int
-4
-5 : Int
```

An ascription tells Lean which numbers you meant before any
arithmetic happens. In `(2 - 5 : Int)`, the `2` and the `5` are both
integers from the start. The mechanism is the `OfNat` type class,
the analogue of Haskell's `fromInteger`. Here ascribing one operand is enough.

Negation has no meaning on `Nat`, so `-5` alone elaborates as an `Int`. Integer division rounds so that the remainder is never negative, which is why `-7 / 2` is `-4`; `Int.tdiv` truncates toward zero as C does.

Now give the subtraction a type of its own. In each line the final
addition is on integers. Will the two lines agree?

```lean
#eval (3 - 5 : Int) + 4
#eval ((3 - 5 : Nat) : Int) + 4
```

```text
2
4
```

On the second line the inner ascription made the subtraction take place on `Nat`. Lean
converts the resulting zero to an integer. By then the damage is done.
If you got the same answer twice on paper, try putting `#check` in front
of each subtraction on its own. It's often the smallest expression in a
line that gives the game away.

> **Dudley requests an adjustment**
>
> “The answer is an integer either way. Where did my two dollars go?”
>
> Try the two accounts side by side. Dudley starts with three dollars
> and spends five. An account that allows debt shows −2. Deposit four
> and it shows 2. A counter of dollars left in his pocket stops at zero.
> Give him four and it reads 4.
>
> “If I convert the pocket count to an integer, can’t I recover the
> debt?”
>
> What would you recover if he’d spent six? Both histories left the same
> zero. The time to choose `Int` was before the subtraction.

`Float` is an IEEE 754 double. A literal with a decimal point is a `Float`, and the same overloading explains the next two lines:

```lean
#eval 1.2 - 2
#eval (10 : Float) / 3
#eval 1 == 1.0
```

```text
-0.800000
3.333333
true
```

In `1.2 - 2` the literal `1.2` forces `Float`, and `2` is then read as a `Float` too. Nothing was converted at run time. Had the operands been variables of types `Nat` and `Float`, the expression would not type check; Lean inserts a few coercions on its own (a `Nat` where an `Int` is expected, for one), and `Nat` to `Float` is not among them. Fixed-width types `UInt8` through `UInt64`, `Int8` through `Int64`, and `USize` exist for the cases where you want wrapping arithmetic.

Comparison has a wrinkle that belongs to [*Propositions, Proofs, and Indexing*](04-evidence.md) but shows up immediately:

```lean
#check 1 == 2
#check 1 < 2
#eval if 1 < 2 then "less" else "not less"
```

```text
1 == 2 : Bool
1 < 2 : Prop
"less"
```

`==` returns a `Bool`. `<`, `≤`, and `=` build a *proposition*, a value of type `Prop`, which is a statement that may have a proof rather than a bit. `if` accepts any proposition that Lean can decide by computation, so ordinary code reads the way you expect. Until [*Propositions, Proofs, and Indexing*](04-evidence.md), treat `1 < 2` in an `if` as a Boolean test and use `==` when you need a `Bool` value.

## Definitions

`def` introduces a name. Parameters go before the colon, the result type after it, and the body after `:=`:

```lean
def hello : String := "Hello"

def add1 (n : Nat) : Nat := n + 1

def maximum (n k : Nat) : Nat :=
  if n < k then k else n

#eval maximum (add1 4) 3
```

```text
5
```

Parameters that share a type can share a binder, as `(n k : Nat)` does. Definitions are not recursive unless they mention themselves, there is no `let rec` at top level to remember, and a definition can only refer to names defined above it in the file.

The parameter syntax is sugar for a `fun`. The same function can be written with everything after the colon:

```lean
def add1' : Nat → Nat := fun n => n + 1

#print maximum
```

```text
def maximum : Nat → Nat → Nat :=
fun n k => if n < k then k else n
```

`#print` shows a definition as Lean stores it. The two styles produce the same constant; the named-parameter style is preferred because the names appear in documentation, in error messages, and (later) in the types of other parameters.

`#check` has a display quirk. Given a bare constant it prints the signature with parameter names; given any other expression it prints an ordinary type. Parentheses are enough to switch:

```lean
#check maximum
#check (maximum)
#check maximum 3
```

```text
maximum (n k : Nat) : Nat
maximum : Nat → Nat → Nat
maximum 3 : Nat → Nat
```

### Types Are Expressions

In Haskell, OCaml, or Rust, types and terms are separate languages with separate syntax, and a `type` declaration lives in the first. Lean has one language. `Nat` is an expression whose type is `Type`, a function type is built by an operator on two such expressions, and a type synonym is an ordinary `def`:

```lean
#check Nat
#check Nat → Nat
#check Type

def Str : Type := String

def aStr : Str := "This is a string."
```

```text
Nat : Type
Nat → Nat : Type
Type : Type 1
```

`Type` has a type as well, `Type 1`, and so on upward. These are *universes*, and they exist to keep "the type of all types" from containing itself. They stay out of the way until you write a definition that quantifies over types in an unusual position; [*Functors, Applicatives, and Monads*](06-monads.md) takes them up.

`Str` works as a synonym because the elaborator unfolds definitions when it compares two types: to accept a string literal at type `Str`, it unfolds `Str`, finds `String`, and is satisfied. Try the same thing with numbers and it fails:

```lean,nocheck
def NaturalNumber : Type := Nat

def thirtyEight : NaturalNumber := 38
```

```text
error: failed to synthesize instance of type class
  OfNat NaturalNumber 38
numerals are polymorphic in Lean, but the numeral `38` cannot be used in a context where the expected type is
  NaturalNumber
due to the absence of the instance above
```

The literal `38` is overloaded, so Lean searches for an `OfNat` instance at the expected type. Instance search matches on the type as written and does not unfold a plain `def` to see what is underneath. There is an instance for `Nat` and none for `NaturalNumber`, and the search stops there. (String literals have a fixed type, so `Str` never triggered a search.)

Two repairs exist. You can ascribe the literal, `(38 : Nat)`, so that the search happens at `Nat` and the result is then compared against `NaturalNumber` by unfolding. Or you can declare the synonym with `abbrev`:

```lean
abbrev N : Type := Nat

def thirtyNine : N := 39
```

`abbrev` is `def` plus the `@[reducible]` attribute, which marks the name as one that every part of Lean, instance search included, should see through. The rule of thumb: `abbrev` for a true synonym, `def` when you want a new name that does not inherit the instances of the old one. A `def` synonym is still not a Haskell `newtype`, because the type checker will unfold it on demand; for a separate type, wrap the value in a structure.

## Structures

A structure is a product type with named fields:

```lean
structure Point where
  x : Float
  y : Float
deriving Repr

def origin : Point := { x := 0.0, y := 0.0 }

#eval origin
#eval origin.x
```

```text
{ x := 0.000000, y := 0.000000 }
0.000000
```

`deriving Repr` generates the display code `#eval` needs. `#eval` will try to derive it on the fly for a bare value if you leave it off, but a `List Point` would then fail to print, so write the clause.

The brace notation needs to know which structure it is building, and takes that from the expected type. With no expected type it gives up:

```lean,nocheck
#eval { x := 0.0, y := 0.0 }
```

```text
error: invalid {...} notation, expected type is not known
```

Lean does not search for "the structure that has fields `x` and `y`"; several might. Supply the type with an ascription, for which the braces have their own shorthand:

```lean
#eval ({ x := 1, y := 2 } : Point)
#eval { x := 1, y := 2 : Point }
```

```text
{ x := 1.000000, y := 2.000000 }
{ x := 1.000000, y := 2.000000 }
```

Functional update copies a structure with some fields replaced:

```lean
def zeroX (p : Point) : Point := { p with x := 0 }

#eval zeroX { x := 3, y := 4 }
```

```text
{ x := 0.000000, y := 4.000000 }
```

Behind the notation, the declaration created a namespace `Point` containing a constructor and one projection function per field:

```lean
#check Point.mk
#check (Point.x)
#check Point.mk 1.5 2.8
```

```text
Point.mk (x y : Float) : Point
Point.x : Point → Float
{ x := 1.5, y := 2.8 } : Point
```

The constructor is called `mk` unless you name it by writing `name ::` on the line before the first field. Fields may have default values, which the brace notation fills in when you omit them:

```lean
structure Point3 where
  point ::
  x : Float
  y : Float
  z : Float := 0
deriving Repr

#check Point3.point
#eval ({ x := 1, y := 2 } : Point3)
```

```text
Point3.point (x y z : Float) : Point3
{ x := 1.000000, y := 2.000000, z := 0.000000 }
```

### Dot Notation Is a Namespace Lookup

`origin.x` looks like field access, and for fields it is. The rule behind it is more general and you will use it constantly. When `e` has type `T …` and you write `e.f`, Lean looks for a function named `T.f` and calls it with `e` as an argument. `Point.x` is such a function. So is anything you add to the namespace yourself, and so are the library's functions on built-in types:

```lean
def Point.add (p q : Point) : Point :=
  { x := p.x + q.x, y := p.y + q.y }

#eval origin.add { x := 1, y := 2 }
#eval "abc".append "def"
#eval [1, 2, 3].length
#eval (3 : Nat).succ
```

```text
{ x := 1.000000, y := 2.000000 }
"abcdef"
3
4
```

No method table or trait is involved. `"abc".append "def"` is `String.append "abc" "def"`, resolved at compile time from the type of the receiver. Anyone can add a function to the `String` namespace from any file by naming it `String.something`, and it becomes available with a dot. The convention this produces: functions about a type live in the type's namespace and are called postfix.

The receiver does not have to be the first parameter. It fills the first explicit parameter whose type is the namespace's type:

```lean
def Point.modifyBoth (f : Float → Float) (p : Point) : Point :=
  { x := f p.x, y := f p.y }

#eval origin.modifyBoth Float.exp
```

```text
{ x := 1.000000, y := 1.000000 }
```

Here `origin` became `p`, the second parameter, and `Float.exp` became `f`. One caution on syntax: `3.succ` does not parse, since the lexer sees the start of a decimal. Parenthesize numeric receivers.

> **Dudley orders à la carte**
>
> Dudley has copied `origin.modifyBoth Float.exp` as
> `Point.modifyBoth origin Float.exp`. He checks the spelling twice.
>
> Write the two slots of `Point.modifyBoth` on a napkin. The first wants
> a function on floats. The second wants a point. Which slot could
> possibly take `origin`?
>
> “The second. So the longhand is `Point.modifyBoth Float.exp origin`.
> Could I order the first half now and decide on a point after lunch?”
>
> Ask `#check Point.modifyBoth Float.exp`. The remaining job takes a
> point and returns a point. That’s a function you could hand straight
> to `map`.

### Exercises

1. Predict the output of `#eval 3 - 5 + (4 : Int)` and of `#eval (3 - 5 : Nat) + (4 : Int)`, then check. Explain the difference in terms of where each literal's type is decided.
2. Define `def Celsius : Type := Float`, then try `def boiling : Celsius := 100.0` and `def freezing : Celsius := 0`. Read the errors, and fix the definitions twice: once without changing `Celsius`, once by changing a single keyword.
3. Define a structure `RectangularPrism` with three `Float` fields and a function `RectangularPrism.volume`, and call it with dot notation. Then define `scale (k : Float) (r : RectangularPrism) : RectangularPrism` inside the same namespace and call it as `r.scale 2`.
4. What does `#check Point.mk 1` print? What does `#eval Point.mk 1` print, and why are the two answers so different?

## Inductive Types and Pattern Matching

Sum types and recursive types are declared with `inductive`:

```lean
inductive Sign where
  | pos
  | neg
deriving Repr

def Sign.flip (s : Sign) : Sign :=
  match s with
  | .pos => .neg
  | .neg => .pos

#eval Sign.pos.flip
```

```text
Sign.neg
```

The constructors live in the type's namespace: they are `Sign.pos` and `Sign.neg`, and a bare `pos` is an unknown identifier unless you `open Sign`. That keeps two types with a `none` or a `leaf` constructor from colliding, at the cost of longer names. The leading-dot form `.pos` recovers the brevity. Wherever the expected type is known to be `Sign`, in a pattern or in an expression, `.pos` means `Sign.pos`.

A `match` must cover every case, and Lean names the ones you missed:

```lean,nocheck
def Sign.toInt (s : Sign) : Int :=
  match s with
  | .pos => 1
```

```text
error: Missing cases:
Sign.neg
```

This is an error, not a warning, for the same reason `1 / 0` returns a value: a function of type `Sign → Int` has to produce an `Int` for every `Sign`.

### A Function That Returns a Type

Since types are expressions, a `match` can produce one. Here is a function from signs to types, and a second function whose return type is computed by the first:

```lean
def SignedThree (s : Sign) : Type :=
  match s with
  | .pos => Nat
  | .neg => Int

def three (s : Sign) : SignedThree s :=
  match s with
  | .pos => (3 : Nat)
  | .neg => (-3 : Int)

#check three
#check three .neg
#eval (three .neg : Int)
```

```text
three (s : Sign) : SignedThree s
three Sign.neg : SignedThree Sign.neg
-3
```

The signature of `three` uses the name `s` of its parameter in the result type. This is the reason parameters are named in signatures: later types may depend on earlier values. Inside each arm of the `match`, Lean knows which constructor `s` is, reduces `SignedThree s` to `Nat` or to `Int`, and checks the arm against that. The ascription in the last line succeeds because `SignedThree .neg` computes to `Int` during type checking. This is `#reduce`'s evaluator at work inside the elaborator.

No type class, GADT, or type family was involved; it is a function and a `match`. [*Programming with Dependent Types*](08-dependent.md) builds on this.

### Recursive Types

Constructors may take arguments, including values of the type being defined. The library's natural numbers are declared this way, shown here in a namespace so as not to shadow the real ones:

```lean
namespace Peano

inductive Nat where
  | zero : Nat
  | succ (n : Nat) : Nat

end Peano

#check Peano.Nat.succ
```

```text
Peano.Nat.succ (n : Peano.Nat) : Peano.Nat
```

A constructor's arguments can be written as named binders, as a function type after a colon (`| succ : Nat → Nat`), or omitted when there are none. The built-in `Nat` has this definition as far as the logic is concerned. The compiler replaces it with machine integers and bignums, so the unary representation costs nothing at run time.

Patterns on `Nat` may use the constructors or the friendlier literal and `+` forms:

```lean
def isZero (n : Nat) : Bool :=
  match n with
  | Nat.zero => true
  | Nat.succ _ => false

def pred (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => k
```

`k + 1` as a pattern means `Nat.succ k`. Haskell removed `n + k` patterns; in Lean they are the normal way to write recursion on numbers. The literal must be on the right, because `k + 1` unfolds to `succ k` by the definition of addition, while `1 + k` is a function call that pattern matching cannot invert.

## Recursion Must Terminate

A recursive definition needs no keyword:

```lean
def even (n : Nat) : Bool :=
  match n with
  | 0 => true
  | k + 1 => not (even k)

#eval even 10
```

```text
true
```

Lean accepted `even` because the recursive call is on `k`, a piece of the argument `n` exposed by pattern matching. This is *structural recursion*, and Lean checks it by translating the definition into the recursor that every inductive type is born with. A call on anything that is not syntactically a sub-piece of an argument needs another justification.

### When Lean asks whether a loop will stop

Here is division by repeated subtraction. Trace `div 5 2` on paper and
try to find an input that gets it into trouble. The error message makes
a good second hint.

```lean,nocheck
def div (n k : Nat) : Nat :=
  if n < k then 0 else 1 + div (n - k) k
```

```text
error: fail to show termination for
  div
with errors
failed to infer structural recursion:
Not considering parameter k of div:
  it is unchanged in the recursive calls
Cannot use parameter n:
  failed to eliminate recursive application
    div (n - k) k


failed to prove termination, possible solutions:
  - Use `have`-expressions to prove the remaining goals
  - Use `termination_by` to specify a different well-founded relation
  - Use `decreasing_by` to specify your own tactic for discharging this kind of goal
k n : Nat
h✝ : ¬n < k
⊢ n - k < n
```

The message has two halves, one for each strategy Lean tried. First it looked for a parameter to recurse on structurally: `k` never changes, and `n - k` is not a sub-term of `n`. Then it fell back to *well-founded recursion*, which accepts any call whose argument is smaller by some measure, provided that can be proved. The last three lines are the proof it could not finish. Knowing only that `n < k` is false, show `n - k < n`.

Try `k = 0`. The last line asks for `n - 0 < n`. And indeed, `div 5 0`
would call `div 5 0` again. You can stop reading the error here. We've
caught a real bug.

If you're unsure whether a recursive function will finish, give it a
budget. Spend one unit each time you look at the arguments and return
`none` when the budget runs out. Lean can see that the budget shrinks.

```lean
def divFuel (n k : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    if n < k then some 0
    else (divFuel (n - k) k fuel).map (· + 1)

#eval divFuel 5 2 3
#eval divFuel 5 0 100
#eval divFuel 5 2 2
```

```text
some 2
none
none
```

`.map (· + 1)` adds one to a successful answer and leaves `none` alone.
The last two calls both give `none`. Try increasing their budgets.
The last call needed one more look, at `1 < 2`. No budget would have
saved the middle call. Running out of patience tells us surprisingly
little about a loop.

> **Dudley counts the visits**
>
> “I divided five by two. Two subtractions. You’ve charged me for
> three.”
>
> Keep a finger on the fuel argument. With two units left, we see 5 and
> call again on 3. With one left, we see 3 and call again on 1. With
> none left, the first arm returns `none`. We never even ask whether 1
> is smaller than 2.
>
> “Give me one more.”
>
> Now that last visit returns `some 0`. Each waiting `map` adds one on
> the way home. First `some 1`, then `some 2`.
>
> He amends the heading in his ledger from *Subtractions* to *Visits*.

Lean insists on termination because of what types are allowed to contain. `SignedThree s` showed a type with a function call in it, and the type checker ran that function. If definitions could loop, type checking could loop. Worse, Lean's types double as logical statements, and a non-terminating definition is an inconsistent axiom. Were `def bad (n : Nat) : Nat := bad n + 1` accepted, the equation `bad 0 = bad 0 + 1` would hold by definition, `0 = 1` would follow by arithmetic, and from there every statement has a proof. So every `def` denotes a total mathematical function, and the equations you write for it are true.

For the original function we still want an answer without a budget. Often you can rearrange a definition so that the recursive call works on part of the input. You can also mark a function `partial`. Lean then compiles it as written and hides its body from the logic so that it can do no harm there. [*Programs, IO, and Lake*](03-programs.md) uses this for loops that read input. Or supply the measure and the proof with `termination_by` and `decreasing_by`, covered in [*Programs, Proofs, and Performance*](10-performance.md), where `div` takes evidence that `k ≠ 0` and is accepted.

## Polymorphism

A polymorphic type takes its type parameters as arguments:

```lean
structure PPoint (α : Type) where
  x : α
  y : α
deriving Repr

def natOrigin : PPoint Nat := { x := 0, y := 0 }

#check PPoint
```

```text
PPoint (α : Type) : Type
```

Type variables are conventionally Greek, typed `\a`, `\b`, `\g`; any identifier works. `PPoint` on its own is a function from types to types, and `PPoint Nat` is an application of it, with the same syntax as any other application.

A polymorphic function also takes its type parameters as arguments. There is no separate quantifier and no separate type-application syntax, because there is no separate language of types:

```lean
def replaceX (α : Type) (p : PPoint α) (newX : α) : PPoint α :=
  { p with x := newX }

#check (replaceX)
#check replaceX Nat
#eval replaceX Nat natOrigin 5
```

```text
replaceX : (α : Type) → PPoint α → α → PPoint α
replaceX Nat : PPoint Nat → Nat → PPoint Nat
{ x := 5, y := 0 }
```

The type `(α : Type) → PPoint α → α → PPoint α` is a *dependent function type*: the argument is given a name, and the rest of the type mentions it. This is what `∀ a.` means in Haskell or `<T>` in Rust, with the quantified variable demoted to an ordinary first argument. Applying `replaceX` to `Nat` substitutes `Nat` for `α` in the remainder, as the second `#check` shows. `three` in the previous section had a type of the same shape, with a `Sign` in place of a type.

Passing `Nat` by hand at every call is tedious, since it can be read off from the other arguments. Curly braces declare an argument *implicit*: the caller omits it and the elaborator solves for it by unification.

```lean
def replaceX' {α : Type} (p : PPoint α) (newX : α) : PPoint α :=
  { p with x := newX }

#eval replaceX' natOrigin 5
#check @replaceX'
```

```text
{ x := 5, y := 0 }
@replaceX' : {α : Type} → PPoint α → α → PPoint α
```

This is the behavior you are used to from Hindley-Milner languages, reached by a different route: the type argument is still there, and you may still pass it. Prefixing a name with `@` makes every implicit argument explicit, and a named argument supplies one of them and leaves the others to inference:

```lean
#check @replaceX' Int
#check replaceX' (α := Int)
```

```text
replaceX' : PPoint Int → Int → PPoint Int
replaceX' : PPoint Int → Int → PPoint Int
```

Named arguments work for explicit parameters too, and are how you pin down a type when inference has too little to go on.

Finally, the binder itself can be dropped. If a signature mentions a name that is not bound anywhere, Lean adds an implicit parameter for it:

```lean
def replaceX'' (p : PPoint α) (newX : α) : PPoint α :=
  { p with x := newX }

#check @replaceX''
```

```text
@replaceX'' : {α : Type} → PPoint α → α → PPoint α
```

This feature is called *auto-bound implicit arguments*, and it gives signatures the look of ML or Haskell. Most code in this book relies on it. The cost is that a misspelled type name, `Strng` for `String`, also becomes a fresh type variable, and the error turns up later, at the first use that needed a real string. Some projects (Mathlib among them) switch the feature off with `set_option autoImplicit false` for that reason.

### Lists

Linked lists are an inductive type with one type parameter. Their definition in the library reads as follows, again fenced off in a namespace:

```lean
namespace Mine

inductive List (α : Type) where
  | nil : List α
  | cons : α → List α → List α

#check @List.cons

end Mine
```

```text
@List.cons : {α : Type} → α → List α → List α
```

The parameter `α` of the type became an implicit argument of each constructor. The real `List` has the notations you expect: `[]` for `nil`, infix `::` for `cons`, `[1, 2, 3]` for literals, and `++` for append.

```lean
def length (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | _ :: ys => length ys + 1

#eval length ["a", "b"]
#check (List.length)
```

```text
2
List.length : List ?m.1 → Nat
```

The `?m.1` in the last line is a *metavariable*, a hole the elaborator has not yet filled. `#check (List.length)` instantiated the implicit `α` with an unknown and nothing constrained it. You will see metavariables in error messages whenever Lean lacked the information to pick a type, and the fix is nearly always an ascription or a named argument.

`List` is the type for teaching and for small data. Lean's workhorse sequence is `Array`, written `#[1, 2, 3]`; its in-place updates are the subject of [*Programs, Proofs, and Performance*](10-performance.md).

## The Standard Small Types

The library's basic building blocks carry over from any typed functional language. The table gives the names; the paragraphs after it give the Lean-specific behavior.

| Type | Notation | Constructors | Elsewhere |
|---|---|---|---|
| `Option α` | | `none`, `some x` | `Maybe`, `option`, Rust's `Option` |
| `Prod α β` | `α × β` | `(a, b)`, i.e. `Prod.mk a b` | tuples |
| `Sum α β` | `α ⊕ β` | `Sum.inl a`, `Sum.inr b` | `Either`, `Result` without the bias |
| `Unit` | | `()`, i.e. `Unit.unit` | `()`, `unit` |
| `Empty` | | none | `Void`, Rust's `!` |

### `Option`

`Option` replaces null. `none` and `some` are exported to the top level, so they need no `Option.` prefix. The library's naming convention marks functions that return an `Option` with a trailing `?`, functions that crash on bad input with `!`, and leaves the plain name for a version that demands evidence the input is good:

```lean
#eval [1, 2, 3].head?
#eval ([] : List Int).head?
#eval [1, 2, 3][0]?
```

```text
some 1
none
some 1
```

The question mark is part of the name and has no syntactic meaning. (The third line is indexing with a `?`, one of four indexing forms covered in [*Propositions, Proofs, and Indexing*](04-evidence.md).)

The annotation on the empty list in the second line is required. Without it:

```lean,nocheck
#eval [].head?
```

```text
error: don't know how to synthesize implicit argument `α`
  @List.head? ?m.3 []
context:
⊢ Type ?u.3
error: don't know how to synthesize implicit argument `α`
  @List.nil ?m.3
context:
⊢ Type ?u.3
```

Read each one from the middle. `@List.nil ?m.3` is the term Lean built, with the implicit argument made explicit and a metavariable where the element type should be; the same unknown is reported once for the list and once for the call. "Don't know how to synthesize" means that unification finished and the hole was still open. A Hindley-Milner language would generalize here and print a polymorphic `none`; Lean has to run compiled code at one concrete type and print it with that type's `Repr` instance, and it has no type to use. `#eval none` fails the same way. Either the ascription above or `[].head? (α := Int)` settles it.

`Option (Option α)` distinguishes `none` from `some none`. Nullable types in other languages cannot.

> **Dudley has no forwarding address**
>
> “Surely `some none` is a rather elaborate way to say `none`.”
>
> The desk clerk keeps a file of tenants. Each card has a space for a
> forwarding address. Ask for Dudley’s card. The clerk finds it and the
> space is blank. Now ask for the card of his imaginary cousin.
>
> “Ah. You can still leave a note for me.”
>
> Give the address space type `Option String`. Looking up a card adds
> the outer `Option`. Write down the result if Dudley moves to Queens
> and remembers to fill in the card.
>
> He writes `some (some "Queens")`. The clerk would like a street.

### `Prod`, `Sum`, `Unit`, `Empty`

`Prod` is a structure with fields `fst` and `snd`. The type is written with `×` (`\x` or `\times`) and values with parentheses and commas. Both nest to the right, so a triple is a pair whose second component is a pair:

```lean
def sevens : String × Int × Nat := ("VII", 7, 4 + 3)

#eval sevens.2.1
#eval sevens.snd.fst
```

```text
7
7
```

Positional projections `.1` and `.2` work on any structure and mean "first field", "second field". There is no separate family of tuple types of each width, hence no `.3` on a triple. For anything you would name, define a structure.

`Sum` is the unbiased choice between two types, written `⊕` (`\oplus`), with constructors `inl` and `inr`:

```lean
def PetName : Type := String ⊕ String

def animals : List PetName :=
  [.inl "Spot", .inr "Tiger", .inl "Fifi", .inl "Rex", .inr "Floof"]

def howManyDogs (pets : List PetName) : Nat :=
  match pets with
  | [] => 0
  | .inl _ :: morePets => howManyDogs morePets + 1
  | .inr _ :: morePets => howManyDogs morePets

#eval howManyDogs animals
```

```text
3
```

Dog names go on the left and cat names on the right, a convention the types do nothing to enforce, which is the argument for declaring your own two-constructor inductive type instead. For error handling Lean uses a separate type, `Except ε α`, with constructors `error` and `ok`; it appears in [*Functors, Applicatives, and Monads*](06-monads.md).

`Unit` has the single value `()`. It is the result type of actions run for their effect and the argument type of thunks. `Empty` has no constructors. A total function into `Empty` can never be called, since it would have to return a value that does not exist, and a value of type `Empty ⊕ α` is certainly an `inr`. Because a `match` must cover all constructors and `Empty` has none, a match on it needs no arms; `nomatch` is the syntax for that:

```lean
def Empty.absurd (e : Empty) : α := nomatch e
```

### Inductive Types Lean Rejects

Two declarations that Haskell or OCaml would accept are errors in Lean. The first stores a type in a constructor, in the style of an existential:

```lean,nocheck
inductive Packed : Type where
  | pack : (α : Type) → α → Packed
```

```text
error: Invalid universe level in constructor `Packed.pack`: Parameter `α` has type
  Type
at universe level
  2
which is not less than or equal to the inductive type's resulting universe level
  1
```

A value of `Packed` contains a `Type`, so `Packed` is too big to be a `Type` itself; it would have to live in `Type 1`. This is the universe hierarchy doing its job. The usual fix is to make `α` a parameter of the type, `inductive Packed (α : Type)`, and the usual cause is having meant to do that all along. [*Programming with Dependent Types*](08-dependent.md) returns to universes of inductive types.

The second puts the type being defined to the left of an arrow in its own constructor:

```lean,nocheck
inductive MyType : Type where
  | ctor : (MyType → Int) → MyType
```

```text
error: (kernel) arg #1 of 'MyType.ctor' has a non positive occurrence of the datatypes being declared
```

The requirement is *strict positivity*: a recursive occurrence may be the result of a function stored in a constructor, never its argument. Without the restriction you can write a loop with no recursive definition at all. Given `ctor : (Bad → Bad) → Bad`, the non-recursive function `fun b => match b with | ctor f => f b`, wrapped in `ctor` and applied to itself, reduces to itself forever. This is the standard encoding of the untyped lambda calculus in Haskell, and it would defeat the termination checker of the previous section. The message comes from the kernel, the small trusted core that rechecks every definition, which is why it is terser than the others.

One more message in this family is common and harmless. Forgetting a type argument produces:

```lean,nocheck
def firstOrZero (xs : List) : Nat := 0
```

```text
error: type expected, got
  (List : Type ?u.2 → Type ?u.2)
```

`List` is a function from types to types and a parameter's annotation has to be a type. Haskell would call this a kind error. Lean has no kinds, only types of types, and says so.

## Strings and Characters

A `String` is Unicode text stored as UTF-8 bytes; a `Char` is one code point, written in single quotes. Haskell programmers should note that a string is not a list of characters, and that `++` works on both strings and lists.

```lean
#eval "abc" ++ "def"
#eval "abc".push 'd'
#eval "αβγ".length
#eval "αβγ".utf8ByteSize
#eval "abc".toList
```

```text
"abcdef"
"abcd"
3
6
['a', 'b', 'c']
```

`length` counts code points. Positions inside a string are byte offsets with their own type, so there is no `s[i]` on strings, and indexing by character number is a linear walk.

Operations that take a string apart return a `String.Slice`, a view into the original string with start and end positions (Rust's `&str` against `String`). Chained operations therefore allocate nothing until you ask for a fresh string with `copy`:

```lean
#check "small tortoiseshell".drop 6
#eval ("small tortoiseshell".drop 6).dropEnd 5
#eval (("small tortoiseshell".drop 6).dropEnd 5).copy
#eval "red admiral".dropEndWhile 'l'
#eval ("red admiral".dropEndWhile Char.isAlpha).copy
```

```text
"small tortoiseshell".drop 6 : String.Slice
tortoise
"tortoise"
red admira
"red "
```

A slice prints without quotes, which is the quickest way to notice you are holding one. The functions that search, such as `dropWhile` and `dropEndWhile`, are overloaded in their pattern argument: a `Char`, a `String`, or a predicate `Char → Bool` all work. That overloading is done with type classes, so leaving the pattern off produces the "don't know how to synthesize implicit argument" message from the previous section (the unknown is the type of the pattern), and passing something that is not a pattern produces a "failed to synthesize instance" message naming a class you have not met. Both mean: check the argument.

The slice API is recent and the string library is still moving; when a name in an older tutorial does not resolve, look in the `String.Slice` namespace or consult the reference manual.

## Conveniences

The language so far is enough to write anything. What follows is the notation that makes Lean code look the way it does in the wild. Each form is shorthand for something above.

### Pattern-Matching Definitions

When a function's first act is to `match` on its arguments, leave the arguments unnamed, put their types after the colon, and write the arms directly:

```lean
def halve : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => halve n + 1

#eval halve 11
```

```text
5
```

This is close to Haskell's equational style, with one set of arms instead of repeated heads. Parameters before the colon stay in scope and are not matched, so a definition can fix some arguments and match on the rest. The pattern `n + 2` is `succ (succ n)`; the structural recursion checker is content with a call on `n`.

### Matching on Several Values

`match` takes a comma-separated list of scrutinees, and each arm a comma-separated list of patterns:

```lean
def drop (n : Nat) (xs : List α) : List α :=
  match n, xs with
  | 0, ys => ys
  | _, [] => []
  | k + 1, _ :: ys => drop k ys

def zip : List α → List β → List (α × β)
  | x :: xs, y :: ys => (x, y) :: zip xs ys
  | _, _ => []

#eval zip [1, 2, 3] ["a", "b"]
```

```text
[(1, "a"), (2, "b")]
```

> **Dudley is short a saucer**
>
> “Three cups. Two saucers. Where did the third cup go?”
>
> Run the last call of `zip` by itself. After two pairs, the arguments
> are `[3]` and `[]`. The first arm needs a head on *both* lists. The
> second returns `[]`. The two calls waiting for it each put a pair in
> front.
>
> “Could I get back the two lists with a function that pulls the pairs
> apart?”
>
> Change `[1, 2, 3]` to `[1, 2, 99]` and try again. What clue would the
> function have about which cup to return?

Do not substitute a match on a tuple, as you might in ML. It type checks, and for a non-recursive function it is fine, but the termination checker loses the thread:

```lean,nocheck
def sameLength (xs : List α) (ys : List β) : Bool :=
  match (xs, ys) with
  | ([], []) => true
  | (_ :: xs', _ :: ys') => sameLength xs' ys'
  | _ => false
```

```text
error: fail to show termination for
  sameLength
with errors
failed to infer structural recursion:
…
Cannot use parameter xs:
  failed to eliminate recursive application
    sameLength xs' ys'
…
Could not find a decreasing measure.
…
Please use `termination_by` to specify a decreasing measure.
```

Structural recursion needs `xs'` to be visibly a piece of `xs`. Here it is a piece of the first component of a freshly built pair, and the connection back to the parameter is gone. With `match xs, ys with` and the parentheses removed from the patterns, the definition is accepted.

### Local Definitions

`let` binds a local name, and may destructure with a pattern when the pattern cannot fail. A line break or a semicolon separates the binding from its body; there is no `in`.

```lean
def unzip : List (α × β) → List α × List β
  | [] => ([], [])
  | (x, y) :: xys =>
    let (xs, ys) := unzip xys
    (x :: xs, y :: ys)

#eval unzip [(1, "a"), (2, "b")]
```

```text
([1, 2], ["a", "b"])
```

A local definition that calls itself must be introduced with `let rec`. More idiomatic is a `where` clause after the body, which is the same thing written in the other order:

```lean
def reverse (xs : List α) : List α :=
  go xs []
where
  go : List α → List α → List α
    | [], acc => acc
    | y :: ys, acc => go ys (y :: acc)

#eval reverse [1, 2, 3]
#check @reverse.go
```

```text
[3, 2, 1]
@reverse.go : {α : Type u_1} → List α → List α → List α
```

Local functions are lifted to top-level definitions in the namespace of their parent, so `reverse.go` can be named from outside, which is how you will later state lemmas about helper functions. The `Type u_1` in the output is the auto-bound `α` again: left to choose, Lean made it polymorphic over universes too.

### What Inference Will and Won't Do

Lean's elaborator works by unification with the expected type flowing inward. It does not perform Hindley-Milner generalization, so you cannot write a top-level function bare and have the most general type come back.

Return types can be omitted when the body determines them, and so can the type of a non-function constant:

```lean
def sumAll (xs : List Nat) := xs.foldl (· + ·) 0

#check sumAll
```

```text
sumAll (xs : List Nat) : Nat
```

Parameter types cannot, as a rule:

```lean,nocheck
def identity x := x
```

```text
error: Failed to infer type of definition `identity`
error: Failed to infer type of binder `x`
```

An ML would answer `'a -> 'a`. Lean leaves `x` at an unsolved metavariable and stops, because it never generalizes on its own. Missing annotations on recursive functions and on anything involving numeric literals or dot notation fail in similar ways, sometimes with messages about metavariables in patterns that point nowhere near the cause.

The working convention is the one Haskell programmers follow by choice: write the full signature of every top-level definition, and let inference handle what is inside. When an error message contains `?m.` followed by a number, add an annotation before trying anything else.

### Anonymous Functions and `·`

`fun` takes one or more parameters, with optional types, and can match directly:

```lean
#check fun (x : Int) => x + 1
#check fun {α : Type} (x : α) => x
#check fun
  | 0 => none
  | n + 1 => some n
#eval [(1, 2), (3, 4)].map fun (a, b) => a + b
```

```text
fun x => x + 1 : Int → Int
fun {α} x => x : {α : Type} → α → α
fun x =>
  match x with
  | 0 => none
  | n.succ => some n : Nat → Option Nat
[3, 7]
```

`λ` is accepted in place of `fun` and rarely written. A `fun` as the last argument needs no parentheses, as the `map` call shows.

For short functions there is a placeholder syntax. A centered dot `·` (typed `\.`) inside parentheses turns the parenthesized expression into a function of that position:

```lean
#check (· + 1)
#check (· * 2 + ·)
#eval [1, 2, 3].map (· * 2)
#check ((· + 1), 2)
```

```text
fun x => x + 1 : Nat → Nat
fun x1 x2 => x1 * 2 + x2 : Nat → Nat → Nat
[2, 4, 6]
(fun x => x + 1, 2) : (Nat → Nat) × Nat
```

Several dots make a function of several arguments, in left-to-right order. The function extends to the nearest enclosing parentheses and no further, which the last line demonstrates: the inner parentheses captured the dot and the result is a pair containing a function. Operator sections in the Haskell sense do not exist; `(· + 1)` and `(1 + ·)` are how you write them.

### Pipelines

`f <| x` is `f x` with low precedence, Haskell's `$`. `x |> f` is the reverse, as in F#, OCaml, and Elixir. `x |>.f args` is the pipeline form of dot notation and is the one you will write most, since it chains namespace functions without nesting parentheses:

```lean
#eval [1, 2, 3] |>.map (· + 1) |>.reverse
#eval List.reverse <| List.map (· + 1) [1, 2, 3]
#eval (Nat.succ ∘ (· * 2)) 5
```

```text
[4, 3, 2]
[4, 3, 2]
11
```

Composition is `∘` (`\circ`), and applies right to left.

### Namespaces and `open`

Names are hierarchical and dot-separated. A `namespace … end` block prefixes everything defined inside it, and `open` brings a namespace's names into scope without the prefix:

```lean
namespace Geometry

def double (x : Nat) : Nat := x + x
def quadruple (x : Nat) : Nat := double (double x)

end Geometry

#check Geometry.quadruple

open Geometry in
#eval quadruple 3
```

```text
Geometry.quadruple (x : Nat) : Nat
12
```

`open … in` scopes the opening to a single command or expression. A plain `open Geometry` lasts until the end of the enclosing `section`, `namespace`, or file. Writing `def Point.add` as we did earlier is the one-definition form of a namespace block, and every `structure` and `inductive` opens a namespace of its own name whether or not you put anything in it.

Namespaces are not modules. They do not correspond to files, hide nothing, and can be reopened anywhere, including by code that does not own the type. Files and imports are a separate mechanism, described in [*Programs, IO, and Lake*](03-programs.md).

### `if let`

When only one constructor is interesting, `if let` saves a two-armed `match`, as in Rust and Swift:

```lean
inductive Inline where
  | lineBreak
  | string : String → Inline
  | emph : Inline → Inline
  | strong : Inline → Inline

def Inline.string? (inline : Inline) : Option String :=
  if let .string s := inline then some s else none

#eval (Inline.string "x").string?
```

```text
some "x"
```

The binding is written with `:=`, as in `let`, where Rust and Swift write `=`.

### Leading Dots and Or-Patterns

The leading dot from `Sign` is not specific to patterns or to constructors. Wherever the expected type is known to be `T …`, `.name` means `T.name`, whatever `T.name` is. Arms with the same right-hand side can share it, separated by `|`:

```lean
inductive Weekday where
  | monday | tuesday | wednesday | thursday | friday | saturday | sunday

def Weekday.isWeekend : Weekday → Bool
  | .saturday | .sunday => true
  | _ => false

def Weekday.first : Weekday := .monday

def condense : α ⊕ α → α
  | .inl x | .inr x => x

#eval (.first : Weekday).isWeekend
#check (.some 3 : Option Nat)
#eval condense (.inr "x" : String ⊕ String)
```

```text
false
some 3 : Option Nat
"x"
```

Lean elaborates the right-hand side once per alternative. It may therefore mention only variables that every alternative binds, and those variables may have a different type in each, provided the body makes sense at all of them. With no expected type, as in `#check .some 3`, a leading dot is an error.

### Anonymous Constructors

Angle brackets `⟨ ⟩` (typed `\<` and `\>`) build a value of any structure, or of any inductive type with a single constructor, by listing the constructor's arguments in order. They also work as patterns. Like the braces, they need the expected type:

```lean
def unitX : Point := ⟨1, 0⟩

def Point.norm1 : Point → Float
  | ⟨x, y⟩ => x.abs + y.abs

#eval (⟨1, 2⟩ : Nat × Nat)
#eval unitX.norm1
```

```text
(1, 2)
1.000000
```

```lean,nocheck
#eval ⟨1, 2⟩
```

```text
error: Invalid `⟨...⟩` notation: The expected type of this term could not be determined
```

Use field names when a structure has enough fields of the same type to mix up. The brackets earn their keep on small structures, and later on proofs, where the "structure" is a conjunction or an existential and the fields have no names worth writing.

> **Dudley insists on an introduction**
>
> “Two numbers in angle brackets. I’d have sworn that was a point.”
>
> Give `⟨1, 2⟩` the type `Point`. The constructor is `Point.mk` and the
> first number goes in `x`. Give it the type `Nat × Nat` instead. The
> constructor is `Prod.mk` and the first number goes in `fst`. Try
> projecting `.x` from each.
>
> Dudley looks at his failed `#eval`. “I asked Lean to tell me what I
> made, and it needs me to tell it which constructor to use.”
>
> He adds the type. “There. Now we can disagree about the coordinates.”

### String Interpolation

A string literal prefixed with `s!` evaluates expressions in braces and splices in the results:

```lean
#eval s!"three fives is {3 * 5}, and origin is {repr origin}"
```

```text
"three fives is 15, and origin is { x := 0.000000, y := 0.000000 }"
```

The spliced value must have a `ToString` instance. `deriving Repr` does not provide one, so a structure goes through `repr` first, as here; writing `{origin}` alone reports a failure to synthesize `ToString Point`. A function in the braces fails the same way, and as with `#eval` it usually means an argument is missing.

### Exercises

If you want to practice reading a message, start with the empty list
in the first exercise. If the termination checker has been on your mind,
try the second one. Keep both versions side by side while you work.

1. Write `List.last? : List α → Option α` as a pattern-matching definition and call it as `[1, 2, 3].last?`. Then evaluate `[].last?` and make the error go away in two different ways.
2. Write `take : Nat → List α → List α` with a simultaneous match so that Lean accepts the recursion as structural. `take 3 ["bolete", "oyster"]` should return both entries. Rewrite it to match on the pair `(n, xs)` and read the termination error to see which parameters Lean considered.
3. Write `Prod.switch : α × β → β × α` three times: with a tuple pattern, with `⟨ ⟩`, and with `.1` and `.2`. Use `#check @Prod.switch` to see the signature Lean inferred, including the universes of `α` and `β`.
4. Define a function `distribute : α × (β ⊕ γ) → (α × β) ⊕ (α × γ)` and its inverse. Constructor names can be written `.inl` and `.inr` throughout; find the one place, if any, where Lean needs more.
5. The function `def collatz (n : Nat) : Nat := if n ≤ 1 then 0 else if n % 2 == 0 then 1 + collatz (n / 2) else 1 + collatz (3 * n + 1)` is rejected. Find the goal Lean could not prove in the error message. Can you tell from the goal alone which recursive call it belongs to?
6. Without running anything, say which function each of `(· , ·)`, `(·.1)`, and `(Prod.fst ·)` denotes. Then `#check` each. One of them is an error; explain why the other two are not, and what the metavariables in their types stand for.
7. Declare `inductive Tree (α : Type) where | leaf | node : (Nat → Tree α) → Tree α` and `inductive Fn where | mk : (Fn → Nat) → Fn`. Lean accepts one of them. State the rule that separates them.

## What to keep

- `#eval` runs compiled code and must be able to print the result; `#check` gives a type; `#reduce` normalizes symbolically, as the type checker does. Evaluation is strict.
- Bare literals are `Nat`: arbitrary precision, subtraction stops at zero, division by zero is zero. Ascribe `(e : Int)` or `(e : Float)` to choose another type; an ascription directs elaboration and converts nothing.
- Functions are total. Missing cases are errors, and recursion must be structural unless you prove termination or mark the function `partial`. The reason is logical consistency: types can contain programs, and definitions are equations the logic trusts.
- Types are expressions of type `Type`. A synonym is a `def`, a type-level function is a function, and polymorphism is a function taking a type as an argument.
- `def` synonyms are unfolded by the type checker and not by instance search; `abbrev` is seen through by both.
- `(x : T)` is an explicit parameter, `{x : T}` an implicit one solved by unification, and an unbound name in a signature is bound implicitly for you. `@f` and `(x := v)` override.
- `e.f` with `e : T` means `T.f` with `e` as the first explicit argument of type `T`. Constructors, projections, and your own functions all live in the type's namespace; `.ctor` abbreviates a constructor when the type is known.
- `{ x := …, y := … }`, `⟨…, …⟩`, `.ctor`, `none`, and `[]` all depend on an expected type. "Don't know how to synthesize implicit argument" and any `?m.5` in a message mean Lean ran out of type information: add an ascription.
- Inductive types must be strictly positive and must fit in their universe.
- Write full signatures at top level. Lean does not generalize.
- Match several values with `match a, b with`, never on a tuple, when the function is recursive.
