# Programming with Dependent Types

Imagine you've asked a database for the names of four mountains.
You'd like a `List String` back. Add their elevations to the request
and you'd like a list of pairs instead. It would be pleasant if
changing the request were enough to change the result type, right
down to the types of the individual cells.

You already have a small example of a type that depends on a value.
In [*Propositions, Proofs, and Indexing*](04-evidence.md) the proof
we needed to get the snail out of a list mentioned the list itself.
A *dependent type* is a type whose description can mention a value
like that. This time we'll use the dependency to decide what data
comes back.

Haskell and OCaml have GADTs, Scala has match types and Rust has
const generics. If you've used any of those, keep an eye on how
little translation there is between the two jobs a number can do in
Lean. The `Nat` that turns up in a type is the very same `Nat` you
can add one to at run time.

The awkward part comes when two different calculations give the
same answer. We'll meet a perfectly good definition of append that
Lean refuses on both lines. By then you'll have the tools to find
out why.

## Types that depend on values

Let's start with a database small enough to have one entry, the
number three. You can order it in figures or in words. Read the
right-hand sides first, then see if you can guess what goes after
the colon.

```lean
def natOrStringThree (b : Bool) : if b then Nat else String :=
  match b with
  | true => (3 : Nat)
  | false => "three"

#check natOrStringThree
```

```text
natOrStringThree (b : Bool) : if b = true then Nat else String
```

The return type is an ordinary `if` expression that happens to produce a type. (Lean displays the condition as `b = true` because `if` takes a decidable proposition and the `Bool` is coerced to one.) In each arm of the `match`, `b` is replaced by the constructor that was matched, the `if` in the expected type reduces, and the arm is checked against `Nat` or against `String`. Matching on a value changed what type the right-hand side must have. That is the central mechanism of this chapter, and it is called *dependent pattern matching*.

The name `b` in `(b : Bool)` is what lets the return type refer to the argument. Written as a type, the signature is `(b : Bool) → if b then Nat else String`: a *dependent function type*, in which the binder names the argument for use to the right of the arrow. The plain arrow `Bool → Nat` is the special case where nobody uses the name. The same notation has been in every polymorphic signature so far: in `{α : Type} → α → α` the later types depend on the argument `α`. Polymorphism in Lean is dependency on an argument that happens to be a type.

The function that computes the type can have a name of its own:

```lean
abbrev NatOrString : Bool → Type
  | true => Nat
  | false => String

def three (b : Bool) : NatOrString b :=
  match b with
  | true => (3 : Nat)
  | false => "three"

example : Nat := three true
example : NatOrString true := 3
```

Both examples type-check because Lean evaluates `NatOrString true` to `Nat` when it compares the two types. The second also needs an `OfNat` instance for `NatOrString true`, and instance search finds the one for `Nat` only because `NatOrString` is an `abbrev`. With a `def` version in its place (call it `NatOrStringD`), the first example still passes and the second fails:

```text
failed to synthesize instance of type class
  OfNat (NatOrStringD true) 3
```

The rule from [*Type Classes*](05-classes.md) applies with more force here: the elaborator unfolds ordinary definitions when it checks that two types agree, but instance search unfolds only reducible ones. A function meant to be called in types should almost always be an `abbrev`, and should be defined by `match` on constructors so that it reduces as soon as the constructor is known. Until then it does not reduce at all: `NatOrString b` for a variable `b` is neither `Nat` nor `String`, and `(3 : Nat)` is rejected at that type. Lean does not try both cases for you; a `match` on `b` is how you tell it to.

### Dependent pairs

If a function's result type can depend on its argument, a pair's second component type can depend on its first. That is `Sigma`, written `(x : α) × β x` (the `×` is `\x` or `\times`; there is also the prefix spelling `Σ x : α, β x`):

```lean
def tagged : List ((b : Bool) × NatOrString b) :=
  [⟨true, (1 : Nat)⟩, ⟨false, "two"⟩]

def describe : (b : Bool) × NatOrString b → String
  | ⟨true, n⟩ => s!"the number {(n : Nat)}"
  | ⟨false, s⟩ => "the string " ++ s

#eval tagged.map describe
```

```text
["the number 1", "the string two"]
```

A list of dependent pairs is a heterogeneous list in which each element says what it is. Matching on the first component refines the type of the second, so `n` is a `Nat` and `s` a `String` in their arms. In Haskell this would be an existential type packed with a singleton tag; here the tag is the plain `Bool`.

Lean has three pair-like types that differ in what the second component is, and choosing among them comes up constantly:

| Type | Notation | Second component | Can a program take it apart? |
|---|---|---|---|
| `Sigma` | `(x : α) × β x` | data whose type depends on `x` | yes |
| `Subtype` | `{ x : α // p x }` | a proof of `p x` | yes; the proof is erased at run time |
| `Exists` | `∃ x, p x` | a proof of `p x` | no: the whole pair is a proof |

`Subtype`, introduced in [*Functors, Applicatives, and Monads*](06-monads.md), is a value together with evidence about it, and at run time it is the value alone. `∃ x, p x` lives in `Prop`, and [*Propositions, Proofs, and Indexing*](04-evidence.md) gave the consequence: a proof of it says that a witness exists without making it available to compute with. A program that matches on one to extract the witness is rejected with the message that `Exists.casesOn` "can only eliminate into `Prop`". When you need the witness at run time, return a `Subtype` or a `Sigma`.

## Indexed families

`List α` takes an argument, and every constructor builds a `List α` for the same `α`. An inductive type may also take arguments that differ from constructor to constructor. The standard first example is the list that knows its length:

```lean
inductive Vect (α : Type u) : Nat → Type u where
  | nil : Vect α 0
  | cons : α → Vect α n → Vect α (n + 1)
  deriving Repr

example : Vect String 2 := .cons "one" (.cons "two" .nil)
```

`α` is declared before the colon and is the same everywhere: it is a *parameter*. The `Nat` after the colon is an *index*: `nil` builds a vector at index `0`, and `cons` takes a vector at any `n` to one at `n + 1`. A type with indices is an *indexed family*, because it is better thought of as a collection of types, one per index value, each with its own set of usable constructors. `Vect String 0` has only `nil`. `Vect String 5` has only `cons`.

This is what Haskell and OCaml call a GADT. The Haskell rendering needs a second, promoted copy of the naturals to index with:

```haskell
data Vec (n :: Nat) a where
  VNil  :: Vec 'Z a
  VCons :: a -> Vec n a -> Vec ('S n) a
```

In Lean the index is the ordinary `Nat`, and `n + 1` is the ordinary addition.

Getting the index wrong is a type error like any other, even though `0` and `3` are not types: `Vect.nil` is rejected where a `Vect String 3` is expected. More instructive is what happens when the index is a variable:

```lean,nocheck
example : Vect String n := Vect.nil
```

```text
Type mismatch
  Vect.nil
has type
  Vect ?m.2 0
but is expected to have type
  Vect String n
```

No constructor produces a `Vect String n` for an unknown `n`. To build one you must first learn something about `n`, and you learn it by matching:

```lean
def Vect.replicate (n : Nat) (x : α) : Vect α n :=
  match n with
  | 0 => .nil
  | k + 1 => .cons x (replicate k x)

#eval Vect.replicate 3 "ho"
```

```text
Vect.cons "ho" (Vect.cons "ho" (Vect.cons "ho" (Vect.nil)))
```

In the first arm the expected type has become `Vect α 0`, in the second `Vect α (k + 1)`, and each now fits one constructor. If you replace the right-hand sides with `_`, Lean reports each refined goal:

```text
don't know how to synthesize placeholder
context:
α : Type u_1
n : Nat
x : α
k : Nat
⊢ Vect α (k + 1)
```

Working this way, with the type telling you what remains, is the normal mode of dependently typed programming. The type also rules out wrong programs that a `List` version would accept: a second `cons` in the recursive arm is an error, because a `Vect α (k + 1 + 1)` is not a `Vect α (k + 1)`.

### Impossible cases

Suppose you zip names with elevations. One list runs out and you
still have a mountain in hand. Do you drop it, invent a height or
report an error?

There's a fourth option. Ask the caller for two vectors of equal
length. Look for the two places the letter `n` occurs on the input
side of the type. Now try to draw a pair of inputs where only the
first vector is empty.

```lean
def Vect.zip : Vect α n → Vect β n → Vect (α × β) n
  | .nil, .nil => .nil
  | .cons x xs, .cons y ys => .cons (x, y) (zip xs ys)
```

Two arms, and Lean accepts the definition as total. The same two arms for `List` are rejected:

```lean,nocheck
def zipL : List α → List β → List (α × β)
  | [], [] => []
  | x :: xs, y :: ys => (x, y) :: zipL xs ys
```

```text
Missing cases:
[], (List.cons _ _)
(List.cons _ _), []
```

For `Vect` those cases cannot occur, and Lean works that out by unification. Each pattern's constructor has a declared result type, and Lean unifies that type's indices with the indices of the value being matched. The pattern `.nil` on the first argument forces `n` to be `0`. The second argument therefore has type `Vect β 0`, and trying `.cons` against it means unifying `0` with `m + 1`: two different constructors of `Nat`, which never unify. The case is impossible, so no arm is needed. If you write one anyway, it is a type error and not dead code:

```lean,nocheck
def Vect.zip : Vect α n → Vect β n → Vect (α × β) n
  | .nil, .nil => .nil
  | .nil, .cons y ys => .nil
  | .cons x xs, .cons y ys => .cons (x, y) (zip xs ys)
```

```text
Type mismatch
  cons y ys
has type
  Vect ?m.10 (?m.16 + 1)
but is expected to have type
  Vect β 0
```

> **Dudley locates the missing saucer**
>
> “I knew you’d eventually have to account for that cup.”
>
> Dudley draws our three cups and two saucers again. With lists, `zip`
> accepted the order and sent back two pairs. With vectors, what number
> can he write for `n` in `Vect.zip`?
>
> “Three, if you ask the cups. Two, if you ask the saucers.”
>
> He tries to write both in the one space provided. That’s where the
> missing case went. The order can’t be placed.
>
> “If I count a shipment when it arrives, I still have to compare the
> two counts.”
>
> Yes. Once you’ve established that they agree, everyone using
> `Vect.zip` gets the benefit.

Calling `zip` on vectors whose lengths are not known to agree fails at the call:

```lean,nocheck
def zipAny (xs : Vect α n) (ys : Vect β k) := Vect.zip xs ys
```

```text
Application type mismatch: The argument
  ys
has type
  Vect β k
but is expected to have type
  Vect (?m.14 xs ys) n
in the application
  xs.zip ys
```

The same reasoning removes `Option` from the functions that are partial on lists. A signature can demand a non-empty vector by its index, and then only `cons` can match:

```lean
def Vect.head : Vect α (n + 1) → α
  | .cons x _ => x

def Vect.tail : Vect α (n + 1) → Vect α n
  | .cons _ xs => xs

def Vect.map (f : α → β) : Vect α n → Vect β n
  | .nil => .nil
  | .cons x xs => .cons (f x) (map f xs)

def Vect.nth : Vect α n → Fin n → α
  | .cons x _, ⟨0, _⟩ => x
  | .cons _ xs, ⟨i + 1, h⟩ => xs.nth ⟨i, Nat.lt_of_succ_lt_succ h⟩
```

`Fin n` is the type of natural numbers below `n`: a `Nat` paired with a proof of the bound, treated in [*Programs, Proofs, and Performance*](10-performance.md). `Vect.nth` has no arm for `.nil` because a `Fin 0` would have to contain a number below zero, and Lean sees that as well. The type of `Vect.map` says something its `List` counterpart only documents: the output has as many elements as the input.

### The index is an ordinary argument

In `Vect.zip`, `n` is an implicit argument. Implicit means the elaborator fills it in; it does not mean erased. The length is there to be used:

```lean
def Vect.length (_ : Vect α n) : Nat := n

#eval (Vect.replicate 4 'x').length
```

```text
4
```

`Vect.length` returns its implicit argument without looking at the vector. In Haskell the type-level `n` does not exist at run time, and recovering it takes a type class or a singleton; here it was a `Nat` all along. Lean's compiler erases types and proofs and nothing else. An index of a data type such as `Nat` is passed like any other argument and stored like one: each `cons` cell of a `Vect` holds its `n` as a field.

Lengths can also be computed from run-time data, which is where `Sigma` comes back. A list converts to a vector whose length is an expression mentioning the list, and a filter must return its length with its result, because no caller can know it in advance:

```lean
def Vect.ofList : (xs : List α) → Vect α xs.length
  | [] => .nil
  | x :: xs => .cons x (ofList xs)

def Vect.filter (p : α → Bool) : Vect α n → (k : Nat) × Vect α k
  | .nil => ⟨0, .nil⟩
  | .cons x xs =>
    let ⟨k, ys⟩ := xs.filter p
    if p x then ⟨k + 1, .cons x ys⟩ else ⟨k, ys⟩

#check Vect.ofList [1, 2, 3]
#eval (Vect.ofList [1, 2, 3, 4, 5]).filter (· % 2 == 1)
```

```text
Vect.ofList [1, 2, 3] : Vect Nat [1, 2, 3].length
⟨3, Vect.cons 1 (Vect.cons 3 (Vect.cons 5 (Vect.nil)))⟩
```

`Vect.ofList` type-checks because `[].length` reduces to `0` and `(x :: xs).length` to `xs.length + 1`, which are the indices `nil` and `cons` produce. Keep that observation in mind: the definition was accepted because of how `List.length` happens to be written.

### Exercises

- Define `Vect.zipWith : (α → β → γ) → Vect α n → Vect β n → Vect γ n` and `Vect.unzip : Vect (α × β) n → Vect α n × Vect β n`. Add a deliberately wrong arm to each and read the error.
- Define `Vect.push : Vect α n → α → Vect α (n + 1)`, which adds an element at the end. Then try the result type `Vect α (1 + n)` and see which arm breaks.
- Define `Vect.drop : (n : Nat) → Vect α (k + n) → Vect α k` and `Vect.take : (n : Nat) → Vect α (k + n) → Vect α n`. Explain why the index is written `k + n` and not `n + k`. (The last section of this chapter gives the answer.)
- Write a function of type `(n : Nat) → List α → Option (Vect α n)`.

## Parameters, indices, and universe levels

The difference between a parameter and an index is a property of the declaration, with consequences for pattern matching and for which universe the type lives in.

A *parameter* is an argument that is identical in the result type of every constructor. An *index* is an argument that may differ. All parameters come before all indices. Arguments named before the colon are parameters, and Lean holds you to it:

```lean,nocheck
inductive Named (α : Type u) : Type u where
  | one : α → Named α
  | two : β → Named β
```

```text
Mismatched inductive type parameter in
  Named β
The provided argument
  β
is not definitionally equal to the expected parameter
  α
…
```

Arguments after the colon are candidates for indices, but Lean promotes a leading run of them to parameters when every constructor uses them uniformly. `#print` reports the outcome:

```lean
inductive AfterColon : Type u → Type u where
  | one : α → AfterColon α
  | two : β → β → AfterColon β

#print Vect
```

```text
inductive Vect.{u} : Type u → Nat → Type u
number of parameters: 1
constructors:
Vect.nil : {α : Type u} → Vect α 0
Vect.cons : {α : Type u} → {n : Nat} → α → Vect α n → Vect α (n + 1)
```

The "number of parameters" line is the fact to check when in doubt; `#print AfterColon` also says 1. `Eq`, the type behind `=`, reports two parameters, which leaves one index: in `a = b` the type and `a` are fixed, and `b` is an index that the single constructor `Eq.refl a : a = a` pins to `a`. Equality is an indexed family, and rewriting with an equation is pattern matching on it.

Two things follow from the distinction. The first concerns matching. A parameter is known and fixed before any match; an index is discovered by matching, through the unification described above. When you design a family, an argument that the constructors do not constrain should be a parameter, and you get that by putting it first.

The second concerns universes, and it makes "put it first" more than a matter of taste.

### Universe levels

[*Functors, Applicatives, and Monads*](06-monads.md) introduced universes: `Type : Type 1`, level variables such as the `u` in `Vect (α : Type u)`, and the uniform spelling `Sort`, in which `Prop` is `Sort 0` and `Type u` is `Sort (u + 1)`. It also gave the rule behind nearly every universe error in day-to-day programming: **an inductive type must live in a universe at least as large as that of every constructor argument's type**. (An inductive type declared in `Prop` is not held to this.) What remains is how the rule treats parameters and indices. Parameters are exempt, because a constructor does not store them: they are fixed by the type being built. A structure that stores a `Nat` is in `Type`. A structure that stores a type is not:

```lean,nocheck
inductive AnyVal : Type where
  | mk : (type : Type) → type → AnyVal
```

```text
Invalid universe level in constructor `AnyVal.mk`: Parameter `type` has type
  Type
at universe level
  2
which is not less than or equal to the inductive type's resulting universe level
  1
```

As before, the message counts in `Sort` levels, one higher than `Type` levels: the field's type `Type` lives in `Sort 2`, and the declared result `Type` is `Sort 1`. (Its "parameter" is this chapter's constructor argument.) Declaring the result as `Type 1` fixes it, and so does leaving the annotation off a structure, since Lean then infers the smallest level that works:

```lean
structure AnyVal where
  type : Type
  val : type

structure AnyValU where
  type : Type u
  val : type

#check AnyVal
#check AnyValU
#check [(⟨Nat, 3⟩ : AnyVal), ⟨String, "three"⟩]
```

```text
AnyVal : Type 1
AnyValU.{u} : Type (u + 1)
[{ type := Nat, val := 3 }, { type := String, val := "three" }] : List AnyVal
```

> **Dudley unpacks a parcel**
>
> “Both parcels have type `AnyVal`. May I add their contents?”
>
> Cover up the examples. Open one parcel, call it `a`, and write down
> what you know about `a.val`. Its type is `a.type`. With the other you
> get `b.val` of type `b.type`. Nothing on the outside promised the two
> types would agree.
>
> He uncovers the example. There’s a 3 in one and the word “three” in
> the other.
>
> “I see why I can put them on the same shelf. Now I want labels I can
> actually read. Something with a short list of possibilities.”
>
> Keep that request. It’s an excellent reason to invent a little
> universe.

Living in `Type 1` has practical consequences, because much of the library is written for `Type` alone. `IO : Type → Type`, so `IO AnyVal` is rejected for the reason `IO Type` was: `AnyVal` has type `Type 1` where `Type` is expected. Code that stores types in data tends to stay pure, or to store codes for types instead, which is the subject of the next section.

Now the connection to indices. An index value has to come from somewhere, and where it comes from is a constructor argument, usually an implicit one. `Vect.cons` takes `{n : Nat}`; `Nat : Type`, so there is no pressure on `Vect`'s level. An index that is itself a type is different:

```lean,nocheck
inductive Vect2 : Nat → Type u → Type u where
  | nil : Vect2 0 α
  | cons : α → Vect2 n α → Vect2 (n + 1) α
```

```text
Invalid universe level in constructor `Vect2.nil`: Parameter `α` has type
  Type u
at universe level
  u + 2
which is not less than or equal to the inductive type's resulting universe level
  u + 1
```

`α` is used uniformly, but it comes after the varying `Nat`, so it cannot be a parameter. As an index it becomes an implicit argument `{α : Type u}` of each constructor, and a constructor argument of type `Type u` pushes the family up to `Type (u + 1)`. With the arguments in the other order, `α` is a parameter and `Vect α n` sits in the same universe as `α`. A family that really is indexed by types, such as a heterogeneous list `HList : List Type → Type 1`, pays the extra level because it must.

## The universe design pattern

You cannot pattern match on a type. `Type` is open-ended, and a function `Type → String` has no cases to distinguish; this is what makes parametric polymorphism parametric. When a program needs to behave differently at different types, the usual tool is a type class. Dependent types supply a second tool, with different trade-offs: define a data type whose values *stand for* the types you care about, and a function that turns each value into the type it stands for.

```lean
inductive NatOrBool where
  | nat | bool

abbrev NatOrBool.asType : NatOrBool → Type
  | .nat => Nat
  | .bool => Bool

def decode (t : NatOrBool) (input : String) : Option t.asType :=
  match t with
  | .nat => input.toNat?
  | .bool =>
    match input with
    | "true" => some true
    | "false" => some false
    | _ => none

#eval decode .nat "42"
#eval decode .bool "42"
```

```text
some 42
none
```

The values of `NatOrBool` are called *codes*, the function `asType` decodes them, and the pair is called a *universe* (in the literature, a universe à la Tarski, to distinguish it from built-in universes like `Type`). `decode` takes a code as a run-time argument, matches on it, and in each arm the result type `Option t.asType` has been refined to `Option Nat` or `Option Bool`. Its return type is chosen by a value that could have been read from a file.

Codes are data, so they can be recursive, and functions over them can recurse over the structure of a type. Here is a universe of finite types, closed under pairs and functions:

```lean
inductive Finite where
  | unit : Finite
  | bool : Finite
  | pair : Finite → Finite → Finite
  | arr : Finite → Finite → Finite

abbrev Finite.asType : Finite → Type
  | .unit => Unit
  | .bool => Bool
  | .pair t1 t2 => asType t1 × asType t2
  | .arr dom cod => asType dom → asType cod
```

`Finite.asType (.arr .bool .bool)` is Lean's real function type `Bool → Bool`, not a stand-in for it. Every type in this universe has finitely many values, which makes an operation possible that no type class could offer for functions in general: listing all of them, and from that, deciding equality of functions by trying every argument.

```lean
def pairs (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map (x, ·)

mutual
  def Finite.enumerate (t : Finite) : List t.asType :=
    match t with
    | .unit => [()]
    | .bool => [true, false]
    | .pair t1 t2 => pairs t1.enumerate t2.enumerate
    | .arr dom cod => dom.functions cod.enumerate

  def Finite.functions (t : Finite) (results : List α) : List (t.asType → α) :=
    match t with
    | .unit => results.map fun r => fun () => r
    | .bool => (pairs results results).map fun (r1, r2) => fun
        | true => r1
        | false => r2
    | .pair t1 t2 =>
      (t1.functions (t2.functions results)).map fun f => fun (x, y) => f x y
    | .arr t1 t2 =>
      let base := results.map fun r => fun _ => r
      t1.enumerate.foldr
        (fun arg rest => (t2.functions rest).map fun more => fun f => more (f arg) f)
        base
end

def Finite.beq (t : Finite) (x y : t.asType) : Bool :=
  match t with
  | .unit => true
  | .bool => x == y
  | .pair t1 t2 => beq t1 x.fst y.fst && beq t2 x.snd y.snd
  | .arr dom cod => dom.enumerate.all fun arg => beq cod (x arg) (y arg)
```

`enumerate t` lists the values of the type coded by `t`, and `functions t results` lists every function from that type into a given list of results; they call each other, hence the `mutual` block, and both are structurally recursive on the code. The `arr` arm builds each higher-order function as a decision procedure that applies its argument `f` to each possible `arg` in turn and continues according to what comes back. The part to study is `Finite.beq`. In the `.bool` arm `x` and `y` are `Bool`s and `==` is found by instance search. In the `.arr` arm they are functions, and applying them type-checks because `t.asType` has reduced to a function type.

```lean
#eval Finite.beq (.arr .bool .bool) id (not ∘ not)
#eval Finite.beq (.arr .bool .bool) (fun _ => true) not
#eval (Finite.arr (.arr (.pair .bool .bool) .bool) .bool).enumerate.length
```

```text
true
false
65536
```

The match on the code is necessary. Asking instance search to do the job without it fails:

```lean,nocheck
def Finite.beq (t : Finite) (x y : t.asType) : Bool := x == y
```

```text
failed to synthesize instance of type class
  BEq t.asType
```

`t.asType` is stuck on the variable `t`, and instance search does not enumerate the constructors of `Finite` to see whether each would work. There could be infinitely many shapes, as there are here.

### Universes and type classes

A type class is open: anyone can add an instance for a new type later, and dispatch happens by instance search at compile time. A universe is closed: the set of types is fixed by the inductive declaration, and dispatch is a `match` on a code that you pass explicitly. The code plays the part that the instance dictionary plays for a class, with the difference that you can inspect it.

Reach for a universe when the set of types is fixed by something outside your program, such as a wire format or a database; when an operation makes sense only for that set, like `enumerate`; or when the choice of type is made at run time. Lean's exhaustiveness check then guarantees that every function over the universe handles every type in it, where a missing instance would surface only at some caller. In all other situations a type class is less work for you and for your users.

An instance declared as `instance {t : Finite} : BEq t.asType` is accepted and then does not fire where you want it: faced with `BEq (Bool → Bool)`, instance search would have to guess a `t` whose `asType` reduces to that, and it does not invert functions. Pass the code.

### Exercises

- Write `Finite.show : (t : Finite) → t.asType → String`. Print a function as its table of argument–result pairs, using `enumerate`.
- Add `Option` to `Finite`, and extend `asType`, `enumerate`, `functions` and `beq`. Lean's missing-case errors will list what is left to do.
- Define a universe `Fmt` of `printf`-style formats, with constructors `done`, `int rest`, `str rest` and `lit text rest`, and a function `Fmt.Args : Fmt → Type` that computes the type of the matching formatting function, so that `sprintf : (f : Fmt) → f.Args` takes exactly the arguments the format calls for. (You will want a helper with an accumulator.)

## Worked example: typed queries

We have two travel diaries, one for mountains and one for waterfalls.
The plan is to pick a mountain and a waterfall we can visit in a day.
We'll start with a less ambitious outing, a list of peaks above 500
meters.

This is a small version of the query language from Christiansen's
book. By the end, misspelling a column name will get us a complaint
from Lean before a single row has been read. A few decidedly unwise
travel plans will still get through.

There are several definitions to keep track of here. On a first pass
follow the column called `"elevation"`. Watch it go from a name in a
list to a position in a row and finally to the number we compare
with 500. You can follow the same route with another column later.

### Schemas and rows

Column types form a universe, and a schema is a list of named codes:

```lean
inductive DBType where
  | int | string | bool
  deriving BEq, Repr

abbrev DBType.asType : DBType → Type
  | .int => Int
  | .string => String
  | .bool => Bool

structure Column where
  name : String
  contains : DBType
  deriving Repr

abbrev Schema := List Column
```

A schema is plain data: a `List` of structures holding a `String` and an enumeration. Nothing about it is type-level. The type of a row is computed from it by recursion, which makes `Schema` a universe as well, with `Row` as its decoder:

```lean
abbrev Row : Schema → Type
  | [] => Unit
  | [col] => col.contains.asType
  | col1 :: col2 :: cols => col1.contains.asType × Row (col2 :: cols)

abbrev Table (s : Schema) := List (Row s)

abbrev peak : Schema := [
  ⟨"name", .string⟩,
  ⟨"location", .string⟩,
  ⟨"elevation", .int⟩,
  ⟨"lastVisited", .int⟩
]

def mountainDiary : Table peak := [
  ("Mount Nebo",       "USA",     3637, 2013),
  ("Moscow Mountain",  "USA",     1519, 2015),
  ("Himmelbjerget",    "Denmark",  147, 2004),
  ("Mount St. Helens", "USA",     2549, 2010)
]

abbrev waterfall : Schema := [
  ⟨"name", .string⟩,
  ⟨"location", .string⟩,
  ⟨"lastVisited", .int⟩
]

def waterfallDiary : Table waterfall := [
  ("Multnomah Falls", "USA", 2018),
  ("Shoshone Falls",  "USA", 2014)
]
```

> **Dudley unrolls a row**
>
> “Four columns. I’ve counted the commas. Where do you hide the `Unit`?”
>
> Take the last column alone. The schema `[⟨"lastVisited", .int⟩]`
> matches the *second* arm of `Row`. Its row is an `Int`. Put elevation
> back and you get `Int × Int`. Put location back and you have
> `String × (Int × Int)`. One more string and you have the row for
> `peak`.
>
> “So I never get down to the empty schema?”
>
> Start with a single column and there’s no recursive call left. You
> reach the `Unit` arm by asking for a row with no columns in the first
> place.

`Row peak` reduces to `String × String × Int × Int`, so rows are written as ordinary tuples, and a tuple of the wrong shape is a type error. We gave a one-column row a special case so that a query for names
alone will give us strings without a trailing `Unit`.

There's a small bill to pay for this convenience. Suppose we want
to print each row. Before you read the error below, take the row
for a *single* name, say `"Mount Nebo"`, and try matching it against
the pair `(v, r)`. Assume for now that we have a function `render`
for printing one cell.

```lean,nocheck
def Row.cells : (s : Schema) → Row s → List String
  | [], () => []
  | c :: cs, (v, r) => c.contains.render v :: cells cs r
```

```text
Type mismatch
  (v, r)
has type
  ?m.7 × ?m.8
but is expected to have type
  Row (c :: cs)
```

`Row (c :: cs)` is stuck: `Row` needs to know whether `cs` is empty before it can pick an arm. Every function that takes a row apart has to split the schema the same three ways `Row` does:

```lean
def DBType.render (t : DBType) (x : t.asType) : String :=
  match t with
  | .int => toString x
  | .string => x
  | .bool => toString x

def Row.cells : (s : Schema) → Row s → List String
  | [], () => []
  | [c], v => [c.contains.render v]
  | c :: _ :: _, (v, r) => c.contains.render v :: cells _ r

def Table.render (s : Schema) (t : Table s) : String :=
  let line (cells : List String) := " | ".intercalate cells
  "\n".intercalate (line (s.map (·.name)) :: t.map fun r => line (Row.cells s r))

#eval IO.println (Table.render waterfall waterfallDiary)
```

```text
name | location | lastVisited
Multnomah Falls | USA | 2018
Shoshone Falls | USA | 2014
```

`Table.render` shows the two lives of a schema in one function. In the signature, `s` constrains the type of `t`. In the body, the same `s` is a list that gets mapped over to print the header and recursed over to print each cell. No singleton, type-class reflection or code generation sits between the two uses.

### Evidence that doubles as a pointer

A query that mentions a column needs to know the column is there. The statement "schema `s` has a column named `n` of type `t`" is expressed as an indexed family whose values are the possible justifications:

```lean
inductive HasCol : Schema → String → DBType → Type where
  | here : HasCol (⟨name, t⟩ :: _) name t
  | there : HasCol s name t → HasCol (_ :: s) name t

example : HasCol peak "elevation" .int := .there (.there .here)
```

Either the column is first in the schema (`here`), or it is in the tail (`there`). No constructor targets the empty schema, so `HasCol [] n t` has no values at all. The definition reads as inference rules for a membership proposition, and it could have been declared in `Prop`. It is in `Type` because programs will take it apart: a `HasCol` value is a unary number, `there (there here)` being 2, and that number is the position of the column. One value is at once evidence that a lookup will succeed and the pointer that performs it.

```lean
def Row.get (row : Row s) (col : HasCol s n t) : t.asType :=
  match s, col, row with
  | [_], .here, v => v
  | _::_::_, .here, (v, _) => v
  | _::_::_, .there next, (_, r) => get r next
```

The return type is `t.asType`, computed from an index of the evidence, and there is no `Option`. The empty-schema case is absent because no `HasCol` fits it, and so is `.there` for a one-column schema, because its argument would be a `HasCol []`.

Writing `there (there here)` by hand feels much like writing an index
by hand. Here the name and type together identify a single column.
We can let Lean search for the path.

```lean
example : HasCol peak "elevation" .int := by repeat constructor!
```

`constructor!` tries the constructors in order, taking the first
one whose result fits. `repeat` keeps going on the remaining goals.
If you haven't written a tactic script before, you can use
`.there (.there .here)` for this one and come back to the automation
after [*Tactics, Induction, and Proofs*](09-tactics.md).

### Whose name?

The plain `constructor` can warn us when more than one constructor
fits. To see why that might matter, borrow Spot and Floof from
[*The Core Language*](02-core.md). The dog goes on the left and
the cat on the right. We've inherited a very poorly labeled table.

```lean
abbrev pets : Schema := [⟨"name", .string⟩, ⟨"name", .string⟩]
def roommates : Row pets := ("Spot", "Floof")
def dog : HasCol pets "name" .string := .here
def cat : HasCol pets "name" .string := .there .here

#eval roommates.get dog
#eval roommates.get cat
```

```text
"Spot"
"Floof"
```

Look back at the types of `dog` and `cat`. They're identical. If
we let Lean pick a column, whose name will go on the vet's bill?

```lean
#eval roommates.get (by repeat constructor! : HasCol pets "name" .string)
```

```text
"Spot"
```

`.here` worked on the first try. The cat has escaped on a technicality.

This is why `HasCol` lives in `Type`. Two inhabitants of the same
type can guide a program to different answers. Had we asked only for
a proof in `Prop` that such a column exists, any two proofs would
be interchangeable. We could learn that the table has a name in it
and still have no way to choose the right pet from that proof.

### Choosing columns

Projection onto a smaller schema needs one pointer per column kept, and a second family packages them:

```lean
inductive Subschema : Schema → Schema → Type where
  | nil : Subschema [] bigger
  | cons : HasCol bigger n t → Subschema smaller bigger →
      Subschema (⟨n, t⟩ :: smaller) bigger

def Row.project (row : Row s) : (s' : Schema) → Subschema s' s → Row s'
  | [], .nil => ()
  | [_], .cons c .nil => row.get c
  | _::_::_, .cons c cs => (row.get c, row.project _ cs)
```

### Expressions and queries

Expressions are the conditions of a `WHERE` clause. The schema they are evaluated against is the same in every subexpression, so it is a parameter; the type of the expression varies by constructor, so it is an index:

```lean
inductive DBExpr (s : Schema) : DBType → Type where
  | col (n : String) (loc : HasCol s n t) : DBExpr s t
  | eq (e1 e2 : DBExpr s t) : DBExpr s .bool
  | lt (e1 e2 : DBExpr s .int) : DBExpr s .bool
  | and (e1 e2 : DBExpr s .bool) : DBExpr s .bool
  | const : t.asType → DBExpr s t

def DBType.beq (t : DBType) (x y : t.asType) : Bool :=
  match t with
  | .int => x == y
  | .string => x == y
  | .bool => x == y

def DBExpr.evaluate (row : Row s) : DBExpr s t → t.asType
  | .col _ loc => row.get loc
  | .eq (t := t) e1 e2 => t.beq (evaluate row e1) (evaluate row e2)
  | .lt e1 e2 => evaluate row e1 < evaluate row e2
  | .and e1 e2 => evaluate row e1 && evaluate row e2
  | .const v => v
```

Read the last arm first. Its entire job is to hand back `v`. The result type `t.asType` is computed from a code, so `evaluate` needs no tag on its result and no failure case. A column reference carries its own `HasCol`, so an expression can mention only columns that its schema has. In the `.eq` arm, the pattern `(t := t)` binds the constructor's implicit code, which then serves as the dictionary for comparing two values of a type known only at run time.

A one-line macro hides the evidence search behind a column name:

```lean
macro "c!" n:term : term => `(DBExpr.col $n (by repeat constructor!))

def tallInDenmark : DBExpr peak .bool :=
  .and (.lt (.const 1000) (c! "elevation"))
       (.eq (c! "location") (.const "Denmark"))

#eval tallInDenmark.evaluate ("Valby Bakke", "Denmark", 31, 2023)
```

```text
false
```

Valby Bakke is a little short of the qualifying height. Try 1000 in place of 31, then 1001. The strict comparison earns its keep at the boundary.

The tactic runs at each use site against whatever schema is expected there. The constants needed no annotation: an expected `DBExpr peak .int` makes the argument type `DBType.int.asType`, which reduces to `Int`.

> **Dudley climbs to an altitude of 2023**
>
> Dudley changes `"elevation"` to `"lastVisited"` in the height test.
> “Why am I still allowed to climb this mountain?”
>
> Try the Danish row again. The year is 2023. Is it greater than 1000?
>
> “Distressingly so.”
>
> Follow the evidence. The path has changed, but each path ends at a
> column marked `.int`. The comparison is entitled to two integers and
> it gets them.
>
> “Then I’d like one code for years and another for meters.”
>
> Where would you change `DBType`? And what argument types would you
> give a comparison that’s meant to work only on heights? He leaves
> himself room for those two answers.

Queries are indexed by the schema of their result:

```lean
def disjoint [BEq α] (xs ys : List α) : Bool :=
  not (xs.any ys.contains || ys.any xs.contains)

inductive Query : Schema → Type where
  | table : Table s → Query s
  | union : Query s → Query s → Query s
  | select : Query s → DBExpr s .bool → Query s
  | project : Query s → (s' : Schema) → Subschema s' s → Query s'
  | product :
      Query s1 → Query s2 →
      disjoint (s1.map Column.name) (s2.map Column.name) →
      Query (s1 ++ s2)
  | prefixWith :
      (n : String) → Query s →
      Query (s.map fun c => {c with name := n ++ "." ++ c.name})
```

Each constructor's type is a typing rule. `union` requires both sides to share a schema. `select` requires a Boolean expression over the query's own schema. `project` takes the target schema and the evidence that it is a subschema. The last two compute their result schemas with ordinary list functions: `++`, and `List.map` with a structure update. `product` also takes a third argument whose type is a `Bool` expression; Lean coerces a `Bool` `b` in type position to the proposition `b = true`, so the argument is a proof that the column names do not clash, and for concrete schemas `by decide` supplies it by evaluating `disjoint`.

Running a query needs helpers that follow the shape of `Row` once more, and then one arm per constructor:

```lean
def addVal (v : c.contains.asType) (row : Row s) : Row (c :: s) :=
  match s, row with
  | [], () => v
  | _ :: _, v' => (v, v')

def Row.append (r1 : Row s1) (r2 : Row s2) : Row (s1 ++ s2) :=
  match s1, r1 with
  | [], () => r2
  | [_], v => addVal v r2
  | _::_::_, (v, r') => (v, r'.append r2)

def prefixRow (row : Row s) :
    Row (s.map fun c => {c with name := n ++ "." ++ c.name}) :=
  match s, row with
  | [], _ => ()
  | [_], v => v
  | _::_::_, (v, r) => (v, prefixRow r)

def Query.exec : Query s → Table s
  | .table t => t
  | .union q1 q2 => exec q1 ++ exec q2
  | .select q e => exec q |>.filter e.evaluate
  | .project q _ sub => exec q |>.map (·.project _ sub)
  | .product q1 q2 _ =>
    exec q1 |>.flatMap fun r1 => (exec q2).map r1.append
  | .prefixWith _ q => exec q |>.map prefixRow
```

`prefixRow` returns the data it was given, unchanged. It exists to convince the type checker that a row for `s` is also a row for the renamed schema. Lean cannot see that without a walk down the schema, because `Row (s.map …)` is stuck until `s` is split, and the walk happens at run time. Such re-indexing functions are a recurring cost of indexed designs.

### An afternoon in the mountains

Find the four elevations in `mountainDiary`. Which one name should
disappear if we insist on more than 500 meters? Keep only the name
column in the result.

```lean
open Query in
def highPeaks :=
  (table mountainDiary)
    |>.select (.lt (.const 500) (c! "elevation"))
    |>.project [⟨"name", .string⟩] (by repeat constructor!)

#eval highPeaks.exec
```

```text
["Mount Nebo", "Moscow Mountain", "Mount St. Helens"]
```

Himmelbjerget, at 147 meters, gets the afternoon off. Lower the
cutoff to 100 and it's back.

Look at the quotation marks around each name. We've got the
`List String` we came for. The singleton case of `Row` did that.
`select` kept the entire schema while it inspected the height.
Only then did `project` drop the other columns. Try reversing those
two steps on paper. Which schema would `c! "elevation"` have to
search?

### Planning a day trip

Now for a mountain and a waterfall in the same location. Both tables
have a column called `"name"`. We know from Spot and Floof how well
that can go. Give each table's columns a prefix before forming the
product. Then we're free to compare the two locations and keep the
two names.

Count the US mountains and the US waterfalls before running the
query. How many trips should you get?

```lean
open Query in
def dayTrips :=
  let mountain := table mountainDiary |>.prefixWith "mountain"
  let waterfall := table waterfallDiary |>.prefixWith "waterfall"
  mountain.product waterfall (by decide)
    |>.select (.eq (c! "mountain.location") (c! "waterfall.location"))
    |>.project [⟨"mountain.name", .string⟩, ⟨"waterfall.name", .string⟩]
        (by repeat constructor!)

#check dayTrips

def Query.run {s : Schema} (q : Query s) : String :=
  Table.render s q.exec

#eval IO.println dayTrips.run
```

```text
dayTrips :
  Query
    [{ name := "mountain.name", contains := DBType.string }, { name := "waterfall.name", contains := DBType.string }]
mountain.name | waterfall.name
Mount Nebo | Multnomah Falls
Mount Nebo | Shoshone Falls
Moscow Mountain | Multnomah Falls
Moscow Mountain | Shoshone Falls
Mount St. Helens | Multnomah Falls
Mount St. Helens | Shoshone Falls
```

Nobody wrote the type of `dayTrips`. Lean computed the schema by running `List.map` and `++` on the input schemas during elaboration, found `"mountain.location"` in the result, and checked that both sides of the `.eq` have the same column type. `Query.run` then prints the header from its implicit argument `s`: the schema that existed at compile time to check the query is passed at run time to label the output. Nothing requires it to be a literal, either: a function `(s : Schema) → Table s → HasCol s "name" .string → …` works for a schema read from a file, provided the caller can produce the evidence.

There's a small problem with this itinerary. Every US peak has been
paired with every US waterfall. Before booking a rental car, take
another look at what we meant by `"location"`. We asked for the same
country. We might have preferred a distance in miles.

It's the counterfeit sum all over again. Lean has checked exactly
what we asked for. Choosing a better question is still our job.

### When a column goes missing

Try changing `"elevation"` to `"height"` in `highPeaks`. Here's the
same mistake on its own.

```lean,nocheck
def bad : DBExpr peak .bool := .lt (.const 1000) (c! "height")
```

```text
unsolved goals
⊢ HasCol [] "height" DBType.int
```

If that `[]` makes you wonder where the diary went, your data is
safe. It's the part of the schema left to search. Each `.there`
used up one column. Lean is showing you the empty list at the *end*
of the search. Restore `"elevation"` and the search can stop at the
third column again.

Omitting the prefixes in `dayTrips` does better: `decide` reports that it proved `disjoint (List.map Column.name peak) (List.map Column.name waterfall) = true` to be false. A library built this way would keep `Query` as its typed core and put a macro layer with its own error messages on top.

### Exercises

- Add `diff : Query s → Query s → Query s`, which removes the rows of the second query from the first. You will need `Row.beq`, defined by recursion on the schema with the same three cases as `Row`.
- Add a `renameColumn` constructor that takes a `HasCol s n t` and a new name. Define `Schema.renameColumn` by recursion on the `HasCol`, use it in the result index, and write the re-indexing function on rows that `exec` needs.
- Evaluate `(by repeat constructor! : T)` with `#eval` for `T` among `Nat`, `List Nat`, `Vect Nat 4` and `Row [⟨"n", .int⟩, ⟨"ok", .bool⟩]`, and explain each result.

## Pitfalls: what the type checker can see

If you've spent a while on the query language, this is a good place
to take a break. When you come back, all we'll need from the diaries
is the memory of a function, `Row`, that got stuck until it knew
whether a list had one column or two. Addition can get stuck too.

### Definitional equality

Two expressions are *definitionally equal* when they compute to the same thing: unfold definitions, apply functions to arguments, reduce a `match` whose scrutinee is a constructor, and compare what is left up to renaming of bound variables. (The full relation adds a few rules that are not computation, among them η for functions and structures and the equality of any two proofs of one proposition.) The elaborator and the kernel check this automatically, wherever a type is expected and another is found, and it needs no proof. `Vect Nat (2 + 3)` and `Vect Nat 5` are the same type because `2 + 3` evaluates to `5`.

The check knows no algebra. Whether an equation that is true is also definitional depends on how the functions in it were written, as two additions show:

```lean
def Nat.plusL : Nat → Nat → Nat
  | 0, k => k
  | n + 1, k => plusL n k + 1

def Nat.plusR : Nat → Nat → Nat
  | n, 0 => n
  | n, k + 1 => plusR n k + 1

example (k : Nat) : Nat.plusL 0 k = k := rfl
example (n : Nat) : Nat.plusR n 0 = n := rfl
```

`rfl` proves an equation exactly when its sides are definitionally equal, so it is a convenient probe. `plusL` matches on its first argument: given `0` there, it reduces, whatever `k` is. `plusR` matches on its second. Swap the probes and both fail: `Nat.plusR 0 k = k` is not provable by `rfl`, because `Nat.plusR 0 k` is *stuck*. Its `match` is waiting for a constructor in the second position and finds the variable `k`. The equation holds for every `k`, and for any particular numeral `rfl` would prove it, but for a variable there is nothing to compute.

Lean's built-in `+` on `Nat` is defined like `plusR`, by recursion on the second argument. So `n + 0` is definitionally `n`, and `n + (k + 1)` is definitionally `(n + k) + 1`, while `0 + n` and `(n + 1) + k` are stuck:

```lean
example (n : Nat) : n + 0 = n := rfl
example (n k : Nat) : n + (k + 1) = (n + k) + 1 := rfl
```

```lean,nocheck
example (n : Nat) : 0 + n = n := rfl
```

```text
Type mismatch
  rfl
has type
  ?m.9 = ?m.9
but is expected to have type
  0 + n = n
```

### Implementation details leak into types

Now put addition in an index. Appending vectors, by the usual recursion on the first one:

```lean,nocheck
def Vect.append : Vect α n → Vect α k → Vect α (n + k)
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (append xs ys)
```

```text
Type mismatch
  ys
has type
  Vect α k
but is expected to have type
  Vect α (0 + k)
```

```text
Type mismatch
  cons x (append xs ys)
has type
  Vect α (n✝ + k + 1)
but is expected to have type
  Vect α (n✝ + 1 + k)
```

If both errors arrived at once, set the second aside. In the first
arm you're holding `ys`, exactly the vector you wanted to return.
Compare the two lengths. Can Lean reduce `0 + k` while `k` is
unknown? Now try `k + 0`.

Both arms are mathematically correct and both are rejected. (The `n✝` is a name Lean invented for the length of `xs`; the dagger marks it as inaccessible to your code.) The function recurses on its first argument and `+` recurses on its second, so the index never reduces where the program needs it to. Either change gets a definition through without further work:

```lean
def Vect.appendL : Vect α n → Vect α k → Vect α (n.plusL k)
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (appendL xs ys)

def Vect.appendFlip : Vect α n → Vect α k → Vect α (k + n)
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (appendFlip xs ys)
```

In `appendFlip` the `nil` arm needs `Vect α (k + 0)`, which is `Vect α k`, and the `cons` arm needs `Vect α (k + (n' + 1))`, which is `Vect α ((k + n') + 1)`. This is the reason `Vect.drop` in the earlier exercise was given the type `Vect α (k + n) → Vect α k`.

> **Dudley reverses a sum**
>
> “You switched the lengths to `k + n`. I’m anxious about the order of
> the passengers.”
>
> Give `appendFlip` a vector containing A and a second containing B and
> C. Trace the *values*. The first arm you visit keeps A at the front.
> The recursive call has an empty first vector, so it returns B and C
> undisturbed.
>
> “Now the lengths?”
>
> The result index started at `2 + 1`. It reduces to `(2 + 0) + 1`. The
> last one accounts for the A we put at the front.
>
> He checks the passenger list. “The arithmetic went backward.
> Everybody’s in the right seat.”

In ordinary programming, `plusL`, `plusR` and `+` are interchangeable: same inputs, same outputs. Used in a type, they are three different interfaces, and a client's code compiles or fails according to which argument the implementation inspects first. Refactoring a function that appears in types can break every caller without changing a single result. `Row` showed the same effect: its special case for one-column schemas forced a three-way split on every function over rows. And `Vect.ofList` compiled only because `List.length` is defined by the obvious recursion.

Patterns are subject to the same limit, since matching works by unifying indices. A signature whose index is stuck cannot be matched against at all:

```lean,nocheck
def Vect.head' : Vect α (1 + n) → α
  | .cons x _ => x
```

```text
Type mismatch
  cons x ?m.13
has type
  Vect ?m.10 (?m.12 + 1)
but is expected to have type
  Vect α (1 + n)
```

### Propositional equality

When computation is not enough, you supply a proof. The proposition `a = b` is *propositional equality*: a type, whose values are proofs, built by any reasoning you like, including induction. A proof `h : a = b` can then be used to move a value from a type mentioning `a` to the same type mentioning `b`. The operator is `▸` (`\t`). Given `h : a = b`, the term `h ▸ e` takes an `e` whose type mentions `a` and gives it the type that mentions `b` instead. The elaborator works backward from the expected type: it replaces the occurrences of `b` there by `a` to find the type `e` must have, and when `b` does not occur it tries the equation in the other direction.

The equations needed for `append` are in the library, `Nat.zero_add (n : Nat) : 0 + n = n` and `Nat.succ_add (n m : Nat) : n.succ + m = (n + m).succ`, and with them the natural definition goes through:

```lean
def Vect.append : Vect α n → Vect α k → Vect α (n + k)
  | .nil, ys => (Nat.zero_add k).symm ▸ ys
  | .cons x xs, ys => Nat.succ_add .. ▸ .cons x (append xs ys)

#eval (Vect.ofList [1, 2]).append (Vect.ofList [3])
```

```text
Vect.cons 1 (Vect.cons 2 (Vect.cons 3 (Vect.nil)))
```

The `.symm` in the first arm is needed because `Nat.zero_add k : 0 + k = k` has a bare `k` on its right. Without it, `▸` replaces the `k` in the expected `Vect α (0 + k)` and asks for a `Vect α (0 + (0 + k))`. The second arm uses `Nat.succ_add` right to left and gets away with it, because the right side of that equation does not occur in the expected type. Such fiddling is typical of `▸`. A more predictable style names the cast and lets a tactic find the arithmetic:

```lean
def Vect.cast (h : n = k) (xs : Vect α n) : Vect α k := h ▸ xs

def Vect.append' : Vect α n → Vect α k → Vect α (n + k)
  | .nil, ys => ys.cast (by omega)
  | .cons x xs, ys => (Vect.cons x (append' xs ys)).cast (by omega)
```

`omega` decides linear arithmetic over `Nat` and `Int`, and takes care of nearly every index equation that arises in practice. The cast changes the type and nothing else: the proof is erased, and the compiled `Vect.cast` returns its argument as it received it.

Facts like `Nat.zero_add` are proved by recursion. Since `0 + n` reduces once `n` is a constructor, the proof matches on `n` and calls itself. Here is the analogous fact for `plusR`:

```lean
theorem plusR_zero_left : (k : Nat) → k = Nat.plusR 0 k
  | 0 => rfl
  | k + 1 => congrArg (· + 1) (plusR_zero_left k)
```

In the first arm the goal is `0 = Nat.plusR 0 0`, which computes. In the second it is `k + 1 = Nat.plusR 0 (k + 1)`, whose right side reduces to `Nat.plusR 0 k + 1`; the recursive call proves `k = Nat.plusR 0 k`, and `congrArg` applies `(· + 1)` to both sides. A proof by induction is a structurally recursive function that returns evidence: the recursive call is the induction hypothesis, and Lean's termination check is what makes the induction sound. [*Tactics, Induction, and Proofs*](09-tactics.md) writes such proofs with tactics, and a term like this one is what the tactics produce.

Casts solve the immediate problem and create a later one. Try to state that `append` is associative:

```lean,nocheck
theorem Vect.append_assoc (xs : Vect α n) (ys : Vect α k) (zs : Vect α m) :
    (xs.append ys).append zs = xs.append (ys.append zs) := sorry
```

```text
Type mismatch
  xs.append (ys.append zs)
has type
  Vect α (n + (k + m))
but is expected to have type
  Vect α (n + k + m)
```

The two sides have different types, so the theorem cannot even be written down until one side is cast, and then the proof must reason about the cast. Every index equation that is true without being definitional reappears as a cast in every statement that crosses it.

### Intrinsic or extrinsic

There are two ways to attach an invariant to data. The *intrinsic* way builds it into an indexed family, as `Vect` does, so that ill-formed values cannot be constructed. The *extrinsic* way keeps a plain type and states the invariant as a separate proposition, bundled as a subtype or passed as an argument where needed.

Lean's library and most Lean code prefer the extrinsic way. The fixed-length array in the core library is not an indexed family:

```lean
#print Vector
#check #v[1, 2, 3] ++ #v[4]
```

```text
structure Vector.{u} (α : Type u) (n : Nat) : Type u
number of parameters: 2
fields:
  Vector.toArray : Array α
  Vector.size_toArray : self.toArray.size = n
constructor:
  Vector.mk.{u} {α : Type u} {n : Nat} (toArray : Array α) (size_toArray : toArray.size = n) : Vector α n
#v[1, 2, 3] ++ #v[4] : Vector Nat (3 + 1)
```

`Vector α n` is an `Array α` with a proof about its size: a subtype with a better name. Note "number of parameters: 2". The length is a parameter, no constructor pins it, and pattern matching on a `Vector` refines nothing: it hands you the array and the proof. In exchange, the run-time representation is a flat array, every `Array` function and theorem is one projection away, and the length obligation is an ordinary proposition that `omega` or `simp` discharges and that definitional equality never sees. `Vector Nat (n + k)` and `Vector Nat (k + n)` are still different types, and the library still needs `Vector.cast` to state associativity of `++`. What changes is that those are the only places where the index intrudes.

The intrinsic style keeps one real advantage: matching on the data refines the index for free, with no proofs to write, as in `Vect.zip`. It pays for itself when the index is determined by the constructors and is consumed by matching: well-typed syntax trees like `DBExpr`, evidence like `HasCol`, inductive propositions such as the `≤` of [*Programs, Proofs, and Performance*](10-performance.md). It pays badly when the index is arithmetic that you will want to rearrange, when the data should be stored efficiently, or when the same data must satisfy several invariants at once, each wanting its own family and its own copies of `map` and `zip`.

A workable default: plain data plus propositions, with `Subtype` or a structure when the two travel together. Use an indexed family when the type's constructors are the rules of a small language or the cases of a relation. And when you do put a function in a type, treat its definition as published interface, and choose the one whose recursion follows the constructors of the data it will sit beside.

### Exercises

- Prove `plusR_succ_left (n : Nat) : (k : Nat) → Nat.plusR (n + 1) k = Nat.plusR n k + 1` as a recursive function, and use it with `plusR_zero_left` to define `Vect.appendR : Vect α n → Vect α k → Vect α (n.plusR k)`.
- Write tail-recursive `Vect.reverse` with an accumulator. Choose the index of the helper's result so that it needs no cast; then choose it the other way and repair it with `Vect.cast`.
- Rewrite `zip` for the library's `Vector α n`. You get no impossible cases to lean on; find where the equal-length evidence is used instead. (`Vector.zip` exists; look at how it is defined after you try.)

## What to keep

- A type may mention any value, and a function may return a type. `(x : α) → β x` is the dependent function type and `(x : α) × β x` the dependent pair, `Sigma`. Use `Subtype` when the second component is a proof; programs cannot take `∃` apart.
- Functions used in types should be `abbrev`s defined by `match`. Instance search sees through `abbrev` only, and a type-level function reduces only when its scrutinee is a constructor.
- In an indexed family each constructor fixes the indices of its result. Matching unifies indices: variables are refined, clashing constructors make an arm unnecessary, and stuck indices make the match fail.
- Parameters are uniform across constructors and come first; indices vary. `#print` shows the parameter count. An inductive type's universe must cover the types of all constructor arguments, including implicit ones that supply index values, so a type stored in a field or used as an index raises the level by one.
- Implicit arguments that are not types or proofs exist at run time. A schema, a length or a code can be matched on and printed while also constraining types.
- A universe is a data type of codes with a decoding function into `Type`. It gives closed, structurally recursive, run-time type dispatch; type classes give open, compile-time dispatch.
- Definitional equality is computation and is checked automatically. `n + 0` reduces and `0 + n` does not, because `Nat.add` recurses on its second argument. The implementation of any function used in a type is part of that type's interface.
- Propositional equality is proved (by `rfl`, `omega`, library lemmas, or recursion) and applied with `▸` or a named cast. Casts complicate every later theorem about the program.
- Default to plain data with separate proofs or subtypes, as `Vector` does over `Array`. Use indexed families for typed syntax, evidence, and relations.
