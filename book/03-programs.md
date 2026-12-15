# Programs, IO, and Lake

By the end of this chapter you'll be able to pipe a line of text into
a program you built and have it slip that line between two files.
The program is `feline`, a small relative of Unix `cat`. It has one
particularly useful habit. Even if the first file is missing, it carries
on to the second.

First we need to get a single line out of the editor and onto a terminal.

## Actions are values

Put one line in a file called `Hello.lean`:

```lean,nocheck
def main : IO Unit := IO.println "Hello, world!"
```

and hand it to the compiler with `--run`:

```sh
lean --run Hello.lean
```

```text
Hello, world!
```

No project, no build directory. `lean --run` elaborates the file and then interprets its `main`, which is the quickest way to try a program that fits in one file.

The type of `main` is `IO Unit`. A value of type `IO α` is an *action*: a description of some effects that, when carried out, yield an `α` or throw an exception. `IO.println "Hello, world!"` is an expression like any other. Evaluating it prints nothing; it produces the action. Printing happens when the run-time system *executes* the action bound to `main`.

If you're used to being able to slip a print statement into any function,
this distinction may feel fussy. Here a function of type `String → Nat`
has no access to the terminal. A function that prints can advertise that
ability by returning an `IO` action. In a moment we'll put a whole launch
sequence in a list and get a chance to reconsider the order of events
before anything leaves the ground.

For these next examples, start a scratch file beside `Hello.lean`.
Leave `main` in the other file so that when you see a greeting you'll
know exactly who printed it. First, put three greetings in a list.

```lean
def greet : IO Unit := IO.println "Hello"

example : greet = IO.println "Hello" := rfl

#check [greet, greet, greet]
```

```text
[greet, greet, greet] : List (IO Unit)
```

The list holds three actions and has printed nothing. The `example` line is a small proof, in the notation of [*Propositions, Proofs, and Indexing*](04-evidence.md), that `greet` and its body are the same value.

That proof is the reason Lean is strict about this. In most languages purity is a discipline that makes programs easier to reason about. In Lean the reasoning is done by the language itself: the kernel unfolds definitions and replaces equals by equals while checking types and proofs, and `f 1 = f 1` holds by reflexivity for every `f`. A function that consulted a file or a clock on each call would make that principle false, and with it everything proved by it. Keeping effects inside `IO` values means that all expressions, including those of type `IO α`, are ordinary mathematical objects, and the part of the system that does things to the world sits outside the logic, in the run-time system that executes `main`.

Lean has no culture of `unsafePerformIO`. The escape hatches exist (`unsafeBaseIO` is one), but a definition that uses them must itself be marked `unsafe`, the marker spreads to its callers, and nothing marked `unsafe` may appear in a theorem. Application code that reaches for one has taken a wrong turn.

Under the hood, `IO α` in Lean 4.36 unfolds to a function that passes along a token standing for the world, much as GHC's `IO` does; [*Functors, Applicatives, and Monads*](06-monads.md) prints the definitions. The token is never inspected, and the model worth keeping is "a description that the run-time system executes".

### The three types of `main`

`main` may have one of three types:

- `main : IO Unit`, for a program that ignores its arguments and exits with code 0;
- `main : IO UInt32`, where the result becomes the exit code;
- `main : List String → IO UInt32`, which also receives the command-line arguments, without the program name.

A file `Args.lean` with the third form:

```lean,nocheck
def main (args : List String) : IO UInt32 := do
  IO.println s!"{args.length} arguments: {args}"
  pure (if args.isEmpty then 1 else 0)
```

```sh
lean --run Args.lean a b; echo "exit=$?"
lean --run Args.lean; echo "exit=$?"
```

```text
2 arguments: [a, b]
exit=0
0 arguments: []
exit=1
```

An `IO` action can also fail by throwing an `IO.Error`. If an exception escapes `main`, the run-time system prints it to standard error and exits with code 1. `throw` and `try … catch` are covered in [*Functors, Applicatives, and Monads*](06-monads.md); in this chapter exceptions appear only as a failure mode.

## `do`-notation

`IO` is a monad, and its actions are sequenced with `do`-notation, which differs from Haskell's in several details. This section covers the core as it applies to `IO`. The translation into `>>=` is in [*Functors, Applicatives, and Monads*](06-monads.md), and the imperative extensions (`let mut`, `for`, early `return`) wait for [*Monad Transformers and Imperative `do`*](07-transformers.md).

Here is a program that asks a question, saved as `Hello2.lean`:

```lean,nocheck
def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  stdout.putStrLn "How would you like to be addressed?"
  let input ← stdin.getLine
  let name := input.trimAscii
  stdout.putStrLn s!"Hello, {name}!"
```

```sh
echo "David" | lean --run Hello2.lean
```

```text
How would you like to be addressed?
Hello, David!
```

A `do` block is a sequence of statements, one per line, at the same indentation. There are three kinds here.

`let x ← act` executes the action `act` and binds its result to `x`. The arrow is typed `\l` or `\<-`, and the ASCII form `<-` is accepted. This is Haskell's `x <- act` with a `let` in front. If `act : IO α`, then `x : α`.

`let x := e` binds the value of a pure expression, with no effects. This is Haskell's `let x = e` inside `do`. Mixing the two up is usually a type error on the spot, but not always: `let out := IO.getStdout` is legal and binds an *action* to `out` where a stream was wanted, and the error turns up later, at the first use of `out`.

A bare expression of type `IO α` is executed for its effects. When it is not the last statement, its type must be `IO Unit`; Lean rejects a discarded non-`Unit` result, and you write `let _ ← act` or `discard act` to throw one away on purpose.

The last statement of the block is an action whose result is the result of the whole block. To end with a pure value, wrap it: `pure x`. Lean's `return` exists, but it is an early exit from the entire `do` block rather than a synonym for `pure`, so this book uses `pure` until [*Monad Transformers and Imperative `do`*](07-transformers.md) needs the other.

A few details of the example are Lean-specific. `IO.getStdin` is an action, not a constant, because the standard streams can be redirected while a program runs. Its type is `BaseIO IO.FS.Stream`, where `BaseIO` is `IO` without exceptions; Lean lifts `BaseIO` actions into `IO` automatically, by the `MonadLift` mechanism of [*Monad Transformers and Imperative `do`*](07-transformers.md). `getLine` keeps the trailing newline and returns `""` at end of input. `trimAscii` returns a `String.Slice`, a view into the original string, which the `s!` interpolation accepts directly; call `.copy` on it when a `String` is required.

`s!"…{e}…"` is string interpolation: each braced expression is converted with `toString` and spliced in. It builds a `String`, as Rust's `format!` does, and performs no output. Output goes through `IO.print`, `IO.println`, `IO.eprint`, and `IO.eprintln`, which accept any value whose type has a `ToString` instance, or through the methods of a stream, as above.

### Actions as arguments and results

Because actions are values, control structures are ordinary functions. A function that repeats an action takes it as an argument:

```lean
def nTimes (action : IO Unit) : Nat → IO Unit
  | 0 => pure ()
  | n + 1 => do
    action
    nTimes action n

#eval nTimes (IO.println "Hello") 3
```

```text
Hello
Hello
Hello
```

In a strict language with unrestricted effects, `nTimes (print "Hello") 3` would print once, while evaluating the argument, and then repeat nothing three times; you would have to pass a thunk. In Lean the argument is evaluated once, to an action, and that action is executed three times. `IO α` is the thunk, and the type records it.

> **Dudley would prefer one coffee**
>
> “Suppose I give this thing the instruction to charge my card. Do I pay
> once, when I make the instruction, or three times?”
>
> Try it with `IO.println "Charged"`. Bind the action to `bill` with
> `let bill := IO.println "Charged"` inside a `do` block. End the block
> with `nTimes bill 0`. Run it. Now change only the zero to a three.
>
> “Three charges. And if I write `let receipt ← bill`?”
>
> You run the action there and then. All you get to keep in `receipt` is
> `()`.
>
> “That,” he says, “is an exceptionally poor receipt.”

Here comes the launch sequence. Before you run the last line, write
down everything you expect to see in the output, in order.

```lean
def countdown : Nat → List (IO Unit)
  | 0 => [IO.println "Blast off!"]
  | n + 1 => IO.println s!"{n + 1}" :: countdown n

def runActions : List (IO Unit) → IO Unit
  | [] => pure ()
  | act :: actions => do
    act
    runActions actions

#eval (countdown 3).length
```

```text
4
```

Computing the length evaluates `countdown 3` to a list of four actions and executes none of them. Passing the list to `runActions` yields one action that executes each in turn:

```lean
#eval runActions (countdown 3)
```

```text
3
2
1
Blast off!
```

One small change to the flight plan. Reverse the list *before* passing
it to `runActions`. Please stand clear of the launchpad.

```lean
#eval runActions (countdown 3).reverse
```

```text
Blast off!
1
2
3
```

The list gave us a chance to rearrange the actions. We could also
inspect its length, drop the last action, or throw the whole list away.
Try taking the first three actions of the original list if you'd prefer
a rehearsal.

### `#eval` executes actions

The two listings above relied on a special case. When the expression given to `#eval` has type `IO α`, Lean evaluates it and then executes the resulting action, showing whatever it writes to standard output, followed by the result if `α` is not `Unit`. This makes `#eval` a serviceable test bench for `IO` code, with two caveats. Standard input is empty, so `getLine` returns `""` immediately. And the editor re-runs `#eval` whenever it re-elaborates that part of the file, which happens at times you do not choose; an `#eval` that deletes files will delete them repeatedly.

### Nested actions

A name that is bound on one line and used once on the next is noise. Lean lets you write the action in place, wrapped in parentheses with a leading arrow:

```lean
def getNumA : IO Nat := do
  IO.println "A"
  pure 5

def getNumB : IO Nat := do
  IO.println "B"
  pure 7

def sum : IO Unit := do
  IO.println s!"{(← getNumA) + (← getNumB)}"

#eval sum
```

```text
A
B
12
```

`(← act)` is a *nested action*. The elaborator lifts each one out to a fresh `let x ← act` placed immediately before the statement that contains it, in left-to-right order, and puts `x` in its place. The body of `sum` is exactly

```lean,nocheck
  let a ← getNumA
  let b ← getNumB
  IO.println s!"{a + b}"
```

Haskell has no counterpart. Idris's `!act` is the same idea, and Rust's postfix `.await` and `?` have a similar feel.

The rule to memorize is where the action is lifted to: the nearest enclosing `do` *statement*, not the nearest enclosing expression. Everything nested in a statement executes before that statement does, unconditionally, which matters as soon as the statement contains a conditional expression. Suppose you want `getNumB` to run only when `getNumA` does not return 5:

```lean,nocheck
def test : IO Unit := do
  let a : Nat := if (← getNumA) == 5 then 0 else (← getNumB)
  IO.println s!"The answer is {a}"
```

Read as a lifting, this would execute both actions before the `if` is evaluated, which is not what the code appears to say. Lean refuses it:

```text
error: Nested action `← getNumB` must be nested inside a `do` expression.
```

The condition `(← getNumA)` is fine, since it must run regardless. The offender is the nested action inside an arm of an `if` that is an ordinary term. The same goes for the body of a `fun` or the arm of a term-level `match`, where Lean reports that it cannot lift a nested action over a binder.

The repair is to make the conditional an action, so that each arm is its own monadic code:

```lean
def test : IO Unit := do
  let a ← if (← getNumA) == 5 then pure 0 else getNumB
  IO.println s!"The answer is {a}"

#eval test
```

```text
A
The answer is 0
```

`B` is not printed. The `if` now has type `IO Nat`, its arms are actions, and only the chosen one is executed by the `let a ←`.

An `if` that is itself a statement of the `do` block needs no such care. Its arms are implicitly `do` blocks, so nested actions inside them lift only as far as the arm:

```lean
def test' : IO Unit := do
  if (← getNumA) == 5 then
    IO.println "five"
  else
    IO.println s!"{(← getNumB)}"

#eval test'
```

```text
A
five
```

### Layout, and `if` and `match` as statements

`do` blocks are indentation-sensitive in the way Haskell's are. Braces and semicolons are available (`do { a; b }`) and almost never used.

Inside a `do` block, `if` and `match` are statements with their own rules. Their arms are sequences of statements without a further `do`, as in `test'` above, so the rightward drift of nested `do`s that you may know from Haskell does not occur. And an `if` statement may omit its `else` when the `then` arm has type `IO Unit`:

```lean
def report (k : Nat) : IO Unit := do
  if k > 3 then
    IO.println "big"
  unless k % 2 == 0 do
    IO.println "odd"
  IO.println s!"{k}"

#eval report 5
```

```text
big
odd
5
```

`unless c do …` is the negated form. Both are Haskell's `when` and `unless`, promoted to syntax.

## Lake

`lean --run` stops being adequate at the second file. Lean's build system and package manager is Lake, which ships with the toolchain. `lake new` creates a package in a new directory:

```sh
lake new greeting
```

```text
greeting/
├── .github/workflows/lean_action_ci.yml
├── .gitignore
├── Greeting.lean
├── Greeting/
│   └── Basic.lean
├── Main.lean
├── README.md
├── lakefile.toml
└── lean-toolchain
```

The directory is also initialized as a Git repository, with `.lake`, where build products go, ignored. `lake init` does the same in the current directory. The pieces:

- `lean-toolchain` holds one line, here `leanprover/lean4:v4.36.0`. The `elan` toolchain manager reads it and runs that exact version of `lean` and `lake` for anything inside the directory, downloading it if necessary. It plays the part of Rust's `rust-toolchain` file, and because Lean releases about once a month and its libraries track releases closely, every project has one.
- `lakefile.toml` is the package configuration.
- `Greeting.lean` and `Greeting/Basic.lean` are a library.
- `Main.lean` holds `main`.

The generated sources are short:

```lean,nocheck
-- Greeting/Basic.lean
def hello := "world"
```

```lean,nocheck
-- Greeting.lean
-- This module serves as the root of the `Greeting` library.
-- Import modules here that should be built as part of the library.
import Greeting.Basic
```

```lean,nocheck
-- Main.lean
import Greeting

def main : IO Unit :=
  IO.println s!"Hello, {hello}!"
```

> **Dudley follows a name home**
>
> “I looked in `Greeting.lean`. Nobody there has heard of `hello`.”
>
> Start at the use of `hello` in `Main.lean` and follow each `import`
> with your finger. The first takes you to `Greeting.lean`. The next
> takes you to `Greeting/Basic.lean`. There it is.
>
> “Then why can’t I address it as `Greeting.Basic.hello`?”
>
> Look for a `namespace` around the definition. There isn’t one. The
> dots in the import told us how to find the file. The name the file
> gave the definition is `hello`.
>
> He writes the café’s address on the envelope and my name on the
> letter.

`lake build` compiles everything, and `lake exe` runs an executable target, building it first if it is out of date:

```sh
cd greeting
lake build
lake exe greeting
```

```text
info: greeting: no previous manifest, creating one from scratch
info: toolchain not updated; already up-to-date
✔ [2/11] Built Greeting.Basic (235ms)
✔ [4/11] Built Greeting (266ms)
✔ [6/11] Built Main (274ms)
✔ [8/11] Built Main:c.o (2.8s)
✔ [9/11] Built Greeting.Basic:c.o (3.3s)
✔ [10/11] Built Greeting:c.o (3.1s)
✔ [11/11] Built greeting:exe (565ms)
Build completed successfully (11 jobs).
Hello, world!
```

The log shows the pipeline. Each module is first elaborated, which produces a compiled `.olean` file that importers load, and then translated to C, which the C compiler bundled with the toolchain turns into an object file. The linked binary is `.lake/build/bin/greeting`, a native executable that you can run directly and that does not need Lean installed. Arguments after the target name are passed through: `lake exe greeting a b`. The first build also writes `lake-manifest.json`, which pins the exact revisions of dependencies (there are none here) and belongs in version control, like `Cargo.lock`.

### The lakefile

```text
name = "greeting"
version = "0.1.0"
defaultTargets = ["greeting"]

[[lean_lib]]
name = "Greeting"

[[lean_exe]]
name = "greeting"
root = "Main"
```

A lakefile describes one *package*, the unit of distribution and dependency, comparable to a Cargo package or a Cabal package. A package contains any number of *libraries* and *executables*, which Lake calls targets. Here there is one of each: the library `Greeting`, whose root module defaults to its name, and the executable `greeting`, whose `main` is in the module `Main`. By convention packages and executables are lowercase and libraries are capitalized, because a library's name is the first component of its module names. `lake build` with no arguments builds `defaultTargets`; `lake build Greeting` builds a named target. Dependencies on other packages are declared with `[[require]]` tables, which this chapter does not need.

The configuration can also be written in Lean, as `lakefile.lean`. `lake new greeting .lean` generates that form:

```lean,nocheck
import Lake
open Lake DSL

package "greeting" where
  version := v!"0.1.0"

lean_lib «Greeting» where
  -- add library configuration options here

@[default_target]
lean_exe "greeting" where
  root := `Main
```

The two formats describe the same things. TOML is the default and is enough for declarative configuration; the Lean form additionally allows custom targets, scripts, and anything else that needs computation, since it is a Lean program. Use TOML until it stops you.

`lake new` takes a template as a second argument: `std` (the default, a library and an executable), `exe`, `lib`, and `math-lax` or `math` for libraries that depend on Mathlib.

### Modules and imports

Each `.lean` file is a *module*, and its name is its path relative to the package root with slashes turned into dots: `Greeting/Basic.lean` is the module `Greeting.Basic`. `import` lines name modules and must come before anything else in the file. To add a module to the library, create the file and import it:

```lean,nocheck
-- Greeting/Smile.lean
def Expression.happy : String := "a big smile"
```

```lean,nocheck
-- Main.lean
import Greeting
import Greeting.Smile

def main : IO Unit :=
  IO.println s!"Hello, {hello}, with {Expression.happy}!"
```

```sh
lake build
lake exe greeting
```

```text
✔ [8/14] Built Greeting.Smile (279ms)
✔ [10/14] Built Greeting.Smile:c.o (69ms)
✔ [11/14] Built Main (290ms)
✔ [13/14] Built Main:c.o (84ms)
✔ [14/14] Built greeting:exe (146ms)
Build completed successfully (14 jobs).
Hello, world, with a big smile!
```

Three facts about this system differ from what Haskell, OCaml, or Rust would lead you to expect.

Modules and namespaces are unrelated. The module `Greeting.Smile` defines `Expression.happy`, in the namespace `Expression`, and `Greeting.Basic` defines `hello` in the root namespace. An `import` makes a file's declarations available under whatever names they were given; it never adds a prefix, and there is no qualified import. Libraries keep the two hierarchies aligned by convention, and nothing enforces it.

Imports are transitive. `Main` gets `hello` by importing `Greeting`, which imports `Greeting.Basic`. A library's root module is usually nothing but a list of imports, serving as the library's public face.

In files like these, every declaration is visible to importers unless it is marked `private`. A file that begins with the keyword `module` opts in to a newer scheme with the opposite default, where importers see only what is marked `public`. Lean's own library is written that way; the examples in this book are not.

Every file implicitly imports `Init`, the core library that holds the `Prelude` and everything used so far.

## Worked example: `feline`

`cat` copies each file named on its command line to standard output, in order. A `-` among the arguments, or no arguments at all, means standard input. A file that does not exist is reported on standard error, the remaining files are still processed, and the exit code is non-zero. `feline` does that much and no more. The finished project is in `examples/feline/`.

Start from the executable-only template:

```sh
lake new feline exe
```

which gives this `lakefile.toml`:

```text
name = "feline"
version = "0.1.0"
defaultTargets = ["feline"]

[[lean_exe]]
name = "feline"
root = "Main"
```

All the code goes in `Main.lean`. It has four definitions, built bottom-up.

### Copying a stream

`cat` must not read a whole file into memory, and must not assume its input is text. So the central loop reads a block of bytes and writes it out, until a read returns nothing:

```lean,nocheck
def bufsize : USize := 20 * 1024

/-- Copy a stream to standard output, one buffer at a time. -/
partial def dump (stream : IO.FS.Stream) : IO Unit := do
  let buf ← stream.read bufsize
  if buf.isEmpty then
    pure ()
  else
    let stdout ← IO.getStdout
    stdout.write buf
    dump stream
```

`IO.FS.Stream` is the type of things that can be read from and written to. It is a structure whose fields are functions:

```lean
#print IO.FS.Stream
```

```text
structure IO.FS.Stream : Type
number of parameters: 0
fields:
  IO.FS.Stream.flush : IO Unit
  IO.FS.Stream.read : USize → IO ByteArray
  IO.FS.Stream.write : ByteArray → IO Unit
  IO.FS.Stream.getLine : IO String
  IO.FS.Stream.putStr : String → IO Unit
  IO.FS.Stream.isTty : BaseIO Bool
constructor:
  IO.FS.Stream.mk (flush : IO Unit) (read : USize → IO ByteArray) (write : ByteArray → IO Unit) (getLine : IO String)
    (putStr : String → IO Unit) (isTty : BaseIO Bool) : IO.FS.Stream
```

A structure of closures, then, used the way other languages use an object or Rust a trait object. The standard streams are values of this type, a file handle (`IO.FS.Handle`, a wrapper around the operating system's handle) is converted to one with `IO.FS.Stream.ofHandle`, and you can build your own from six functions, which is handy for tests.

`read` takes the maximum number of bytes as a `USize`, the platform's unsigned word (C's `size_t`), which is why `bufsize` has that type; the 20 kB figure is arbitrary. It returns a `ByteArray`, a packed array of `UInt8`, and an empty array means end of input.

### Why `dump` is `partial`

Remove the `partial` keyword and Lean rejects the definition:

```text
error: fail to show termination for
  dump
with errors
failed to infer structural recursion:
Not considering parameter stream of dump:
  it is unchanged in the recursive calls
no parameters suitable for structural recursion

well-founded recursion cannot be used, `dump` does not take any (non-fixed) arguments
```

[*The Core Language*](02-core.md) explained that Lean accepts a recursive definition only when it can see that the recursion terminates, and that the usual evidence is an argument that gets structurally smaller with each call. `dump` has no such argument. It calls itself on the same `stream`, and whether it stops depends on the world: on a file it stops at the end, but point it at `/dev/zero`, or at the output of `yes`, and it runs forever. No termination proof exists because the function does not always terminate.

`partial` tells Lean to accept the definition anyway. The compiler generates the same code it would for any recursive function. Since the recursive call is the last thing `dump` does, that code is a loop: a variant with a one-byte buffer gets through 30 million iterations without growing the stack.

The cost is paid on the logical side. The kernel must never unfold a function that might not terminate, since unfolding is how it decides definitional equality and a non-terminating unfolding would hang type checking, or worse, allow a proof of something false. So a `partial` definition is presented to the kernel as an *opaque* constant: a name with a type and no body.

```lean
partial def loop (n : Nat) : Nat :=
  if n == 0 then 0 else loop (n - 1)

#eval loop 5

#print loop
```

```text
0
opaque loop : Nat → Nat
```

`loop` runs, and here it even terminates on every input, but as far as proofs are concerned nothing is known about it beyond its type:

```lean,nocheck
example : loop 0 = 0 := by rfl
```

```text
error: Tactic `rfl` failed: The left-hand side
  loop 0
is not definitionally equal to the right-hand side
  0
```

> **Dudley produces a witness**
>
> “I was here when it printed zero. I’m prepared to sign something.”
>
> His claim is quite modest, `loop 0 = 0`. Ask instead for
> `loop 0 = loop 0`. This time `rfl` works. You can check that the
> expressions agree without ever opening `loop`.
>
> “Suppose I put the zero test outside, in an ordinary function?”
>
> Try `def guarded (n : Nat) := if n == 0 then 0 else loop n`. Now
> `example : guarded 0 = 0 := rfl` works. The checker can take the first
> branch. Nobody has to testify about the second.

Two consequences follow. First, `partial` is a decision to give up proving things about that function, and about any property of its callers that depends on what it computes. Use it where termination is false or beside the point, as in a read loop or a server's main loop, and prefer a real termination argument (see [*Programs, Proofs, and Performance*](10-performance.md)) for functions you will want to reason about. Second, for an opaque constant to be consistent, its type must have at least one value, so Lean requires that the type of a `partial` function be provably nonempty. It is whenever the result type has a known value, as `IO Unit` and `Nat` do. A partial function of type `(n : Nat) → Fin n` is refused, because `Fin 0` is empty.

Unlike `unsafe`, `partial` is not contagious. Callers of `dump` are ordinary definitions.

### Opening files

```lean,nocheck
/-- Open a file for reading, or report on stderr that it is missing. -/
def fileStream (filename : System.FilePath) : IO (Option IO.FS.Stream) := do
  let fileExists ← filename.pathExists
  if not fileExists then
    let stderr ← IO.getStderr
    stderr.putStrLn s!"File not found: {filename}"
    pure none
  else
    let handle ← IO.FS.Handle.mk filename IO.FS.Mode.read
    pure (some (IO.FS.Stream.ofHandle handle))
```

`System.FilePath` is a one-field structure around `String` with path operations attached, so that paths and other strings stay distinct types. The return type `IO (Option IO.FS.Stream)` says that executing the action may or may not produce a stream, and that absence is an expected outcome the caller must match on, not an exception. `IO.FS.Handle.mk` opens the file; the name is unfortunate, since `mk` is conventionally a structure's constructor and this is an action that makes a system call. There is no `close`. A handle is closed when its last reference is dropped, and since Lean manages memory by reference counting (see [*Programs, Proofs, and Performance*](10-performance.md)), that moment is deterministic.

The check-then-open sequence has the usual race: the file can vanish between the two steps, in which case `Handle.mk` throws. The exercises return to this.

### Processing the arguments

```lean,nocheck
/-- Dump each argument in turn, carrying the exit code along. -/
def process (exitCode : UInt32) (args : List String) : IO UInt32 := do
  match args with
  | [] => pure exitCode
  | "-" :: args =>
    let stdin ← IO.getStdin
    dump stdin
    process exitCode args
  | filename :: args =>
    let stream ← fileStream ⟨filename⟩
    match stream with
    | none =>
      process 1 args
    | some stream =>
      dump stream
      process exitCode args

def main (args : List String) : IO UInt32 :=
  match args with
  | [] => process 0 ["-"]
  | _ => process 0 args
```

`process` is an accumulator-passing loop over the argument list. The exit code starts at 0, becomes 1 when a file is missing, and is returned when the list is exhausted. This function is not `partial`: each recursive call is on the tail of `args`, so the recursion is structural and Lean accepts it without comment, even though it calls the partial `dump`. The string literal `"-"` is a pattern like any other. `⟨filename⟩` is the anonymous constructor from [*The Core Language*](02-core.md), here building a `System.FilePath`. `main` maps the no-argument case onto the `-` case.

### Running it

Build, and make two test files (they are already present in `examples/feline/`):

```sh
lake build
echo "It's time to find a warm spot" > test1.txt
echo "and curl up!" > test2.txt
```

```text
✔ [2/5] Built Main (293ms)
✔ [4/5] Built Main:c.o (104ms)
✔ [5/5] Built feline:exe (136ms)
Build completed successfully (5 jobs).
```

Files are concatenated in order:

```sh
lake exe feline test1.txt test2.txt
```

```text
It's time to find a warm spot
and curl up!
```

The cat has found a warm spot. Give it something to do before it curls
up. Put a dash between the two file names to read the middle of the
sentence from standard input.

```sh
echo "and purr" | ./.lake/build/bin/feline test1.txt - test2.txt
```

```text
It's time to find a warm spot
and purr
and curl up!
```

No arguments means standard input alone:

```sh
echo "It works!" | ./.lake/build/bin/feline
```

```text
It works!
```

One last test before trusting `feline` in a pipeline. Give it a missing
file followed by a good one. Predict the last line in particular. Does
the successful read get to change the exit code back to zero?

```sh
./.lake/build/bin/feline nope.txt test2.txt; echo "exit=$?"
```

```text
File not found: nope.txt
and curl up!
exit=1
```

Find the call immediately after `dump stream` in `process`. Passing
`exitCode` on unchanged is what keeps the evidence of the earlier
failure. Changing that one argument to `0` would make the output look
right to a person and tell a shell script that everything went well.

And a path that exists but cannot be read shows what an uncaught `IO.Error` looks like, with the exit code the run-time system assigns:

```sh
./.lake/build/bin/feline .; echo "exit=$?"
```

```text
uncaught exception: inappropriate type (error code: 21, illegal operation on a directory)
exit=1
```

### Tightening with nested actions

`dump` and `fileStream` each bind names that are used once. With nested actions they shrink:

```lean
namespace Feline

def bufsize : USize := 20 * 1024

partial def dump (stream : IO.FS.Stream) : IO Unit := do
  let buf ← stream.read bufsize
  if buf.isEmpty then
    pure ()
  else
    (← IO.getStdout).write buf
    dump stream

def fileStream (filename : System.FilePath) : IO (Option IO.FS.Stream) := do
  if not (← filename.pathExists) then
    (← IO.getStderr).putStrLn s!"File not found: {filename}"
    pure none
  else
    let handle ← IO.FS.Handle.mk filename IO.FS.Mode.read
    pure (some (IO.FS.Stream.ofHandle handle))

end Feline
```

Both uses are safe under the lifting rule. `(← IO.getStdout)` sits in a statement inside the `else` arm of a statement-level `if`, so it lifts to that arm and runs only when there is something to write. `(← filename.pathExists)` is the condition of the `if` and must run first in any case. `handle` could be inlined as well, but the resulting line is harder to read than the two it replaces.

### Exercises

The first two fit in your scratch file. For an afternoon with `feline`,
pick a feature you would like it to have. Exercises 4 and 5 go together
and borrow the idea of a budget from `divFuel`.

1. Without running it, write out the `let x ← …` form that the elaborator produces for the body of `(← IO.getStdout).putStrLn s!"{(← getNumB) - (← getNumA)}"`. Predict the order of the printed letters, then check with `#eval`.
2. This definition is rejected. Say why, in terms of where the nested action would be lifted to, and fix it so that `getNumB` is executed only for the `none` case.

   ```lean,nocheck
   def orB (x : Option Nat) : IO Nat := do
     let n := match x with
       | some k => k
       | none => (← getNumB)
     pure n
   ```
3. Add a `--help` argument to `feline` that prints a usage message to standard output and exits with code 0 without reading anything. Decide what `feline --help test1.txt` should do and make `process` or `main` agree with you.
4. `process` is structurally recursive and `dump` is `partial`. Rewrite `dump` to take a `fuel : Nat` argument that decreases on each read, so that `partial` can be dropped. What does the function now do on `/dev/zero`, and what have you gained and lost? Keep this version in mind when you reach [*Programs, Proofs, and Performance*](10-performance.md).
5. Build an `IO.FS.Stream` by hand, with `IO.FS.Stream.mk`, whose `read` returns the bytes of `"meow\n"` forever (`String.toUTF8` gives a `ByteArray`) and whose other fields do nothing. Test the fuelled `dump` from the previous exercise on it under `#eval`. Passing the same stream to `Feline.dump` would hang the editor; explain why Lean could not have warned you.
6. Extract `bufsize`, `dump`, and `fileStream` into a library `Feline` in the same package: add a `[[lean_lib]]` entry, create `Feline.lean` and `Feline/Stream.lean`, and import the library from `Main.lean`. Confirm with `lake build` that touching `Main.lean` no longer recompiles the stream code.

## What to keep

- `IO α` is the type of actions. Evaluating an expression of that type has no effects; executing the action does, and only the run-time system (via `main`) and `#eval` execute. There is no way to perform effects from a function without `IO` in its type, short of `unsafe`.
- `main` is `IO Unit`, `IO UInt32`, or `List String → IO UInt32`. An uncaught `IO.Error` exits with code 1.
- In `do`: `let x ← act` executes and binds, `let x := e` is pure, the last statement gives the result, and `pure` (not `return`) wraps a value.
- `(← act)` lifts to the nearest enclosing `do` statement and executes before it, unconditionally. It is rejected inside the arms of a term-level `if`, `match`, or `fun`; make the conditional a statement or an action instead.
- `if` and `match` as `do` statements have implicit `do` arms, and `if` may omit `else`.
- `lean --run File.lean` for one file. Otherwise `lake new name [exe|lib]`, `lake build`, `lake exe name args`; the binary lands in `.lake/build/bin`. `lean-toolchain` pins the compiler version.
- A package holds libraries and executables. Module `A.B.C` is file `A/B/C.lean`. Imports are transitive, and modules do not create namespaces.
- `partial def` skips the termination check for functions that may run forever. The compiled code is unaffected; the kernel sees an opaque constant, so nothing can be proved about it, and the function's type must be provably nonempty.
- `IO.FS.Stream` is a structure of `IO` functions; `read` returns a `ByteArray`, empty at end of input. Handles close when no longer referenced.
