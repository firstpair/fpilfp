# Monad Transformers and Imperative `do`

Here's the start of a directory listing from a little program called
`doug`. It's named for the Douglas fir. Watch the indentation when the
program gets back from visiting `b`.

```text
├── doug-demo/
│   ├── a/
│   │   ├── b/
│   │   │   ├── c/
│   │   │   ├── hello
│   │   ├── d/
…
```

The file `hello` belongs to `b`. The directory `d` is a sibling of `b`.
Somewhere in our program we have to remember the old indentation while
using the new one. A recursive function can pass it around by hand.
We'll try that first. Then we'll arrange for the old indentation to
come back on its own.

Reading the file system takes `IO`. Keeping track of a local setting
sounds like the `Reader` from [*Functors, Applicatives, and
Monads*](06-monads.md). A transformer lets us use both. If the table
below is your first encounter with transformers, read the first row
and come back for the others when we need them.

## Transformers in One Page

A monad transformer is a function on monads. It takes a monad `m` and returns a monad that does everything `m` does plus one more effect.

| Transformer | Unfolds to | Adds |
|---|---|---|
| `ReaderT ρ m α` | `ρ → m α` | a read-only environment of type `ρ` |
| `StateT σ m α` | `σ → m (α × σ)` | a state of type `σ` |
| `ExceptT ε m α` | `m (Except ε α)` | failure with an error of type `ε` |
| `OptionT m α` | `m (Option α)` | failure with no information |

(The Greek letters are Lean's habit for these roles: `ρ` is `\rho`, `σ` is `\sigma`, `ε` is `\epsilon` or `\eps`. They are ordinary type variables.)

Each row needs three things to be usable. First, the type itself, which in Lean is a plain `def`, not a newtype. Second, an instance `[Monad m] : Monad (T m)`, so that the result is again a monad and can be transformed further. Third, a way to run an `m` action inside `T m`, called lifting. Stack the rows on a base monad and you have an application monad: `StateT Nat (ReaderT Config IO)` is `IO` with a configuration and a counter. When the stack should be pure, the base is `Id`, the monad with no effects, and `StateT σ Id` is the `State σ` of [*Functors, Applicatives, and Monads*](06-monads.md) (the library calls it `StateM σ`).

If you have used transformers before, the rest of the kit will look familiar, and you can read the next two sections for the differences: transformers are transparent function types with no `runReaderT` wrapper, lifting is a type class that the elaborator applies without being asked, and the effect classes (`MonadState` and friends) use out-params where mtl uses functional dependencies. If you have not, the running example shows why anyone wants this.

## `doug`: a Configuration Threaded through `IO`

Christiansen’s `doug` is a small clone of Unix `tree`. The flag `--ascii` trades the box-drawing characters for plain ASCII ones. The complete program is a Lake package in `examples/doug/`.

Two pieces of information travel down the recursion: the choice of character set, and the prefix to print before each line, which grows as the traversal descends.

```lean
structure Config where
  useASCII : Bool := false
  currentPrefix : String := ""

def Config.preFile (cfg : Config) : String :=
  if cfg.useASCII then "|--" else "├──"

def Config.preDir (cfg : Config) : String :=
  if cfg.useASCII then "|  " else "│  "

def Config.fileName (cfg : Config) (file : String) : String :=
  s!"{cfg.currentPrefix}{cfg.preFile} {file}"

def Config.dirName (cfg : Config) (dir : String) : String :=
  s!"{cfg.currentPrefix}{cfg.preFile} {dir}/"

def Config.inDirectory (cfg : Config) : Config :=
  { cfg with currentPrefix := cfg.preDir ++ " " ++ cfg.currentPrefix }
```

A path is shown as a file, shown as a directory, or skipped (the navigation entries `.` and `..`). Classifying it needs the file system, so it lives in `IO`:

```lean
inductive Entry where
  | file : String → Entry
  | dir : String → Entry

def toEntry (path : System.FilePath) : IO (Option Entry) := do
  match path.components.getLast? with
  | none => pure (some (.dir ""))
  | some "." | some ".." => pure none
  | some name =>
    pure (some (if (← path.isDir) then .dir name else .file name))

def dirLT (e1 e2 : IO.FS.DirEntry) : Bool :=
  e1.fileName < e2.fileName
```

### Passing the Configuration by Hand

In this version we pass a `Config` to every function that needs to know how far to indent.

```lean
namespace Explicit

def showFileName (cfg : Config) (file : String) : IO Unit :=
  IO.println (cfg.fileName file)

def showDirName (cfg : Config) (dir : String) : IO Unit :=
  IO.println (cfg.dirName dir)

partial def dirTree (cfg : Config) (path : System.FilePath) : IO Unit := do
  match ← toEntry path with
  | none => pure ()
  | some (.file name) => showFileName cfg name
  | some (.dir name) =>
    showDirName cfg name
    let contents ← path.readDir
    let newConfig := cfg.inDirectory
    (contents.qsort dirLT).forM fun d => dirTree newConfig d.path

end Explicit
```

`dirTree` is `partial` because nothing tells Lean that a directory tree is finite, and with symbolic links it need not be. The entries are sorted so the output is deterministic.

Try substituting `cfg` for `newConfig` in the last line. Both have
the right type. Lean may warn that we've left a variable unused, but
the program still compiles. Sketch the first few lines of the tree
it would print. What happened to `hello`?

Every call now gets the original prefix. All those carefully nested
directories look like neighbors. Put `newConfig` back. We'd like to
keep the indentation local to each directory while giving ourselves
fewer opportunities to pass the wrong value.

### `ReaderT`, Defined

The `Reader ρ` monad of [*Functors, Applicatives, and Monads*](06-monads.md) was the function type `ρ → α`. To combine it with `IO`, let the function return an `IO` action, or an action in any monad at all:

```lean
namespace Kit

def ReaderT (ρ : Type u) (m : Type u → Type v) (α : Type u) : Type (max u v) :=
  ρ → m α

instance [Monad m] : Monad (ReaderT ρ m) where
  pure x := fun _ => pure x
  bind result next := fun env => do
    let v ← result env
    next v env

def ReaderT.read [Monad m] : ReaderT ρ m ρ :=
  fun env => pure env
```

This is the library's definition, reproduced in a namespace. Inside the instance, the `pure` on the right and the `do` in `bind` belong to the inner monad `m`: `bind` hands the same environment to both halves and lets `m` sequence them. Since `ReaderT ρ m α` is a function type, running an action is function application. The library provides `ReaderT.run` for readability, but it is the identity. Haskell readers should notice what is missing: no `newtype`, no `ReaderT` constructor to wrap and `runReaderT` to unwrap. Lean's instance search works on the name `ReaderT` without unfolding it, so a `def` is enough to keep instances apart.

The universe annotations say that `ρ` and `α` live in the same universe, because `read` returns the environment as a result, of type `m ρ`.

### Lifting Is Automatic

`IO.println "…"` has type `IO Unit`. In a `do`-block of type `ReaderT Config IO Unit` it is the wrong type, and in Haskell you would write `lift (putStrLn …)` or `liftIO (putStrLn …)`. Lean has the same notion as a class:

```lean,nocheck
class MonadLift (m : semiOutParam (Type u → Type v)) (n : Type u → Type w) where
  monadLift : {α : Type u} → m α → n α
```

An instance `MonadLift m n` says that any `m` action can be run as an `n` action. For our `ReaderT`, lifting ignores the environment:

```lean
instance : MonadLift m (ReaderT ρ m) where
  monadLift action := fun _ => action

def greet : ReaderT String IO Unit := do
  let name ← ReaderT.read
  IO.println s!"Hello, {name}!"

#eval greet "Lean"
```

```text
Hello, Lean!
```

Nothing in `greet` says "lift", yet an `IO` action sits in a `ReaderT String IO` block. When the elaborator expects an action in monad `n` and finds one in a different monad `m`, it searches for a lift from `m` to `n` and inserts it, the same way it inserts coercions. Printing the elaborated definition shows the inserted call (`liftM` is a synonym for `monadLift`):

```lean
#print greet

end Kit
```

```text
def Kit.greet : ReaderT String IO Unit :=
do
  let name ← ReaderT.read
  liftM (IO.println (toString "Hello, " ++ toString name ++ toString "!"))
```

The search does not use `MonadLift` directly. It uses `MonadLiftT`, the reflexive-transitive closure of `MonadLift`, defined by two instances: every monad lifts to itself, and if `m` lifts to `n` through any number of steps and `n` lifts to `o` in one step, then `m` lifts to `o`. So an `IO` action can be used unchanged at any depth of a stack:

```lean
#synth MonadLiftT IO (StateT Nat (ReaderT Config IO))
```

```text
instMonadLiftTOfMonadLift IO (ReaderT Config IO) (StateT Nat (ReaderT Config IO))
```

You write `MonadLift` instances, one per transformer, each for a single layer. You never write `MonadLiftT` instances, and you rarely write `monadLift` in a program. There is no `MonadIO` class and no `liftIO`, because `MonadLiftT IO m` already says it. The lift is also not specific to `do`: `def hi : ReaderT Nat IO Unit := IO.println "hi"` elaborates, with the lift inserted around the right-hand side.

A lift should be a monad morphism: lifting `pure x` gives `pure x`, and lifting commutes with `bind`. Lean does not check this. The class `LawfulMonadLift` states the two laws, for instances whose proofs someone has written.

> **Dudley finds his name in the greeting**
>
> “Lifting ignores the environment. I’ve underlined it. Then how does
> the printer know my name?”
>
> Supply `"Dudley"` to `greet`. The `read` action gets the string.
> Substitute it for `name` in the next line. You now have
> `IO.println "Hello, Dudley!"`. The lift wraps *that whole action* in a
> function that can ignore its argument.
>
> “Change only the argument to that last function to `"Gertrude"`.”
>
> It will still say hello to Dudley. To greet Gertrude, give her name to
> `greet` at the start.
>
> He crosses out the underline. Then he puts it back.

### `read`, `withReader`, and the Final Program

From here on the chapter uses the library's `ReaderT`. The program's monad gets a name:

```lean
abbrev ConfigIO := ReaderT Config IO
```

It is an `abbrev`, not a `def`, so that instance search sees through `ConfigIO` to `ReaderT Config IO` and finds all the library instances. A `def` would hide them and you would have to restate each one.

The library's `read` is not tied to `ReaderT`. It is the method of a class, so that any monad with a readable environment can offer it:

```lean,nocheck
class MonadReader (ρ : outParam (Type u)) (m : Type u → Type v) where
  read : m ρ
```

The environment type is an out-param (see [*Type Classes*](05-classes.md)): the monad determines it. That is why `(← read).fileName file` below needs no annotation. The monad is `ConfigIO`, instance search answers `ρ := Config`, and the field access resolves. Haskell's `ask` is `read`; there is no `asks`, since `(← read).field` does the job.

```lean
def showFileName (file : String) : ConfigIO Unit := do
  IO.println ((← read).fileName file)

def showDirName (dir : String) : ConfigIO Unit := do
  IO.println ((← read).dirName dir)
```

Descending into a directory runs the recursive calls under a modified configuration. The operation is `withReader`, which is `local` in Haskell and cats. It comes from a second class, `MonadWithReader ρ m`, with the single method `withReader : (ρ → ρ) → m α → m α`; for `ReaderT` it is `fun change action => fun env => action (change env)`.

```lean
partial def dirTree (path : System.FilePath) : ConfigIO Unit := do
  match ← toEntry path with
  | none => pure ()
  | some (.file name) => showFileName name
  | some (.dir name) =>
    showDirName name
    let contents ← path.readDir
    withReader (·.inDirectory) do
      (contents.qsort dirLT).forM fun d => dirTree d.path
```

`toEntry path` and `path.readDir` are `IO` actions, lifted without comment. The two-configurations hazard is gone: inside the `withReader` block the extended configuration is the only one there is, and outside it the old one is back.

`main` parses the arguments and supplies the initial environment with `.run`:

```lean
def usage : String :=
  "Usage: doug [--ascii]
Options:
\t--ascii\tUse ASCII characters to display the directory structure"

def configFromArgs : List String → Option Config
  | [] => some {}
  | ["--ascii"] => some { useASCII := true }
  | _ => none

def main (args : List String) : IO UInt32 := do
  match configFromArgs args with
  | some config =>
    (dirTree (← IO.currentDir)).run config
    pure 0
  | none =>
    IO.eprintln s!"Didn't understand argument(s) {" ".intercalate args}\n"
    IO.eprintln usage
    pure 1
```

The project has the usual three files (see [*Programs, IO, and Lake*](03-programs.md)): `Main.lean` with the definitions above, a `lean-toolchain`, and this `lakefile.toml`:

```text
name = "doug"
version = "0.1.0"
defaultTargets = ["doug"]

[[lean_exe]]
name = "doug"
root = "Main"
```

Build it, make a small directory tree, and run it there. The shell
variable saves the path to the executable before we change directories.

```sh
$ cd examples/doug && lake build
$ doug="$PWD/.lake/build/bin/doug"
$ mkdir -p /tmp/doug-demo && cd /tmp/doug-demo
$ mkdir -p a/b/c a/d a/e/f
$ touch a/b/hello a/d/another-file a/e/still-another-file-again
$ "$doug"
```

```text
├── doug-demo/
│   ├── a/
│   │   ├── b/
│   │   │   ├── c/
│   │   │   ├── hello
│   │   ├── d/
│   │   │   ├── another-file
│   │   ├── e/
│   │   │   ├── f/
│   │   │   ├── still-another-file-again
```

Try `"$doug" --ascii`. Check the indentation of `d` against `b`.

```text
|-- doug-demo/
|   |-- a/
|   |   |-- b/
|   |   |   |-- c/
|   |   |   |-- hello
|   |   |-- d/
|   |   |   |-- another-file
|   |   |-- e/
|   |   |   |-- f/
|   |   |   |-- still-another-file-again
```

### Exercises

1. Add a `-a` option to `doug`. Without it, entries whose names begin with a dot are hidden. Which function has to change, and does its type?
2. Let `doug` take a starting directory as an optional argument.
3. Write `def hi : StateT Nat (ReaderT Config IO) Unit := IO.println "hi"` and `#print` it. Then replace the right-hand side with an explicit term built from `MonadLift.monadLift` only, one call per layer.

## The Construction Kit

The other three transformers follow the pattern of `ReaderT`: a `def`, a `Monad` instance that assumes one for `m`, a `MonadLift` instance. Then come the classes that let a program name the effects it needs without naming the stack.

### `OptionT`

`IO (Option α)` is an action that may come back empty-handed. Naming that shape gives the transformer:

```lean
namespace Kit

def OptionT (m : Type u → Type v) (α : Type u) : Type v :=
  m (Option α)
```

Try the instance that follows directly from the definition. Lean objects here.

```lean,nocheck
instance [Monad m] : Monad (OptionT m) where
  pure x := pure (some x)
  bind action next := do
    match ← action with
    | none => pure none
    | some v => next v
```

```text
error: Application type mismatch: The argument
  some x
has type
  Option α✝
but is expected to have type
  α✝
in the application
  pure (some x)
error: failed to synthesize instance of type class
  Pure (OptionT m)
…
```

This is the price of transformers being plain definitions. The expected type of the right-hand side is `OptionT m α`, so Lean looks for `pure` in the monad `OptionT m`, the instance being defined, when the intent was `pure` in `m` at the type `Option α`. A Haskell newtype constructor would mark the boundary. In Lean you mark it with two identity functions whose types do the same job:

```lean
def OptionT.mk (x : m (Option α)) : OptionT m α := x
def OptionT.run (x : OptionT m α) : m (Option α) := x

instance [Monad m] : Monad (OptionT m) where
  pure x := OptionT.mk (pure (some x))
  bind action next := OptionT.mk do
    match ← action with
    | none => pure none
    | some v => next v

instance [Monad m] : MonadLift m (OptionT m) where
  monadLift action := OptionT.mk do pure (some (← action))
```

The argument of `OptionT.mk` has expected type `m (Option α)`, so everything inside it elaborates in `m`. The library defines its transformers this way, and `mk`/`run` are the idiom whenever you need to step between a transformed monad and its representation.

`OptionT m` also gets an `Alternative` instance, with `failure` and the `<|>` operator from [*Functors, Applicatives, and Monads*](06-monads.md). The second argument of `orElse` is a thunk, so the alternative runs only if the first action fails:

```lean
instance [Monad m] : Alternative (OptionT m) where
  failure := OptionT.mk (pure none)
  orElse x y := OptionT.mk do
    match ← x with
    | some result => pure (some result)
    | none => y ()
```

> **Dudley puts the question mark outside**
>
> He writes `IO (Option String)` and `Option (IO String)` on his cuff.
> “Do I have to make the telephone call?”
>
> In the first case you have an action. Run it to find out whether
> there’s a message. In the second case you can inspect the outer
> `Option` right now. If it’s `none`, you haven’t even got a call to
> make.
>
> “And `OptionT IO String`?”
>
> Unfold it once. The `IO` is on the outside. The call may already have
> cost you a dime by the time you learn there’s no message.
>
> Dudley inspects his other cuff. “I wrote that down yesterday.”

### `ExceptT` and `StateT`

`ExceptT` is `OptionT` with an error value in place of `none`. It has two lifts: one from `m`, which wraps results in `ok`, and one from the pure monad `Except ε`, so that a function returning `Except ε α` can be called from any `ExceptT ε m` block.

```lean
def ExceptT (ε : Type u) (m : Type u → Type v) (α : Type u) : Type v :=
  m (Except ε α)

def ExceptT.mk {ε α : Type u} (x : m (Except ε α)) : ExceptT ε m α := x

instance {ε : Type u} {m : Type u → Type v} [Monad m] : Monad (ExceptT ε m) where
  pure x := ExceptT.mk (pure (.ok x))
  bind result next := ExceptT.mk do
    match ← result with
    | .error e => pure (.error e)
    | .ok x => next x

instance [Monad m] : MonadLift m (ExceptT ε m) where
  monadLift action := ExceptT.mk (.ok <$> action)

instance [Monad m] : MonadLift (Except ε) (ExceptT ε m) where
  monadLift action := ExceptT.mk (pure action)
```

The explicit `{ε α : Type u}` on `ExceptT.mk` is needed. Left to itself, Lean gives `ε` and `α` separate universe variables, the definition of `ExceptT` wants one, and the `Monad` instance then fails with "stuck at solving universe constraint". When you see that message, look for a universe that one definition shares and another does not.

`StateT` threads the state through `m`:

```lean
def StateT (σ : Type u) (m : Type u → Type v) (α : Type u) : Type (max u v) :=
  σ → m (α × σ)

instance [Monad m] : Monad (StateT σ m) where
  pure x := fun s => pure (x, s)
  bind result next := fun s => do
    let (v, s') ← result s
    next v s'

instance [Monad m] : MonadLift m (StateT σ m) where
  monadLift action := fun s => do pure (← action, s)

end Kit
```

Back to the library versions. This `OptionT IO` program reads two environment variables, with a default for the first:

```lean
def envVar (name : String) : OptionT IO String :=
  OptionT.mk (IO.getEnv name)

def endpoint : OptionT IO String := do
  let host ← envVar "FPIL_HOST" <|> pure "localhost"
  IO.println s!"host is {host}"
  let port ← envVar "FPIL_PORT"
  IO.println s!"port is {port}"
  pure s!"{host}:{port}"

#eval endpoint.run
```

```text
host is localhost
none
```

`IO.getEnv name` already has the shape `IO (Option String)`, and `OptionT.mk` reinterprets it as an action that can fail. Had it been written bare inside the `do`, it would have been lifted, and `host` would have been an `Option String`. The second lookup fails, the rest of the block is skipped, and `.run` exposes the `IO (Option String)` underneath.

### Classes of Effects

`throw`, `get`, and `read` are not functions of particular transformers. Each is a method of a class indexed by the monad, and the transformers are instances:

```lean,nocheck
class MonadExcept (ε : outParam (Type u)) (m : Type v → Type w) where
  throw : ε → m α
  tryCatch : m α → (ε → m α) → m α

class MonadState (σ : outParam (Type u)) (m : Type u → Type v) where
  get : m σ
  set : σ → m PUnit
  modifyGet : (σ → α × σ) → m α
```

(`PUnit` is `Unit` made universe-polymorphic.) These are mtl's `MonadError` and `MonadState`, with out-params in place of functional dependencies. A function can then demand effects and leave the monad open:

```lean
inductive DivError where
  | divByZero
  | notANumber : String → DivError
deriving Repr

def asNumber [Monad m] [MonadExcept DivError m] (s : String) : m Int :=
  match s.toInt? with
  | none => throw (.notANumber s)
  | some i => pure i

def divide [Monad m] [MonadExcept DivError m] (n k : String) : m Int := do
  let d ← asNumber k
  if d == 0 then throw .divByZero
  pure ((← asNumber n) / d)

def divFrontend [Monad m] [MonadExcept DivError m] (n k : String) : m String :=
  try
    pure (toString (← divide n k))
  catch
    | .divByZero => pure "Division by zero!"
    | .notANumber s => pure s!"Not a number: \"{s}\""
```

`try … catch`, which [*Functors, Applicatives, and Monads*](06-monads.md) used in `IO`, is syntax for `tryCatch` and so works in every monad with a `MonadExcept` instance. Because `ε` is an out-param, `.divByZero` and the patterns after `catch` resolve against `DivError` without annotation. The same three functions run in a pure monad, over `IO`, or under a state layer that has nothing to do with them:

```lean
#eval (divide "8" "0" : Except DivError Int)
#eval (divFrontend "8" "0" : Except DivError String)
#eval (divFrontend "8" "two" : ExceptT DivError IO String).run
#eval (divFrontend "8" "2" : StateT Nat (Except DivError) String).run' 0
```

```text
Except.error (DivError.divByZero)
Except.ok "Division by zero!"
Except.ok "Not a number: \"two\""
Except.ok "4"
```

The last line works because the effect classes lift through the other transformers. `StateT Nat (Except DivError)` is not itself an exception monad, but the library has an instance saying that `StateT σ m` supports exceptions whenever `m` does, and similar instances for each pair of effect and transformer. `IO` is an instance too, with `ε := IO.Error`, and so is `Option`, with `ε := Unit`.

For state, `get` and `set` are joined by `modify`, which applies a function to the state, and `modifyGet`, which also returns a result. Prefer `modify` to a `get` followed by a `set`: there is no second variable to confuse with the first, and the state is not held by two references at once, which matters for in-place update (see [*Programs, Proofs, and Performance*](10-performance.md)).

```lean
def count [Monad m] [MonadState Nat m] (p : α → m Bool) : List α → m Unit
  | [] => pure ()
  | x :: xs => do
    if ← p x then modify (· + 1)
    count p xs

def noisy (n : Nat) : StateT Nat IO Bool := do
  IO.println s!"checking {n}"
  pure (n > 2)

#eval (count (fun n => pure (n % 2 == 0)) [1, 2, 3, 4] : StateM Nat Unit).run 0
#eval (count noisy [1, 2, 3, 4]).run 0
```

```text
((), 2)
checking 1
checking 2
checking 3
checking 4
((), 2)
```

`count` knows nothing about `IO`. Its predicate runs in whatever `m` the caller picks, and in the second call that `m` prints. (The `if` without an `else` is the statement form from [*Programs, IO, and Lake*](03-programs.md); the missing arm is `pure ()`.)

### The `…Of` Classes

Out-params make `get` convenient and also limit it: one monad, one state type. Stack two `StateT` layers and `get` can only mean one of them.

Each effect class therefore comes in two versions. `MonadStateOf σ m` has the same methods as `MonadState σ m`, but `σ` is a `semiOutParam`: if the type is known when the search starts, it is used to pick the instance, and if it is unknown, the search fills it in. Transformers implement the `Of` class, and a single library instance derives `MonadState` from it. Functions with `The` in the name take the type as an explicit argument:

```lean
abbrev Two := StateT Nat (StateT String Id)

def useTwo : Two Unit := do
  let n ← get                          -- the outer state: Nat
  modifyThe String (· ++ toString n)
  let s ← getThe String
  set (s ++ "!")                       -- chosen by the argument's type
  set (n + 1)

#eval useTwo.run 5 |>.run "s"
```

```text
(((), 6), "s5!")
```

(`|>.run` is the pipeline with method lookup from [*The Core Language*](02-core.md); it saves the parentheses around `useTwo.run 5`.) Plain `get` commits to the outermost state, so `let s : String ← get` fails here with "failed to synthesize instance of type class `MonadState String Two`". `getThe String` asks the `Of` class directly, and the instance that lifts state through a `StateT` layer finds the inner one. The same pairing exists for the other effects: `MonadExceptOf` with `throwThe` and `tryCatchThe`, `MonadReaderOf` with `readThe`. Write programs against the plain classes, and reach for the `Of` forms when a stack has two layers of one kind.

### Exercises

1. Define `WriterT`-style logging in the `Kit` namespace: `def LogT (ω : Type) (m : Type → Type) (α : Type) := m (α × List ω)`, with `Monad` and `MonadLift` instances and a `tell` operation. Use `LogT.mk` to get the instance past the elaborator.
2. Add a `StateT` layer to `doug` that counts files and directories, and print `Viewed 3 files in 7 directories.` at the end. How many existing lines had to change, and why so few?
3. Give `Kit.StateT` an instance of the library's `MonadStateOf`. Check that `get` and `modify` then work in a `Kit.StateT Nat IO` block.

## Order Matters

The input is `"hello!"`. Our program counts vowels and consonants.
It gets through five letters, then trips over the exclamation point.

Would you keep those five letters? If you're counting the letters
of accepted words, keeping them sounds like a bug. If you're collecting
statistics about how far the parser got, throwing them away sounds
like one. Choose a job for the program before you read the code.

We'll write the counter once. `MonadState` lets it update the counts
and `MonadExcept` lets it complain. Then we'll use the same two
transformers in opposite orders.

```lean
structure LetterCounts where
  vowels : Nat
  consonants : Nat
deriving Repr

inductive Err where
  | notALetter : Char → Err
deriving Repr

def vowels := "aeiouyAEIOUY"
def consonants := "bcdfghjklmnpqrstvwxzBCDFGHJKLMNPQRSTVWXZ"

def countLetters [Monad m] [MonadState LetterCounts m] [MonadExcept Err m]
    (str : String) : m Unit :=
  str.toList.forM fun c => do
    if c.isAlpha then
      if vowels.contains c then
        modify fun st => { st with vowels := st.vowels + 1 }
      else if consonants.contains c then
        modify fun st => { st with consonants := st.consonants + 1 }
    else throw (.notALetter c)

abbrev M1 := StateT LetterCounts (ExceptT Err Id)
abbrev M2 := ExceptT Err (StateT LetterCounts Id)
```

On good input the two differ only in how the result is nested:

```lean
#eval countLetters (m := M1) "hello" ⟨0, 0⟩
#eval countLetters (m := M2) "hello" ⟨0, 0⟩
```

```text
Except.ok ((), { vowels := 2, consonants := 3 })
(Except.ok (), { vowels := 2, consonants := 3 })
```

Now put the exclamation point back. In the two successful results
above, imagine replacing each whole `Except.ok …` with an error.
Which counts would still be on the page?

```lean
#eval countLetters (m := M1) "hello!" ⟨0, 0⟩
#eval countLetters (m := M2) "hello!" ⟨0, 0⟩
```

```text
Except.error (Err.notALetter '!')
(Except.error (Err.notALetter '!'), { vowels := 2, consonants := 3 })
```

Unfold the types and the reason is on the page. `M1 α` is `LetterCounts → Except Err (α × LetterCounts)`: the state is inside the `Except`, so an error has no state to return. `M2 α` is `LetterCounts → Except Err α × LetterCounts`: a state always comes back, next to either an error or a value.

> **Dudley audits a catastrophe**
>
> “I’ve written five perfectly good letters. I admit to the exclamation
> point. Where are my five letters?”
>
> Cover everything to the right of `Except Err` in the first type. If
> the result is an error, you have an `Err`. Uncover the success type.
> The counts are *inside* it. Now find the comma in the second result.
> The counts have a seat of their own beside the error.
>
> “Does that mean an error can take back the message I printed before I
> failed?”
>
> Try drawing the result type with a place for the paper to go back into
> the printer. The state here is the pair of counts.

We can make the difference visible even on a successful run. On an
error the handler counts the letters in `"Fallback"`. That word has
two vowels and six consonants. Write down the two final tallies before
you run the handler.

```lean
def countWithFallback [Monad m] [MonadState LetterCounts m] [MonadExcept Err m]
    (str : String) : m Unit :=
  try countLetters str
  catch _ => countLetters "Fallback"

#eval countWithFallback (m := M1) "hello!" ⟨0, 0⟩
#eval countWithFallback (m := M2) "hello!" ⟨0, 0⟩
```

```text
Except.ok ((), { vowels := 2, consonants := 6 })
(Except.ok (), { vowels := 4, consonants := 9 })
```

In `M1`, `throw` discards the state changes made since the `try`, and the handler starts from the state as it was there: a transaction that rolls back. In `M2` the changes survive the exception, which is how mutable variables and exceptions interact in most languages. Both behaviors are useful, and a signature as polymorphic as `countWithFallback`'s leaves the choice to the caller, which is more freedom than a function with a handler in it should usually grant.

Two transformers commute when swapping them changes only the packaging. Two `StateT` layers commute: `StateT σ (StateT σ' Id) α` is `σ → σ' → ((α × σ) × σ')`, and the other order differs in argument order and nesting of the result, nothing else. `ReaderT` commutes with everything in this chapter. `StateT` and `ExceptT` do not commute with each other, and in general you should assume two transformers do not until you have unfolded the types.

### Exercises

1. Unfold `ReaderT ρ (StateT σ Id) α` and `StateT σ (ReaderT ρ Id) α` and confirm that they commute. Do the same for `ReaderT` and `ExceptT`.
2. Unfold `OptionT (StateT σ Id) α` and `StateT σ (OptionT Id) α`. Write a small program using `<|>` and `modify` that returns different results in the two, and predict both before you run it.

## Imperative `do`

Put the stack diagrams aside for a while. If you've been waiting for
a chance to write a loop with a local variable and leave it halfway
through, here it is.

Lean accepts `let mut`, `for`, `break`, `continue` and early `return`
inside `do`. You can use all of them in a pure function. Once we've
tried them we'll follow the elaborator back to the ordinary terms the
kernel checks, and see which proofs still work.

The one-armed `if` and `unless c do …` of [*Programs, IO, and Lake*](03-programs.md) belong to the same family and work in every monad. The library has no `when` function; the one-armed `if` is what Lean has in its place.

### `return` Returns

In Haskell, `return` is another name for `pure`. In Lean, `pure x` is a value like any other and `return x` ends the enclosing `do`-block with result `x`, wherever it appears:

```lean
def find? (p : α → Bool) : List α → Option α
  | [] => none
  | x :: xs => do
    if p x then return x
    find? p xs
```

As the last statement of a block the two coincide, and Lean code uses both there. The unit of exit is the `do`-block, not the function, which you can see when a block sits inside a larger expression:

```lean
def greet (name : String) : String :=
  "Hello, " ++ Id.run do return name

#eval greet "David"
```

```text
"Hello, David"
```

`Id.run do …` is the idiom for `do`-notation in pure code: the block runs in the identity monad, and `Id.run` takes the result out.

### `for` Loops

`for x in xs do …` works for any collection type with a `ForIn` instance, which includes lists, arrays, ranges, options, and the standard maps and sets. The body may `break`, `continue`, or `return`:

```lean
def findFirst? (p : α → Bool) (xs : List α) : Option α := Id.run do
  for x in xs do
    if p x then return some x
  return none
```

Ranges are written with three dots. `a...b` includes `a` and excludes `b`, `a...=b` includes both, and `<` after the lower bound excludes it:

```lean
#eval (2...5).toList
#eval (2...=5).toList
#eval ('a'...='e').toList
```

```text
[2, 3, 4]
[2, 3, 4, 5]
['a', 'b', 'c', 'd', 'e']
```

These ranges work for any type with the needed instances, `Int` and `Fin n` among them, and a range whose lower bound exceeds its upper bound is empty. The older bracket form `[a:b]` and `[a:b:step]`, for `Nat` only, is common in existing code, and [*Programs, Proofs, and Performance*](10-performance.md) uses it. Lean 4.36 accepts it in a `for` loop without a deprecation warning, but its type is now named `Std.Legacy.Range` and it has no `toList`.

Several collections can be traversed in step by separating the clauses with commas. The loop ends when the shortest runs out:

```lean
def dot (xs : List Nat) (ys : Array Nat) : Nat := Id.run do
  let mut sum := 0
  for x in xs, y in ys do
    sum := sum + x * y
  return sum

#eval dot [1, 2, 3] #[10, 20]
```

```text
50
```

The form `for h : x in xs` also binds evidence that `x` came from `xs`. With a range over indices, that is the fact array indexing needs (see [*Propositions, Proofs, and Indexing*](04-evidence.md)), so `xs[i]` below is checked at compile time and has no bounds check at run time:

```lean
def printArray [ToString α] (xs : Array α) : IO Unit := do
  for h : i in 0...xs.size do
    IO.println s!"{i}: {xs[i]}"

#eval printArray #["fir", "spruce"]
```

```text
0: fir
1: spruce
```

Here `h : i ∈ 0...xs.size`, and the tactic that discharges index obligations knows how to turn that into `i < xs.size`. The bracket form binds evidence in the same way.

### `let mut`

`let mut` declares a variable that later statements may reassign with `:=`, or with `←` when the new value comes from an action. Patterns work on both sides.

```lean
def fib (n : Nat) : Nat := Id.run do
  let mut (a, b) := (0, 1)
  for _ in 0...n do
    (a, b) := (b, a + b)
  return a

def evenSquares (limit : Nat) : Array Nat := Id.run do
  let mut out := #[]
  for i in 0...=limit do
    if i * i > limit then break
    unless i % 2 == 0 do continue
    out := out.push (i * i)
  return out

#eval fib 10
#eval evenSquares 50
```

```text
55
#[0, 4, 16, 36]
```

Assignment targets are variables and patterns of variables, nothing else. Lean 4.36 has no `p.x := 5`, no `arr[i] := v`, and no `x += 1`. The first is rejected with the "cannot be mutated" error shown below, because `p.x` is read as a new variable name; the second is rejected as an invalid pattern; the third does not parse. Write `p := { p with x := 5 }`, `arr := arr.set! i v`, and `x := x + 1`. The line `out := out.push (i * i)` looks as if it copies an array per iteration. It does not: `out` is the only reference to the array, so `push` updates it in place, by the reference-counting rule that [*Programs, Proofs, and Performance*](10-performance.md) explains.

### `while` and `repeat`

`while c do …` and the unconditional `repeat …` complete the set:

```lean
def collatzSteps (n : Nat) : Nat := Id.run do
  let mut n := n
  let mut steps := 0
  while n != 1 do
    n := if n % 2 == 0 then n / 2 else 3 * n + 1
    steps := steps + 1
  return steps

#eval collatzSteps 27

def drain (stream : IO.FS.Stream) : IO Nat := do
  let mut bytes := 0
  let mut buf ← stream.read 1024
  while !buf.isEmpty do
    bytes := bytes + buf.size
    buf ← stream.read 1024
  return bytes
```

```text
111
```

Nobody knows whether `collatzSteps` terminates on every input, and yet the definition is accepted without `partial`. The recursion is not in your function. `while` is `repeat` with a guarded `break`, and `repeat` is a `for` over a one-element type, `Lean.Loop`. Its `ForIn` instance calls a library function, `repeatM`, whose iteration is a `partial def`. Since `partial` is not contagious (see [*Programs, IO, and Lake*](03-programs.md)), your definition stays an ordinary, non-recursive one. The cost comes due in proofs, in *Proofs Still Go Through* below.

### What the Compiler Does with It

Here is a loop with one mutable variable, and what Lean made of it:

```lean
def sumList (xs : List Nat) : Nat := Id.run do
  let mut total := 0
  for x in xs do
    total := total + x
  return total

#print sumList
```

```text
def sumList : List Nat → Nat :=
fun xs =>
  (have total := 0;
    do
    let __s ←
      forIn xs total fun x __s =>
          have total := __s;
          have total := total + x;
          pure (ForInStep.yield total)
    have total : Nat := __s
    pure total).run
```

No assignment is left. The loop became a call to `forIn`, the method of the `ForIn` class:

```lean,nocheck
class ForIn (m : Type u₁ → Type u₂) (ρ : Type u) (α : outParam (Type v)) where
  forIn {β} : ρ → β → (α → β → m (ForInStep β)) → m β

inductive ForInStep (α : Type u) where
  | done  : α → ForInStep α
  | yield : α → ForInStep α
```

`forIn` is a monadic left fold with an exit. The accumulator `β` holds the mutable variables that the body assigns (a tuple when there are several). The body receives an element and the current accumulator, and answers `yield` with the new accumulator to go on, or `done` to stop: `continue` is an early `yield`, `break` is `done`. Each `total := …` turned into a shadowing `have`, and after the loop `total` is rebound to the fold's result. Written by hand:

```lean
def sumList' (xs : List Nat) : Nat :=
  Id.run (forIn xs 0 fun x total => pure (ForInStep.yield (total + x)))
```

> **Dudley recognizes the loop**
>
> “May I do this one? Add up `[4, 7, 1]`. Start at zero. Hand the next
> fellow 4, then 11, then 12. That’s my old reduce.”
>
> Now stop as soon as the total reaches ten. Which message do you send
> on seeing the 7?
>
> “`.done 11`. I nearly said `.done 4`.”
>
> Why?
>
> “I thought I was declining the seven. I’m declining the rest of the
> list.”
>
> Try `.yield 11` at that same point. The last fellow gets to put in his
> one. Both messages carry a total. Only one asks for another visit.

An early `return` inside a loop adds a slot to the accumulator. The `#print` of `findFirst?` shows `forIn xs (none, ())` with a body that answers `ForInStep.done (some (some x), ())` when it hits the `return`, and a `match` after the loop that returns the stored value if there is one and otherwise carries on.

The design is easiest to remember in terms of this chapter's transformers, which is how its authors present it (Sebastian Ullrich and Leonardo de Moura, "'`do`' Unchained: Embracing Local Imperativity in a Purely Functional Language", ICFP 2022). A block with `let mut x : σ` runs in `StateT σ m`, where `m` is the block's own monad: assignment is `set`, reading is `get`. A block with `return` runs in `ExceptT α m`, with `return` as `throw` and a handler around the block that turns the thrown value into the result. `break` and `continue` are two more exception layers around the loop and around its body. The existing actions of `m` are lifted into the temporary stack by the automatic lifting you have already seen. Here are both loops in that style:

```lean
def sumListT (xs : List Nat) : Nat :=
  let loop : StateT Nat Id Unit := xs.forM fun x => modify (· + x)
  (Id.run (loop.run 0)).2

def findFirstT? (p : α → Bool) (xs : List α) : Option α :=
  let loop : ExceptT (Option α) Id Unit :=
    xs.forM fun x => if p x then throw (some x) else pure ()
  match Id.run loop.run with
  | .error result => result
  | .ok () => none
```

The elaborator emits the fused, tuple-passing form because it is cheaper, but the transformer reading predicts its behavior. The library makes the reading literal in one place: `ForM.forIn` builds a `forIn` for any type whose `ForM` instance is generic in the monad, by running `forM` in `StateT β (ExceptT β m)`. One prediction deserves a test. The state layer for a mutable variable sits on top of the block's monad, as `StateT` sits on top of `ExceptT` in `M1`, so an assignment made inside a `try` body is rolled back if the body throws:

```lean
def rolledBack : Except String Nat := do
  let mut x := 0
  try
    x := 1
    throw "oops"
  catch _ => pure ()
  return x

#eval rolledBack
```

```text
Except.ok 0
```

A Java or Python programmer would expect `1`. The same block in `IO`, throwing an `IO.Error`, also returns `0`. For a value that must survive the `throw`, use a state layer underneath the exceptions, or a reference (see *Real Mutable Cells* below).

### Where Mutation Stops

Since a mutable variable is a value threaded through one block, it cannot be assigned from anywhere the threading does not reach. A function passed to `forM` is such a place:

```lean,nocheck
def sumBad (xs : List Nat) : Nat := Id.run do
  let mut total := 0
  xs.forM fun x => do
    total := total + x
  return total
```

```text
error: Variable `total` cannot be mutated. Only variables declared using `let mut` can be mutated.
      If you did not intend to mutate but define `total`, consider using `let total` instead
```

The inner `do` is a new block in a new scope: the body of a `fun` that `forM` will call, with no way to hand a new `total` back. The same goes for a `do` under a local `let f := …` or `let rec`, or passed as an argument to any function. The rule: a nested `do` belongs to the enclosing block when it is in statement position there, as the arm of an `if` or `match`, the body of `for`, `while` or `unless`, or the right-hand side of `let y ← do …`. Under a `fun` or as a function argument it stands alone, and both `return` and assignment stop at its edge.

Reading a mutable variable from a closure is allowed, and it shows what "mutable" means here:

```lean
def snapshot : List Nat := Id.run do
  let mut x := 1
  let f := fun y => x + y
  x := 100
  return [f 1, x]

#eval snapshot
```

```text
[2, 100]
```

The closure captured the value `1`, because at that point `x` *is* `1`; the later assignment introduces a new binding that shadows the old one. In Rust the corresponding program does not compile (the closure borrows `x`, then `x` is assigned), and in Scala or JavaScript `f 1` would be `101`. Lean's `let mut` looks like Rust's and means something else: there is no memory cell, no aliasing, and nothing for a borrow checker to check.

### Proofs Still Go Through

Because `sumList` is a fold in disguise, the usual tools apply to it. The library's simp lemmas about `forIn` on lists rewrite the loop to `List.foldl` (tactics are the subject of [*Tactics, Induction, and Proofs*](09-tactics.md)):

```lean
theorem sumList_eq (xs : List Nat) : sumList xs = xs.foldl (· + ·) 0 := by
  simp [sumList]

example : sumList [1, 2, 3] = 6 := rfl
```

That is the practical argument for the whole design. You can transcribe an algorithm from a textbook, with its indices and accumulators, and what you get is a pure function with an equational theory, not a program you must model before you can reason about it.

Unbounded loops are harder. The `partial def` behind `while` and `repeat` is an opaque constant to the kernel, so even a closed instance does not compute inside a proof:

```lean,nocheck
example : collatzSteps 1 = 0 := by decide
```

```text
error: Tactic `decide` failed to reduce
  @decide (collatzSteps 1 = 0) (instDecidableEqNat (collatzSteps 1) 0)
to `true` or `false`.
…
```

Lean 4.36 does not leave the loop wholly opaque. `repeatM` is defined so that the library can prove its one-step unfolding equation for every monad with a `Lean.Order.MonadTail` instance, which covers `Id`, `Option`, `Except`, `IO`, and the transformers of this chapter over them. Rewriting with that equation peels off one iteration:

```lean
example : collatzSteps 1 = 0 := by
  unfold collatzSteps
  simp only [forIn]
  rw [Lean.Loop.forIn_eq_of_monadTail]
  simp
```

The lemma lives in a module under `Init.Internal`, so expect it to change, and a proof about all inputs still needs an induction that the loop does not supply.

Range loops sit in between. They are total and the library has lemmas about them (`simp` turns a loop over `[0:n]` into a fold over `List.range' 0 n`), but a closed instance, such as a sum over `0...4`, is not proved by `rfl` or `decide` in either range syntax. If you intend to prove something about a loop, write it as a `for` over a list or an array, or as a recursive function with a termination argument (see [*Programs, Proofs, and Performance*](10-performance.md)).

For comparison: Haskell reaches for `forM_` with `State`, or `ST` with `STRef`s, and writes each `modify` or `modifySTRef` out; Scala permits a local `var` and trusts you to keep it local; Rust has real mutation, policed by ownership. Lean gives you the syntax of the last two with the semantics of the first.

### Exercises

1. Rewrite `dirTree` in `doug` with a `for` loop in place of `forM`. Does the loop need a lift?
2. Write `def countWhere (p : α → Bool) (xs : Array α) : Nat` with `let mut` and `for`, then prove `countWhere p #[] = 0` by `rfl`.
3. Translate `evenSquares` by hand into a single call of `forIn` with explicit `ForInStep.yield` and `ForInStep.done`. Compare with `#print evenSquares`.
4. Give this type a `ForIn` instance that yields `num - 1` down to `0`, and use it in a `for` loop with `break`: `structure AllLessThan where num : Nat`.
5. Predict the result of this block in `M1` and in `M2` from *Order Matters*, then check: `do try (do modify fun st => { st with vowels := 100 }; throw (.notALetter 'x')) catch _ => pure ()`.

## Real Mutable Cells

Sometimes you do want a reference: state shared between closures, or state that must survive an exception regardless of the stack. Lean has three forms, all built on one primitive.

`IO.Ref α` is a mutable cell in `IO`, Haskell's `IORef` and OCaml's `ref`. Create one with `IO.mkRef`, then use `.get`, `.set`, and `.modify`:

```lean
def counterDemo : IO Nat := do
  let counter ← IO.mkRef 0
  let bump : IO Unit := counter.modify (· + 1)
  bump
  bump
  counter.get

#eval counterDemo
```

```text
2
```

`ST σ` is the same idea without `IO`: a monad of local mutable references `ST.Ref σ α`, with `runST` to run a computation and return a pure result. As in Haskell, `runST` requires its argument to work for every `σ`, so no reference can leak out. `IO.Ref α` is `ST.Ref IO.RealWorld α`.

```lean
def sumTo (n : Nat) : Nat := runST fun σ => do
  let acc : ST.Ref σ Nat ← ST.mkRef 0
  for i in 0...=n do
    acc.modify (· + i)
  acc.get

#eval sumTo 100
```

```text
5050
```

> **Dudley attempts to leave with the key**
>
> “`acc.get` at the end. Couldn’t I return `acc` and look up the answer
> tomorrow?”
>
> Write the type of what you’d take home. The number is a `Nat`. The
> cell is an `ST.Ref σ Nat`. Circle the `σ`. Where did you get it?
>
> “Inside `fun σ =>`.”
>
> The result type of `runST` has to be settled outside that function. It
> has to work for *any* fresh `σ` the function is given. `Nat` works.
> The type you wrote for the cell still mentions the private `σ`.
>
> He copies the number, checks it against the original, and hands back
> the key.

`StateRefT σ m` is a state transformer implemented with a reference. It unfolds to a `ReaderT` whose environment is an `ST.Ref`, and it has the same `MonadState` instance as `StateT`, so code written against `get`, `set` and `modify` runs unchanged. It needs a base monad that can host references: `IO`, `ST σ`, or a stack over one of them. Lean's own elaborator monads are built this way. Use it for the state of a long-running `IO` application. Being a reference, its state survives exceptions whatever the order of the layers.

```lean
def tick : StateRefT Nat IO Unit := do
  modify (· + 1)
  IO.println s!"state is {← get}"

#eval tick.run' 41
```

```text
state is 42
```

## What to Keep

- A transformer is a `def` that unfolds to a function or a wrapped result type: `ReaderT ρ m α` is `ρ → m α`, `StateT σ m α` is `σ → m (α × σ)`, `ExceptT ε m α` is `m (Except ε α)`, `OptionT m α` is `m (Option α)`. Name your stack with `abbrev`.
- Running is application or `.run`. Use `T.mk` and `T.run` to tell the elaborator which monad a term belongs to.
- You never write `lift`. The elaborator inserts `monadLift` wherever an action of an inner monad meets an outer one, through `MonadLiftT`, the transitive closure of the one-layer `MonadLift` instances.
- `read`, `withReader`, `get`, `set`, `modify`, `modifyGet`, `throw`, and `try … catch` are class methods whose environment, state, and error types are out-params. The `…Of` classes and `getThe`, `modifyThe`, `throwThe`, `readThe` select a layer by type when a stack has two of a kind.
- Order is semantics: `StateT σ (ExceptT ε m)` rolls state back on error, `ExceptT ε (StateT σ m)` keeps it. Unfold the types to see which you have.
- `return` exits the nearest `do`-block; `pure` does not exit anything.
- `let mut`, `:=`, `for`, `while`, `repeat`, `break`, and `continue` are syntax for a pure state-and-exit-passing translation built on `ForIn.forIn` and `ForInStep`. A mutable variable can be assigned only within its own `do`-block, not from a closure, and a closure that reads one captures its current value.
- `for h : i in 0...xs.size` gives the evidence that makes `xs[i]` safe. Ranges are `a...b` and `a...=b`; `[a:b]` is the legacy form, still accepted. Assignment targets are variables only: no `p.x := v`, `arr[i] := v`, or `x += 1`.
- `for` loops over lists and arrays simplify to folds with `simp`, and closed instances reduce by `rfl`. Range loops have lemmas but do not reduce by `rfl`. `while` and `repeat` need no `partial` because the library's `repeatM` holds it; the kernel cannot evaluate them, and proofs go through a one-step unfolding lemma.
- An assignment inside a `try` body is undone when the body throws, in `IO` as in any other monad.
- For a real mutable cell use `IO.Ref`, `ST` with `runST`, or `StateRefT`.
