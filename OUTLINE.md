# Outline

Title: *Functional Programming in Lean for Functional Programmers*
Compiler: Alexy Khrabrov, based on *Functional Programming in Lean* by David Thrane Christiansen.

| File | Chapter | Draws on original | Scope |
|---|---|---|---|
| `book/00-preface.md` | Preface | Introduction | Who this is for, what changed, credit |
| `book/01-orientation.md` | Lean from Where You Stand | Introduction, ch. 1 | A map, not a tutorial: what carries over, what is new, Rosetta tables, notes per language (Haskell, OCaml/SML, Scala, Rust, Erlang/Elixir, Clojure) |
| `book/02-core.md` | The Core Language | ch. 1 | `#eval`/`#check`, `Nat` and numeric literals, definitions, currying, structures, inductive types, pattern matching, structural recursion and totality, polymorphism, implicit arguments, `Option`/`Prod`/`Sum`/`Unit`/`Empty`, strings, local definitions, `fun`, `·` sections, namespaces, `if let`, pipelines, anonymous constructors, positional structure args, simultaneous matching |
| `book/03-programs.md` | Programs, IO, and Lake | ch. 2 | `main`, `IO` actions as values, `do`-notation basics, nested actions `(← …)`, Lake projects, the `feline` (`cat`) example, `partial`, streams, exit codes |
| `book/04-evidence.md` | Propositions, Proofs, and Indexing | first interlude | `Prop`, propositions as types, `rfl`, `decide`, `simp`, `by`, connectives as data, evidence as arguments, the four indexing forms `xs[i]`, `xs[i]?`, `xs[i]!`, `xs[i]'h` |
| `book/05-classes.md` | Type Classes | ch. 3 | classes and instances, `Pos`, `OfNat`, literals, `HAdd` and heterogeneous operators, out-params, default instances, instance search, `GetElem`, `BEq`/`Hashable`/`Ord`/`ToString`/`Append`/`Functor`, deriving, coercions (`Coe`, `CoeDep`, `CoeSort`, `CoeFun`), `NonEmptyList` |
| `book/06-monads.md` | Functors, Applicatives, and Monads | ch. 4 and 5 | Lean's `Monad` hierarchy and names (`pure`, `bind`, `>>=`, `<$>`, `<*>`, `seq` taking a thunk), `do` desugaring, `Option`/`Except`/`State`/`Reader`/`WithLog` as instances, lawfulness as class (`LawfulMonad`), structure inheritance, `Validate` as a non-monad applicative, `Alternative`/`OrElse`, universes and why `Functor` has two levels |
| `book/07-transformers.md` | Monad Transformers and Imperative `do` | ch. 6 | `ReaderT`/`StateT`/`ExceptT`/`OptionT`, `MonadLift` and automatic lifting, `MonadReader`/`MonadState`/`MonadExcept` with out-params, ordering, the `doug` directory-tree example, `let mut`, `for`/`while`, early `return`, `break`/`continue`, `unless`/`when`, how these desugar, `StateRefT`, `ST` |
| `book/08-dependent.md` | Programming with Dependent Types | ch. 7 | types computed by functions, `Vect`, indexed families, parameters versus indices, the universe design pattern (codes and decoding), typed queries worked example (condensed), universe levels of inductives, pitfalls: definitional equality and `n + k` versus `k + n`, propositional equality as the escape |
| `book/09-tactics.md` | Tactics, Induction, and Proofs | second interlude | goals and hypotheses, `intro`, `exact`, `rfl`, `rw`, `simp` and simp lemmas, `induction … with`, `cases`, `omega`/`grind`, `<;>`, structuring proofs, proofs about `Nat`, lists and trees, golfing |
| `book/10-performance.md` | Programs, Proofs, and Performance | ch. 8 | tail recursion and accumulators, proving the fast version equal to the clear one, generalizing the induction hypothesis, arrays, `termination_by`/`decreasing_by`, `Fin`, inequalities and `omega`, in-place mutation through reference counting (`dbgTraceIfShared`), insertion sort with a proof of termination, runtime representation: `Nat`, `Fin`, `UInt*`, structures, unboxing, erased `Prop` |
| `book/11-next-steps.md` | Next Steps | ch. 9 | where to go: reference manual, *Theorem Proving in Lean*, Mathlib, metaprogramming, Zulip |
| `book/12-acknowledgments.md` | Acknowledgments | Acknowledgments | Credit to the original and its contributors; license |
