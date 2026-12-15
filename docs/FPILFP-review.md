# FPILFP beside FPIL

*Editorial notes on the [manuscript before the rewrite](https://github.com/firstpair/fpilfp/tree/ce504e5f5c610e34342eb0e8e40dfb8d06a2a32e/book). Counts and quoted passages refer to that version. Chapter links below lead to the revised text.*

I’d keep the speed on familiar ground. **Slow down where a good programmer makes a good guess and Lean does something else.** That’s where I missed David Thrane Christiansen’s company most.

FPILFP is often very good at explaining the surprise. What gets cut is the moment when I might have made the guess myself. Sometimes I get the rule, the correct program, its output and the reason for it before I’ve had any reason to be curious. Then, at the end of Chapter 9, I get seven exercises at once.

The book already has a voice I’d like to hear more often. In [Chapter 1](../book/01-orientation.md#every-function-terminates), Lean fails to prove that Collatz terminates. The narrator grants that this is fair, given the state of human knowledge. It’s funny, it puts the reader and the compiler in good company, and it teaches something precise about termination checking. Keep that paragraph in sight while editing.

## Where the space went

I compared the [original EPUB](../original/Functional%20Programming%20in%20Lean.epub) with the numbered Markdown chapters using the [outline](../OUTLINE.md). These are approximate word counts outside block listings and output, including headings, tables, inline code and exercises. They give a rough sense of how much space each topic gets. The two interludes are the most revealing rows. The Lean samples below use the definitions in their respective chapters. I checked them with Lean 4.36.0.

| Topic | Original FPIL | FPILFP | Editorial judgment |
|---|---:|---:|---|
| Core language | 14,700 | 6,000 | Much of this cut works. Keep the quick pace on syntax. |
| Programs and IO | 7,200 | 4,000 | Keep the working tools. Give the reader a say in what they do. |
| First interlude → Ch. 4 | 2,400 | 5,200 | The reader waits too long to use the new skill. |
| Type classes | 12,400 | 6,000 | The diagnostic advice is a gain. Bring it forward. |
| Monads and applicatives, two chapters → Ch. 6 | 18,100 | 5,400 | The hardest sustained squeeze. Give the chapter a real stopping place. |
| Transformers | 10,100 | 5,200 | Show the output of `doug` early. |
| Dependent types | 13,300 | 6,500 | Restore one intermediate success inside the query example. |
| Second interlude → Ch. 9 | 2,400 | 6,400 | A fine reference has grown around a very good first lesson. Lead with the lesson. |
| Performance | 13,500 | 7,900 | Keep the failed induction and the measured experiments. |

### How the original makes getting stuck feel ordinary

- **It makes help easy to find.** FPIL’s recurring “Messages You May Meet” starts as early as §1.1. A reader can recognize a whole class of passages as help. FPILFP often improves the advice itself. “Read the message from the bottom” in [Chapter 4](../book/04-evidence.md#the-index-problem) is excellent. But try finding that advice again. Give the best of these passages searchable headings like *Lean wanted a proof here* or *Instance search never started*.
- **It lets a proof be unfinished in public.** The original tactics interlude tells you how the experience of watching a proof change in the editor differs from a page of red messages. Then you build `plusR_zero_left` from a partial script, even trying a rewrite that makes the goal bigger. [Chapter 9](../book/09-tactics.md#step-by-step) preserves this lovely wrong turn. But it prints the finished tactic proof first, after roughly 1,600 words of “A working vocabulary.” Move the finished version below the experiment. Let the reader discover what the arrow fixes.
- **It remembers why the program exists.** In FPIL §5.2.1 someone at a keyboard is getting badgered by a form. In [Chapter 6](../book/06-monads.md#two-mistakes-on-one-form) the opening concern is which operations a type supports. Both versions have the same wonderful birth year, `"syzygy"`. Only one begins by making me care how often the poor applicant has to press Submit.

FPILFP sometimes offers the better company. In [Chapter 10](../book/10-performance.md#the-direct-induction-gets-stuck), putting `0` in the hypothesis next to `y` in the goal explains *why* a perfectly sensible induction failed. The reader can recognize that mismatch again tomorrow. And “When to prove” gives permission to use an ordinary test. I’d protect both passages from further cuts.

## Where I’d change the reading experience

### First five minutes · Let the reader get away with something

The [preface](../book/00-preface.md) puts Chapters 2 and 3 into an afternoon, calls the first proof chapter “short,” then says everything depends on it. [Chapter 2](../book/02-core.md) opens with “You have used one of those before.” [Chapter 10](../book/10-performance.md) says “Nothing here is new to you.” Each is meant as respect. Together they set a clock running. An Elixir programmer can have fifteen years of experience and still be reading a typed lambda calculus for the first time.

I’d replace the timetable with this invitation.

> If you’ve ever changed a function and wondered whether you’d broken a promise to its callers, you’ve got a use for Lean. We’ll start with a function small enough to keep in your head. Then you get to cheat.
>
> You can read the first proof as far as the word `by` and stop there. What comes before it is the promise. That’s the part we’re going to test.

Link to “Setting up” beside the first listing. Keep the Rosetta tables as a place to come back to. Give F# readers an explicit pointer to the ML section, since the preface invites them to find their language and the headings leave them out.

[**Try the proposed opening in Lean**](CounterfeitSum.lean). It uses the book’s `sum_append`. Change `sum` to count elements. The proof still passes. So does the carefully chosen example `[0, 1, 2]`. The reader gets to catch the impostor with one input, then add a rule for all one-element lists. Save the answer to the last puzzle for Chapter 10.

### Chapter 4 · Bring a rabbit

From “The index problem” to “Evidence as arguments” takes about 3,150 words, compared with about 1,670 from the start of the original interlude to the same heading. There’s useful material on the way, including `getOr`. The cost is how long the original problem stays open.

Right after the turnstile, give the reader an immediate choice.

> There are two reasonable ways to get past this error. One is to admit we might come home empty-handed.
>
> ```lean
> #eval woodlandCritters[3]?
> ```
>
> ```text
> none
> ```
>
> The other is to bring a rabbit.
>
> ```lean
> #eval (woodlandCritters ++ ["rabbit"])[3]
> ```
>
> ```text
> "rabbit"
> ```
>
> The index is still `3`. This time Lean could see four animals. Now put yourself in the position of a function that gets a list in the mail. What would you need to know about the list before promising to send back its third animal?

Use the existing failed `third` here. Put the two goals side by side. **The first goal is false. The second depends on information we haven’t given Lean.** For `3 < woodlandCritters.length` we can count the animals. For `2 < xs.length` we need to ask the caller. The messages look alike, and learning to tell those situations apart is a first real skill. Introduce `Prop` and `by decide`, get the snail back, then return to proof irrelevance and the connectives. Keep the one-rabbit failure as a callback.

### Chapter 6 · Let the form complain

Give readers a natural break after the evaluator and IO exercises, close to the original chapter break. Open the second sitting with the form. Keep the details of structure inheritance available when the instance declarations need them.

> Leave the name blank. For year of birth, enter `syzygy`. Press Submit.
>
> “Name required.”
>
> Fair enough. Type your name. Press Submit again.
>
> “Birth year must be digits.”
>
> You could have told me that the first time.
>
> We can check both boxes on the first visit. There’s one question we’ll have to postpone, though. Until we have a number, we can’t tell whether you were born in the future.

After `checkInput`, let the reader *cause* the bad experience. Put this beside the existing applicative version.

```lean
def checkOneAtATime (year : Nat) (input : RawInput) :
    Validate (Field × String) (CheckedInput year) :=
  (checkName input.name).andThen fun name =>
    (checkYearIsNat input.birthYear).andThen fun n =>
      CheckedInput.mk name <$> checkBirthYear year n

def eclipse : RawInput := { name := "", birthYear := "syzygy" }

#eval checkOneAtATime 2026 eclipse
#eval checkInput 2026 eclipse
```

The first reports only the missing name. The second also reports the bad year. Ask which check will change if the year becomes `"2045"`. Now the paragraph on `LawfulMonad.bind_map` explains a difference the reader has seen.

### Chapter 8 · Give the small query back

FPIL §7.3 spends about 4,270 words on typed queries. [Chapter 8](../book/08-dependent.md#worked-example-typed-queries) spends about 1,330. The original runs a small elevation query before planning a sightseeing trip. The adaptation goes from defining `Query.exec` straight to a two-diary join called `example2`. There’s a little fossil of the missing first example right in the name.

After `Query.exec`, ask the reader to pick the one mountain that will disappear at 500 meters. Let them check the answer.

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

> Himmelbjerget, at 147 meters, gets the afternoon off. Lower the cutoff to 100 and it’s back. Now change `"elevation"` to `"height"`. If you see `HasCol []`, your diary is safe. The empty list is what’s left of the schema *after the search has looked everywhere*.

Keep the join, name it `dayTrips`, and end with a small objection. “The query pairs every US mountain with every US waterfall. Before you book the rental car, take another look at what `location` means.” That lands the same lesson as the counterfeit sum. A precise specification can leave out what you meant.

### Chapter 9 · Let the red stay on the page

Move the first interactive task into [“Reading a goal”](../book/09-tactics.md#reading-a-goal), next to `and_swap_tac`. Try this beside the existing two-goal display.

> Cover the last two lines of the proof. In the editor you can delete them. Lean will say `unsolved goals`. Leave it like that for a moment. This is a useful place to work.
>
> Find `⊢ q`. Now look above the line for something whose type is `q`. Copy its name after `exact`. If two goals became one, that was a successful edit. The whole theorem can stay red while you finish the other half.

Then go into induction. Let the longer tactic catalog serve readers who come back looking for a particular tool.

## A few small edits for the other chapters

| Where | Change |
|---|---|
| [2 · Asking Lean Questions](../book/02-core.md#asking-lean-questions) | For the partially applied `String.append`, replace “you forgot an argument” with “If you meant to make a function, you succeeded. Try `#check` on the same expression.” A valid FP habit just met a display limitation. |
| [3 · Actions as arguments and results](../book/03-programs.md#actions-as-arguments-and-results) | After the countdown, ask what happens with `#eval runActions (countdown 3).reverse`. “Please stand clear of the launchpad.” FPIL §2.2 asks the reader to predict effects. This version earns the same pause in one line. |
| [5 · Type classes](../book/05-classes.md#reading-search-failures) | Start with the two real diagnostics from “Reading Search Failures.” Give the reader a choice between adding an annotation and supplying an instance. Let the distinction between a search that waited and a search that failed explain `outParam`. |
| [7 · Transformers](../book/07-transformers.md#order-matters) | Follow FPIL §6.1 and show a few lines of `doug` output before `Config`. Later, stop at `"hello!"` and ask whether the five letters should count after the handler runs. Let readers choose a policy before learning which stack implements it. |
| [11 · Next Steps](../book/11-next-steps.md) | Cut “prove the easy ones.” Bring the closing invitation to port a favorite function up to the first paragraph. Ask the reader to write down one promise a caller relies on and invent a bad implementation that keeps it. |

## Chapter 10 · Pay off the opening puzzle

An optional passage after `sum_eq`, using the chapter’s own `NonTail.sum`.

> Back at the start, we got away with counting the elements of a list. We made two demands in the end. Cutting the list anywhere must let us add the two answers, and a list containing only `n` must give back `n`.
>
> Try to cheat again. On a list with a head and a tail, cut off the head. The singleton rule fixes its contribution. That leaves a shorter list, so we can play the same trick again.
>
> There’s one list we forgot to ask about. Cut the empty list into two empty lists. Whatever answer you give has to be equal to twice itself. That settles it.

```lean
theorem onlySum (f : List Nat → Nat)
    (cut : ∀ xs ys, f (xs ++ ys) = f xs + f ys)
    (one : ∀ n, f [n] = n) (xs : List Nat) :
    f xs = NonTail.sum xs := by
  induction xs with
  | nil =>
    have h : f [] = f [] + f [] := cut [] []
    change f [] = 0
    omega
  | cons x xs ih =>
    calc
      f (x :: xs) = f [x] + f xs := cut [x] xs
      _ = x + NonTail.sum xs := by rw [one, ih]
      _ = NonTail.sum (x :: xs) := rfl
```

> The first proof you saw in this book let a counterfeit through. You’ve now proved that the two rules together pin down the answer on every list.

## What I’d revise first

Pilot the opening, the first lookup, and the typed query. That tests three distinct changes with very little extra length. Then revisit the Chapter 6 break and the order of Chapter 9. Leave the rest at its present speed until readers have tried those sections.

The one change I’d make to the [voice charter](../STYLE.md) is to broaden “Every paragraph earns its place by telling a functional programmer something they could not have guessed.” A paragraph also earns its place when it **lets the reader make a guess, recognize progress, or recover from a reasonable mistake**. Keep the ban on filler. A genuine question deserves enough space for someone to try an answer.

For a reading test, sit beside one programmer used to static types and one who usually works without them. Pause at the first red message. Ask what they think has happened and what they’d try next. The strongest sign the edit worked would be a reader saying, “Hang on, what if I change this?” and reaching for the keyboard.
