/-
The counterfeit sum
A first experiment for FPILFP, Chapter 1

Open this file in Lean and put the cursor on each #eval to see its answer.
From the repository root you can also run lean docs/CounterfeitSum.lean.

Your job is to break the program and get away with it.
Leave the proof alone. You can play this whole game without reading past "by".
-/

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) :
    sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp [sum, ih, Nat.add_assoc]

#eval sum [0, 1, 2]

/-
The theorem says you can cut a list anywhere, sum the pieces separately,
and add the answers. The example gives 3. So far so good.

Replace the last line of sum with this one, keeping the indentation.

  | _ :: xs => 1 + sum xs

Save the file. Check the example again. Did Lean object to the proof?

Before you go on, find a list as short as possible that gives the game away.
Try it by editing the #eval above.
-/

#eval sum [7]

/-
A list of one number will do, provided you didn't pick 1.

Our new sum counts elements. Length obeys the very same rule about cutting
a list. And by a stroke of remarkably convenient luck, [0, 1, 2] has both
length 3 and sum 3.

You found a gap in the specification. Let's close it for every one-element
list at once. Remove the two dashes from the next line.
-/

-- example (n : Nat) : sum [n] = n := rfl

/-
With the counterfeit in place, Lean objects at rfl. Leave that line active
and put the original definition back. The error should disappear.

Here rfl asks Lean to compute both sides until they agree. With the original
sum, the left side becomes n + 0, which Lean reduces to n. The counterfeit
gives 1, and you get to choose n.

One last puzzle for the walk home. If you know the answer for every singleton
and you can cut a list anywhere, how much freedom is left on longer lists?
Try peeling off the first element. We'll call that move induction in Chapter 9.
-/
