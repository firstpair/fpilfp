/-!
Insertion sort on arrays, instrumented with `dbgTraceIfShared`, for the
chapter "Programs, Proofs, and Performance".

  lake build
  .lake/build/bin/sort --unique < test-data      # sorts in place
  .lake/build/bin/sort --shared < test-data      # one copy, then in place
  .lake/build/bin/sort --leaky  < test-data      # one copy per swap
  .lake/build/bin/sort --bench 2000              # timings, no tracing
-/

/-- Report on stderr when `arr` has more than one reference, if `trace` is set. -/
def traced (trace : Bool) (arr : Array α) : Array α :=
  if trace then dbgTraceIfShared "array to swap" arr else arr

@[simp] theorem traced_eq (trace : Bool) (arr : Array α) : traced trace arr = arr := by
  unfold traced dbgTraceIfShared
  split <;> rfl

/-- Inner loop: move the element at `i` left until it is in position. -/
def insertSorted [Ord α] (trace : Bool) (arr : Array α) (i : Fin arr.size) : Array α :=
  match i with
  | ⟨0, _⟩ => arr
  | ⟨i' + 1, _⟩ =>
    match compare arr[i'] arr[i] with
    | .lt | .eq => arr
    | .gt =>
      insertSorted trace ((traced trace arr).swap i' i (by simp; omega) (by simp))
        ⟨i', by simp; omega⟩

@[simp] theorem insertSorted_size [Ord α] (trace : Bool) (arr : Array α) (i : Fin arr.size) :
    (insertSorted trace arr i).size = arr.size := by
  fun_induction insertSorted <;> simp_all

def insertionSortLoop [Ord α] (trace : Bool) (arr : Array α) (i : Nat) : Array α :=
  if h : i < arr.size then
    insertionSortLoop trace (insertSorted trace arr ⟨i, h⟩) (i + 1)
  else arr
termination_by arr.size - i

def insertionSort [Ord α] (trace : Bool) (arr : Array α) : Array α :=
  insertionSortLoop trace arr 0

namespace Leaky

/-- The same loop, except that a run-time check stands in for the proof
that swapping preserves the size. The check mentions the old `arr` after
the swap, so `arr` is still referenced while `Array.swap` runs, and every
swap copies the whole array. -/
def insertSorted [Ord α] (trace : Bool) (arr : Array α) (i : Fin arr.size) : Array α :=
  match i with
  | ⟨0, _⟩ => arr
  | ⟨i' + 1, _⟩ =>
    match compare arr[i'] arr[i] with
    | .lt | .eq => arr
    | .gt =>
      let swapped := (traced trace arr).swap i' i (by simp; omega) (by simp)
      if h : swapped.size = arr.size then
        insertSorted trace swapped ⟨i', by omega⟩
      else arr

/-- The outer loop makes the same trade: no theorem about `insertSorted`,
a comparison of sizes instead. `arr` stays referenced across the call. -/
def insertionSortLoop [Ord α] (trace : Bool) (arr : Array α) (i : Nat) : Array α :=
  if h : i < arr.size then
    let next := insertSorted trace arr ⟨i, h⟩
    if h' : next.size = arr.size then
      insertionSortLoop trace next (i + 1)
    else next
  else arr
termination_by arr.size - i
decreasing_by rw [show (insertSorted trace arr ⟨i, h⟩).size = arr.size from h']; omega

def insertionSort [Ord α] (trace : Bool) (arr : Array α) : Array α :=
  insertionSortLoop trace arr 0

end Leaky

def getLines : IO (Array String) := do
  let stdin ← IO.getStdin
  let mut lines : Array String := #[]
  let mut line ← stdin.getLine
  while !line.isEmpty do
    lines := lines.push line.trimAsciiEnd.copy
    line ← stdin.getLine
  return lines

def mainUnique : IO Unit := do
  let lines ← getLines
  for line in insertionSort true lines do
    IO.println line

def mainShared : IO Unit := do
  let lines ← getLines
  IO.println "--- Sorted lines: ---"
  for line in insertionSort true lines do
    IO.println line
  IO.println "--- Original data: ---"
  for line in lines do
    IO.println line

def mainLeaky : IO Unit := do
  let lines ← getLines
  for line in Leaky.insertionSort true lines do
    IO.println line

/-- A reversed array is the worst case: every element travels all the way left. -/
def descending (n : Nat) : Array Nat := Id.run do
  let mut arr := Array.mkEmpty n
  for i in 0...n do
    arr := arr.push (n - i)
  return arr

def time (label : String) (act : Unit → Array Nat) : IO Unit := do
  let start ← IO.monoMsNow
  let sorted := act ()
  let stop ← IO.monoMsNow
  IO.println s!"{label}: {stop - start} ms (first {sorted[0]!}, last {sorted[sorted.size - 1]!})"

def mainBench (n : Nat) : IO Unit := do
  IO.println s!"{n} elements, {n * (n - 1) / 2} swaps"
  time "in place " fun () => insertionSort false (descending n)
  time "copying  " fun () => Leaky.insertionSort false (descending n)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--unique"] => mainUnique; return 0
  | ["--shared"] => mainShared; return 0
  | ["--leaky"] => mainLeaky; return 0
  | ["--bench", n] =>
    match n.toNat? with
    | some n => mainBench n; return 0
    | none => IO.eprintln "--bench expects a number"; return 1
  | _ =>
    IO.eprintln "usage: sort (--unique | --shared | --leaky) < file, or sort --bench N"
    return 1
