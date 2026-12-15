import Mathlib

/-- Starting with `y`, does the stack contain an adjacent descent whose two entries exceed `x`? -/
private def zhaoTable4AdjacentDescentAbove {n : ℕ} (x : Fin n) :
    Fin n → List (Fin n) → Bool
  | _, [] => false
  | y, z :: rest =>
      decide (x < z ∧ z < y) || zhaoTable4AdjacentDescentAbove x z rest

/-- Pop until the next input can be pushed. Return the popped entries in output order
and the stack after the push, with its top first. -/
private def zhaoTable4Push {n : ℕ} (x : Fin n) :
    List (Fin n) → List (Fin n) × List (Fin n)
  | [] => ([], [x])
  | y :: rest =>
      -- A newly created 1-32 uses an adjacent descent anywhere below x.
      -- A newly created 12-3 uses y immediately below x and a larger entry farther down.
      if zhaoTable4AdjacentDescentAbove x y rest ||
          (decide (x < y) && rest.any (fun z => decide (y < z))) then
        let (popped, stack) := zhaoTable4Push x rest
        (y :: popped, stack)
      else
        ([], x :: y :: rest)

private def zhaoTable4Output {n : ℕ} : List (Fin n) → List (Fin n) → List (Fin n)
  | [], stack => stack
  | x :: unread, stack =>
      let (popped, nextStack) := zhaoTable4Push x stack
      popped ++ zhaoTable4Output unread nextStack

private def zhaoTable4Completes231 {n : ℕ} (x : Fin n) : List (Fin n) → Bool
  | [] => false
  | y :: rest =>
      (decide (x < y) && rest.any (fun z => decide (z < x))) ||
        zhaoTable4Completes231 x rest

private def zhaoTable4Contains231 {n : ℕ} : List (Fin n) → Bool
  | [] => false
  | x :: rest => zhaoTable4Completes231 x rest || zhaoTable4Contains231 rest

/-- Zhao's Table 4 conjecture for the simultaneous avoidance of 1-32 and 12-3. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
      zhaoTable4Contains231 (zhaoTable4Output (List.ofFn (fun i : Fin n => p i)) []) = false)).card =
      1 + (Finset.Ico 1 n).sum (fun i => (n - i) * catalan i)
