-- trureturing-ref: 43a565c74240289bf56d29ed507370773d1f68fd
import Target
import D5.S3.Combinatorics.VincularStack.ZhaoAscentEnumeration

open private zhaoTable4AdjacentDescentAbove zhaoTable4Push zhaoTable4Output
  zhaoTable4Completes231 zhaoTable4Contains231 from Target

open D5.S3.Combinatorics.VincularStack.ZhaoAscentEnumeration
open D5.S3.Combinatorics.VincularStack.VincularStackCatalan (avoids231 contains231StartingWith)

def Zhao304F.value {n : ℕ} (x : Fin n) : ℕ := x.val + 1

@[simp] theorem Zhao304F.value_lt {n : ℕ} (x y : Fin n) : Zhao304F.value x < Zhao304F.value y ↔ x < y := by
  change x.val + 1 < y.val + 1 ↔ x.val < y.val
  omega

theorem Zhao304F.exact_descent {n : ℕ} (x y : Fin n) (rest : List (Fin n)) :
    zhaoTable4AdjacentDescentAbove x y rest = descentAbove (Zhao304F.value x) (Zhao304F.value y :: rest.map Zhao304F.value) := by
  induction rest generalizing y with
  | nil => rfl
  | cons z rest ih =>
    simp [zhaoTable4AdjacentDescentAbove, descentAbove, ih]

theorem Zhao304F.exact_blocks {n : ℕ} (x y : Fin n) (rest : List (Fin n)) :
    (zhaoTable4AdjacentDescentAbove x y rest ||
        (decide (x < y) && rest.any (fun z => decide (y < z)))) =
      blocks (Zhao304F.value x) ((y :: rest).map Zhao304F.value) := by
  simp [blocks, Zhao304F.exact_descent, List.any_map, Function.comp_def]

theorem Zhao304F.exact_push {n : ℕ} (x : Fin n) (stack : List (Fin n)) :
    let r := zhaoTable4Push x stack
    (r.1.map Zhao304F.value, r.2.map Zhao304F.value) = push (Zhao304F.value x) (stack.map Zhao304F.value) := by
  induction stack with
  | nil => rfl
  | cons y rest ih =>
    simp only [zhaoTable4Push, List.map_cons, push, Zhao304F.exact_blocks]
    by_cases hb : blocks (Zhao304F.value x) (Zhao304F.value y :: rest.map Zhao304F.value) = true
    · simp only [hb, ite_true, List.map_cons]
      rw [← ih]
    · simp [hb]

theorem Zhao304F.exact_output {n : ℕ} (input stack : List (Fin n)) :
    (zhaoTable4Output input stack).map Zhao304F.value = output (input.map Zhao304F.value) (stack.map Zhao304F.value) := by
  induction input generalizing stack with
  | nil => rfl
  | cons x input ih =>
    simp only [zhaoTable4Output, List.map_append, List.map_cons, output, ← Zhao304F.exact_push, ih]

theorem Zhao304F.exact_completes {n : ℕ} (x : Fin n) (rest : List (Fin n)) :
    zhaoTable4Completes231 x rest =
      contains231StartingWith (Zhao304F.value x) (rest.map Zhao304F.value) := by
  induction rest with
  | nil => rfl
  | cons y rest ih =>
    simp [zhaoTable4Completes231, contains231StartingWith, ih, List.any_map, Function.comp_def]

theorem Zhao304F.exact_avoids {n : ℕ} (word : List (Fin n)) :
    zhaoTable4Contains231 word = false ↔ avoids231 (word.map Zhao304F.value) = true := by
  induction word with
  | nil => simp [zhaoTable4Contains231, avoids231]
  | cons x word ih =>
    simp [zhaoTable4Contains231, avoids231, Zhao304F.exact_completes, ih]

private theorem count_agrees (n : ℕ) :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
      zhaoTable4Contains231 (zhaoTable4Output (List.ofFn (fun i : Fin n => p i)) []) = false)).card =
      tableFourSortingCount n := by
  unfold tableFourSortingCount
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Zhao304F.exact_avoids, Zhao304F.exact_output, List.map_ofFn]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  exact (count_agrees n).trans (result n hn)
