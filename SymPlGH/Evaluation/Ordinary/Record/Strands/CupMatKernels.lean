module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupKernels

/-!
# The kernels of nested cups followed by matrices on their first half

See Lemma 17.27.

The nested identity cups of `k` strands followed by a matrix on each strand of the first half create, at a word of
length `2 k`, the product over the strands of the first half of the entries of their matrices between the strand and
its mirror strand of the second half (`run_mats_cupsAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-- The matrices `J i` on the slots `i < j`. -/
def matsAt (J : ℕ → Matrix (Fin d) (Fin d) K) (j : ℕ) : List (Move K d) := (List.range j).map fun i => Move.mat i (J i)

open Classical in
/-- The state after the cups and the matrices on the slots `i < j`. -/
def cupMatState (J : ℕ → Matrix (Fin d) (Fin d) K) (k j : ℕ) (w : List (Fin d)) : K :=
  if w.length = 2 * k then
    (∏ i ∈ Finset.range j, J i (at' w i) (at' w (2 * k - 1 - i))) *
      (if ∀ i, j ≤ i → i < k → at' w i = at' w (2 * k - 1 - i) then 1 else 0)
  else 0

/-- Setting an entry does not change other colours. -/
theorem at'_set_ne (w : List (Fin d)) (j i : ℕ) (x : Fin d) (h : i ≠ j) : at' (w.set j x) i = at' w i := by
  simp only [at', List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

/-- Setting an entry gives the new colour there. -/
theorem at'_set_eq (w : List (Fin d)) (j : ℕ) (x : Fin d) (h : j < w.length) : at' (w.set j x) j = x := by
  simp [at', List.getD_eq_getElem?_getD, List.getElem?_set_self h]

/-- The first half of a list of length `2k` is the reverse of the second half, characterized. -/
theorem take_eq_reverse_drop_iff (k : ℕ) (w : List (Fin d)) (hw : w.length = 2 * k) :
    w.take k = (w.drop k).reverse ↔ ∀ i, i < k → at' w i = at' w (2 * k - 1 - i) := by
  constructor
  · intro h i hi
    have hi1 : i < w.length := by omega
    have hi2 : 2 * k - 1 - i < w.length := by omega
    have e1 := List.getElem_of_eq h (show i < (w.take k).length by simp; omega)
    rw [List.getElem_take, List.getElem_reverse, List.getElem_drop] at e1
    simp only [at', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
      Option.getD_some]
    rw [e1]
    congr 1
    simp only [List.length_drop]
    omega
  · intro h
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.length_take] at h1
    have hi : i < k := by omega
    have e := h i hi
    simp only [at', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < w.length by omega),
      List.getElem?_eq_getElem (show 2 * k - 1 - i < w.length by omega), Option.getD_some] at e
    rw [List.getElem_take, List.getElem_reverse, List.getElem_drop, e]
    congr 1
    simp only [List.length_drop]
    omega

/-- Running nested cups on the start state gives the cup matrix state. -/
theorem run_cupsAt_eq_state (J : ℕ → Matrix (Fin d) (Fin d) K) (k : ℕ) :
    run par (cupsAt 0 k) (delta (K := K) []) = cupMatState J k 0 := by
  classical
  funext w
  rw [run_cupsAt_delta]
  unfold cupMatState
  by_cases hw : w.length = 2 * k
  · simp only [hw, true_and, ↓reduceIte, Finset.range_zero, Finset.prod_empty, one_mul, zero_le, true_imp_iff]
    by_cases hc : w.take k = (w.drop k).reverse
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc),
        ite_eq_left_of_eq_true _ _ (eq_true ((take_eq_reverse_drop_iff k w hw).mp hc))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => hc ((take_eq_reverse_drop_iff k w hw).mpr h))]
  · simp [hw]

/-- A matrix move at position `j < k` takes the cup matrix state at `j` to the cup matrix state at
    `j + 1`. -/
theorem step_mat_cupMatState (J : ℕ → Matrix (Fin d) (Fin d) K) (k j : ℕ) (hj : j < k) :
    step par (Move.mat j (J j)) (cupMatState J k j) = cupMatState J k (j + 1) := by
  classical
  funext w
  simp only [step]
  unfold cupMatState
  by_cases hw : w.length = 2 * k
  · have hjw : j < w.length := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hjw), ite_eq_left_of_eq_true _ _ (eq_true hw)]
    have hrev : 2 * k - 1 - j ≠ j := by omega
    rw [Finset.sum_eq_single (at' w (2 * k - 1 - j))]
    · rw [List.length_set, ite_eq_left_of_eq_true _ _ (eq_true hw), Finset.prod_range_succ]
      have hp : ∏ i ∈ Finset.range j, J i (at' (w.set j (at' w (2 * k - 1 - j))) i)
          (at' (w.set j (at' w (2 * k - 1 - j))) (2 * k - 1 - i)) =
          ∏ i ∈ Finset.range j, J i (at' w i) (at' w (2 * k - 1 - i)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [at'_set_ne _ _ _ _ (by omega), at'_set_ne _ _ _ _ (by omega)]
      rw [hp]
      have hc : (∀ i, j ≤ i → i < k → at' (w.set j (at' w (2 * k - 1 - j))) i =
          at' (w.set j (at' w (2 * k - 1 - j))) (2 * k - 1 - i)) ↔
          (∀ i, j + 1 ≤ i → i < k → at' w i = at' w (2 * k - 1 - i)) := by
        constructor
        · intro h i hi hik
          have := h i (by omega) hik
          rwa [at'_set_ne _ _ _ _ (by omega), at'_set_ne _ _ _ _ (by omega)] at this
        · intro h i hi hik
          by_cases hij : i = j
          · subst hij
            rw [at'_set_eq _ _ _ hjw, at'_set_ne _ _ _ _ hrev]
          · rw [at'_set_ne _ _ _ _ hij, at'_set_ne _ _ _ _ (by omega)]
            exact h i (by omega) hik
      by_cases h : ∀ i, j + 1 ≤ i → i < k → at' w i = at' w (2 * k - 1 - i)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hc.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h (hc.mp h')),
          ite_eq_right_of_eq_false _ _ (eq_false h)]
        ring
    · intro x _ hx
      rw [List.length_set, ite_eq_left_of_eq_true _ _ (eq_true hw)]
      have hf : ¬ ∀ i, j ≤ i → i < k → at' (w.set j x) i = at' (w.set j x) (2 * k - 1 - i) := fun h => by
        have := h j le_rfl hj
        rw [at'_set_eq _ _ _ hjw, at'_set_ne _ _ _ _ hrev] at this
        exact hx this
      rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
      ring
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hl : ¬ (w.length = 2 * k) := hw
    by_cases hjw : j < w.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hjw), ite_eq_right_of_eq_false _ _ (eq_false hl)]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [List.length_set, ite_eq_right_of_eq_false _ _ (eq_false hl), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hjw), ite_eq_right_of_eq_false _ _ (eq_false hl)]

/-- Running the matrix moves on the cup matrix state. -/
theorem run_matsAt_cupMatState (J : ℕ → Matrix (Fin d) (Fin d) K) (k : ℕ) :
    ∀ j, j ≤ k → run par (matsAt J j) (cupMatState J k 0) = cupMatState J k j
  | 0, _ => rfl
  | j + 1, hj => by
    rw [matsAt, List.range_succ, List.map_append, run_append, ← matsAt, run_matsAt_cupMatState J k j (by omega)]
    exact step_mat_cupMatState par J k j (by omega)

open Classical in
/-- **The nested identity cups of `k` strands followed by a matrix on each strand of the first half** create, at a word
of length `2 k`, the product of the entries of the matrices between every strand of the first half and its mirror
strand. -/
theorem run_mats_cupsAt (J : ℕ → Matrix (Fin d) (Fin d) K) (k : ℕ) (w : List (Fin d)) :
    run par (cupsAt 0 k ++ matsAt J k) (delta (K := K) []) w =
      if w.length = 2 * k then ∏ i ∈ Finset.range k, J i (at' w i) (at' w (2 * k - 1 - i)) else 0 := by
  rw [run_append, run_cupsAt_eq_state par J, run_matsAt_cupMatState par J k k le_rfl]
  unfold cupMatState
  by_cases hw : w.length = 2 * k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hw), ite_eq_left_of_eq_true _ _ (eq_true hw),
      ite_eq_left_of_eq_true _ _ (eq_true fun i h1 h2 => absurd h2 (by omega)), mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hw), ite_eq_right_of_eq_false _ _ (eq_false hw)]

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
