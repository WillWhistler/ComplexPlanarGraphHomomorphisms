module

public import SymPlGH.Evaluation.Ordinary.Record.Flatten

/-!
# The mirror of a strand program

Lemma 12.8 (squared norms): the mirror of a strand
program reverses it and replaces each move by its adjoint for a ring endomorphism `σ`: a matrix by
its `σ`-conjugate transpose, a cup by the cap with the `σ`-conjugate kernel and a cap by such a cup,
a crossing by itself (`mirror`). Its kernel is the `σ`-conjugate transpose of the kernel
(`kern_mirror`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators Matrix

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) (σ : K →+* K)

/-! ## Kernels of single moves -/

/-- The kernel of a one-move program is the step applied to a delta state. -/
theorem kern_single (m : Move K d) (y x : List (Fin d)) : kern par [m] y x = step par m (delta x) y := rfl

/-- The kernel of the single matrix move at `i` from `x` to `y` is `A (at' y i) (at' x i)` when `y`
    with entry `i` set to `at' x i` is `x`, and `0` otherwise. -/
theorem kern_mat (i : ℕ) (A : Matrix (Fin d) (Fin d) K) (y x : List (Fin d)) :
    kern par [.mat i A] y x =
      if i < y.length ∧ y.set i (at' x i) = x then A (at' y i) (at' x i) else 0 := by
  rw [kern_single]
  simp only [step, delta]
  by_cases hi : i < y.length
  · rw [Finset.sum_eq_single (at' x i)]
    · split_ifs <;> simp_all
    · intro b _ hb
      have : y.set i b ≠ x := by
        intro h; apply hb; rw [← h]; simp [at', List.getD_eq_getElem?_getD, hi]
      simp only [this, ↓reduceIte, mul_zero]
    · simp
  · simp [hi]

/-- The condition of a matrix move kernel is symmetric in the two lists. -/
theorem set_iff (y x : List (Fin d)) (i : ℕ) :
    (i < y.length ∧ y.set i (at' x i) = x) ↔ (i < x.length ∧ x.set i (at' y i) = y) := by
  constructor
  · rintro ⟨hi, h⟩
    have hl : x.length = y.length := by rw [← h]; simp
    refine ⟨by omega, ?_⟩
    rw [← h, List.set_set]
    simp [at', List.getD_eq_getElem?_getD, hi]
  · rintro ⟨hi, h⟩
    have hl : y.length = x.length := by rw [← h]; simp
    refine ⟨by omega, ?_⟩
    rw [← h, List.set_set]
    simp [at', List.getD_eq_getElem?_getD, hi]

/-- The kernel of a cup move. -/
theorem kern_cup (i : ℕ) (A : Matrix (Fin d) (Fin d) K) (y x : List (Fin d)) :
    kern par [.cup i A] y x =
      if i + 1 < y.length ∧ eraseTwo y i = x then A (at' y (i + 1)) (at' y i) else 0 := by
  rw [kern_single]
  simp only [step, delta]
  by_cases hi : i + 1 < y.length <;> by_cases h : eraseTwo y i = x <;> simp [hi, h]

/-- The kernel of a cap move. -/
theorem kern_cap (i : ℕ) (A : Matrix (Fin d) (Fin d) K) (y x : List (Fin d)) :
    kern par [.cap i A] y x =
      if i ≤ y.length ∧ insertTwo y i (at' x i) (at' x (i + 1)) = x then
        A (at' x (i + 1)) (at' x i) else 0 := by
  rw [kern_single]
  simp only [step, delta]
  by_cases hi : i ≤ y.length
  · rw [Finset.sum_eq_single (at' x i)]
    · rw [Finset.sum_eq_single (at' x (i + 1))]
      · split_ifs <;> simp_all
      · intro b _ hb
        have : insertTwo y i (at' x i) b ≠ x := by
          intro h; apply hb; rw [← h]; exact (at'_insertTwo_right y hi _ _).symm
        simp only [this, ↓reduceIte, mul_zero]
      · simp
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      have : insertTwo y i a b ≠ x := by
        intro h; apply ha; rw [← h]; exact (at'_insertTwo_left y hi _ _).symm
      simp only [this, ↓reduceIte, mul_zero]
    · simp
  · simp [hi]

/-- Reinserting two erased entries recovers the list. -/
theorem insertTwo_eraseTwo (x : List (Fin d)) {i : ℕ} (hi : i + 1 < x.length) :
    insertTwo (eraseTwo x i) i (at' x i) (at' x (i + 1)) = x := by
  have h1 : (x.take i).length = i := by simp; omega
  simp only [insertTwo, eraseTwo, List.take_left' h1, List.drop_left' h1]
  conv_rhs => rw [← List.take_append_drop i x]
  congr 1
  rw [List.drop_eq_getElem_cons (show i < x.length by omega), List.drop_eq_getElem_cons hi]
  simp [at', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show i < x.length by omega)]

/-- Erasing two inserted entries recovers the list. -/
theorem eraseTwo_insertTwo (y : List (Fin d)) {i : ℕ} (hi : i ≤ y.length) (a b : Fin d) :
    eraseTwo (insertTwo y i a b) i = y := by
  have h1 : (y.take i).length = i := List.length_take_of_le hi
  simp only [insertTwo, eraseTwo, List.take_left' h1]
  rw [List.drop_append, h1, List.drop_eq_nil_of_le (by omega), List.nil_append,
    show i + 2 - i = 2 by omega]
  simp

/-- The condition of a cup kernel is the mirrored condition of a cap kernel. -/
theorem cup_iff (y x : List (Fin d)) (i : ℕ) :
    (i + 1 < x.length ∧ eraseTwo x i = y) ↔
      (i ≤ y.length ∧ insertTwo y i (at' x i) (at' x (i + 1)) = x) := by
  constructor
  · rintro ⟨hi, rfl⟩
    exact ⟨by rw [length_eraseTwo x hi]; omega, insertTwo_eraseTwo x hi⟩
  · rintro ⟨hi, h⟩
    have hl : x.length = y.length + 2 := by rw [← h]; simp [insertTwo]; omega
    refine ⟨by omega, ?_⟩
    rw [← h, eraseTwo_insertTwo y hi]

/-- The kernel of a crossing move. -/
theorem kern_cross (i : ℕ) (y x : List (Fin d)) :
    kern par [.cross i] y x =
      if i + 1 < y.length ∧ swapAt y i = x then bitSign (K := K) (par (at' y i) * par (at' y (i + 1)))
      else 0 := by
  rw [kern_single]
  simp only [step, delta]
  by_cases hi : i + 1 < y.length <;> by_cases h : swapAt y i = x <;> simp [hi, h]

/-- Swapping twice at the same position recovers the list. -/
theorem swapAt_swapAt (w : List (Fin d)) {i : ℕ} (hi : i + 1 < w.length) : swapAt (swapAt w i) i = w := by
  apply List.ext_getElem (by simp [length_swapAt])
  intro j h1 h2
  have e1 := getD_swapAt (swapAt w i) i (by rw [length_swapAt]; exact hi) j
  have e2 := getD_swapAt w i hi (Equiv.swap i (i + 1) j)
  rw [Equiv.swap_apply_self] at e2
  rw [e2] at e1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at e1
  exact e1

/-! ## The mirror -/

/-- The adjoint of a move. -/
def mirrorMove : Move K d → Move K d
  | .mat i A => .mat i (A.map σ)ᵀ
  | .cup i A => .cap i (A.map σ)
  | .cap i A => .cup i (A.map σ)
  | .cross i => .cross i

/-- **The mirror of a strand program.** -/
def mirror (P : List (Move K d)) : List (Move K d) := (P.map (mirrorMove σ)).reverse

/-- Field maps fix bit signs. -/
theorem bitSign_map (a : ZMod 2) : σ (bitSign a) = (bitSign a : K) := by
  unfold bitSign; split_ifs <;> simp

/-- **The kernel of the adjoint of a move.** -/
theorem kern_mirrorMove (m : Move K d) (y x : List (Fin d)) :
    kern par [mirrorMove σ m] y x = σ (kern par [m] x y) := by
  cases m with
  | mat i A =>
    simp only [mirrorMove, kern_mat, Matrix.transpose_apply, Matrix.map_apply]
    by_cases h : i < y.length ∧ y.set i (at' x i) = x
    · simp only [h, (set_iff y x i).mp h, and_self, ↓reduceIte]
    · have h' : ¬ (i < x.length ∧ x.set i (at' y i) = y) := fun h' => h ((set_iff y x i).mpr h')
      simp only [h, h', ↓reduceIte, map_zero]
  | cup i A =>
    simp only [mirrorMove, kern_cap, kern_cup, Matrix.map_apply]
    by_cases h : i ≤ y.length ∧ insertTwo y i (at' x i) (at' x (i + 1)) = x
    · simp only [h, (cup_iff y x i).mpr h, and_self, ↓reduceIte]
    · have h' : ¬ (i + 1 < x.length ∧ eraseTwo x i = y) := fun h' => h ((cup_iff y x i).mp h')
      simp only [h, h', ↓reduceIte, map_zero]
  | cap i A =>
    simp only [mirrorMove, kern_cap, kern_cup, Matrix.map_apply]
    by_cases h : i + 1 < y.length ∧ eraseTwo y i = x
    · simp only [h, (cup_iff x y i).mp h, and_self, ↓reduceIte]
    · have h' : ¬ (i ≤ x.length ∧ insertTwo x i (at' y i) (at' y (i + 1)) = y) :=
        fun h' => h ((cup_iff x y i).mpr h')
      simp only [h, h', ↓reduceIte, map_zero]
  | cross i =>
    simp only [mirrorMove, kern_cross]
    by_cases h1 : i + 1 < y.length ∧ swapAt y i = x
    · obtain ⟨hy, rfl⟩ := h1
      have hx : i + 1 < (swapAt y i).length := by rw [length_swapAt]; exact hy
      have c1 : i + 1 < y.length ∧ swapAt y i = swapAt y i := ⟨hy, rfl⟩
      have c2 : i + 1 < (swapAt y i).length ∧ swapAt (swapAt y i) i = y := ⟨hx, swapAt_swapAt y hy⟩
      simp only [c1, c2, and_self, ↓reduceIte, bitSign_map]
      rw [at'_swapAt y i hy, at'_swapAt y i hy, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]
    · simp only [h1, ↓reduceIte]
      have h2 : ¬ (i + 1 < x.length ∧ swapAt x i = y) := by
        rintro ⟨hx, rfl⟩
        exact h1 ⟨by rw [length_swapAt]; exact hx, swapAt_swapAt x hx⟩
      simp only [h2, ↓reduceIte, map_zero]

/-- The mirrored move returns to the input width. -/
theorem widthAfter_mirrorMove (m : Move K d) {a : ℕ} (hm : MoveInRange m a) :
    widthAfter (mirrorMove σ m) (widthAfter m a) = a := by
  cases m <;> simp only [mirrorMove, widthAfter, MoveInRange] at hm ⊢ <;> omega

/-- The mirrored move is in range on the output width. -/
theorem moveInRange_mirrorMove (m : Move K d) {a : ℕ} (hm : MoveInRange m a) :
    MoveInRange (mirrorMove σ m) (widthAfter m a) := by
  cases m <;> simp only [mirrorMove, widthAfter, MoveInRange] at hm ⊢ <;> omega

/-- The mirror of `m :: P` is the mirror of `P` followed by the mirrored move. -/
theorem mirror_cons (m : Move K d) (P : List (Move K d)) :
    mirror σ (m :: P) = mirror σ P ++ [mirrorMove σ m] := by
  simp [mirror]

/-- The mirror of a program in range is in range from its output width and returns to the input
    width. -/
theorem inRange_mirror : ∀ (P : List (Move K d)) {a : ℕ}, InRange P a →
    InRange (mirror σ P) (widthOut P a) ∧ widthOut (mirror σ P) (widthOut P a) = a
  | [], _, _ => ⟨trivial, rfl⟩
  | m :: P, a, ⟨hm, hP⟩ => by
    obtain ⟨h1, h2⟩ := inRange_mirror P hP
    have e : widthOut (m :: P) a = widthOut P (widthAfter m a) := rfl
    rw [mirror_cons, e]
    refine ⟨inRange_append _ _ _ h1 ?_, ?_⟩
    · rw [h2]; exact ⟨moveInRange_mirrorMove σ m hm, trivial⟩
    · rw [widthOut_append, h2]
      exact widthAfter_mirrorMove σ m hm

/-- The kernel of a concatenated program is a sum over the intermediate lists. -/
theorem kern_append_eq (P Q : List (Move K d)) (x y : List (Fin d)) (hP : InRange P x.length) {M : ℕ}
    (hM : widthOut P x.length = M) :
    kern par (P ++ Q) y x = ∑ z : Fin M → Fin d, kern par Q y (List.ofFn z) * kern par P (List.ofFn z) x := by
  subst hM; exact kern_append par P Q x y hP

/-- **The kernel of the mirror** is the `σ`-conjugate transpose of the kernel. -/
theorem kern_mirror : ∀ (P : List (Move K d)) {a : ℕ}, InRange P a → ∀ (y x : List (Fin d)),
    y.length = a → x.length = widthOut P a → kern par (mirror σ P) y x = σ (kern par P x y)
  | [], a, _, y, x, hy, hx => by
    simp only [mirror, List.map_nil, List.reverse_nil, kern, run, List.foldl_nil, delta]
    by_cases h : y = x
    · subst h; simp
    · simp [h, Ne.symm h]
  | m :: P, a, ⟨hm, hP⟩, y, x, hy, hx => by
    obtain ⟨h1, h2⟩ := inRange_mirror σ P hP
    change x.length = widthOut P (widthAfter m a) at hx
    rw [mirror_cons, kern_append_eq par _ _ x y (by rw [hx]; exact h1) (by rw [hx, h2])]
    rw [show m :: P = [m] ++ P from rfl, kern_append_eq par [m] P y x (by rw [hy]; exact ⟨hm, trivial⟩)
      (by rw [hy]), map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [kern_mirrorMove, kern_mirror P hP _ _ (by simp) hx, map_mul]
    exact mul_comm _ _

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
