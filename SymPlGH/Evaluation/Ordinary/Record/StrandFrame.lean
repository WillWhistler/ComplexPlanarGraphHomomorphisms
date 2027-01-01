module

public import SymPlGH.Evaluation.Ordinary.Record.StrandRun

/-!
# Strand programs on part of a word

Lemma 17.27: a plane expression is contracted by running the programs of its pieces in
order, each on its own part of the word.

* `width`, `InRange`: the width of the word after each move, and that every move of a program acts
  on slots that exist.
* `suffixExt`, `step_suffixExt`, `run_suffixExt`: a program in range on the first `L` slots runs
  unchanged when further slots follow.
* `shiftMove`, `prefixExt`, `step_prefixExt`, `run_prefixExt`: a program shifted by `k` runs on the
  slots after a prefix of length `k` as the unshifted program on the rest.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators Matrix

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-- The width of the word after a move. -/
def widthAfter : Move K d → ℕ → ℕ
  | .mat _ _, L => L
  | .cup _ _, L => L + 2
  | .cap _ _, L => L - 2
  | .cross _, L => L

/-- A move acts on slots of a word of width `L`. -/
def MoveInRange : Move K d → ℕ → Prop
  | .mat i _, L => i < L
  | .cup i _, L => i ≤ L
  | .cap i _, L => i + 1 < L
  | .cross i, L => i + 1 < L

/-- Every move of a program acts on slots that exist, from the width `L`. -/
def InRange : List (Move K d) → ℕ → Prop
  | [], _ => True
  | m :: ms, L => MoveInRange m L ∧ InRange ms (widthAfter m L)

/-- The width after a program. -/
def widthOut : List (Move K d) → ℕ → ℕ
  | [], L => L
  | m :: ms, L => widthOut ms (widthAfter m L)

/-- A move shifted by `k` slots. -/
def shiftMove (k : ℕ) : Move K d → Move K d
  | .mat i A => .mat (k + i) A
  | .cup i A => .cup (k + i) A
  | .cap i A => .cap (k + i) A
  | .cross i => .cross (k + i)

/-- The state `ψ` on the first `L` slots, with the suffix `s` fixed after them. -/
def suffixExt (L : ℕ) (s : List (Fin d)) (ψ : List (Fin d) → K) (w : List (Fin d)) : K :=
  if w.length = L + s.length ∧ w.drop L = s then ψ (w.take L) else 0

/-- The state `ψ` on the last slots, with the prefix `p` fixed. -/
def prefixExt (p : List (Fin d)) (ψ : List (Fin d) → K) (w : List (Fin d)) : K :=
  if w.take p.length = p then ψ (w.drop p.length) else 0

/-! ## Words with a suffix -/

/-- The colours of a prefix. -/
theorem at'_take {w : List (Fin d)} {L i : ℕ} (hi : i < L) : at' (w.take L) i = at' w i := by
  simp [at', List.getD_eq_getElem?_getD, hi]

/-- Setting an entry before the cut commutes with taking. -/
theorem take_set_of_lt (w : List (Fin d)) (L i : ℕ) (x : Fin d) :
    (w.set i x).take L = (w.take L).set i x := by
  rw [List.take_set]

/-- Setting an entry before the cut does not change the drop. -/
theorem drop_set_of_lt (w : List (Fin d)) {L i : ℕ} (hi : i < L) (x : Fin d) :
    (w.set i x).drop L = w.drop L := by
  exact List.drop_set_of_lt hi

/-- A matrix move before the cut commutes with the suffix extension. -/
theorem step_suffixExt_mat {L i : ℕ} (hi : i < L) (A : Matrix (Fin d) (Fin d) K) (s : List (Fin d))
    (ψ : List (Fin d) → K) :
    step par (.mat i A) (suffixExt L s ψ) = suffixExt L s (step par (.mat i A) ψ) := by
  funext w
  simp only [step, suffixExt, List.length_set, take_set_of_lt w L i, drop_set_of_lt w hi]
  by_cases hw : w.length = L + s.length ∧ w.drop L = s
  · have hiL : i < (w.take L).length := by simp; omega
    simp only [hw, show i < L + s.length by omega, hiL, and_self, ↓reduceIte, at'_take hi]
  · simp only [hw, ↓reduceIte, Finset.sum_const_zero, mul_zero, ite_self]


/-- The prefix extension at a concatenated word. -/
theorem prefixExt_append (p : List (Fin d)) (ψ : List (Fin d) → K) (w : List (Fin d)) :
    prefixExt p ψ (p ++ w) = ψ w := by
  simp [prefixExt]

/-- Erasing two entries before the cut, after dropping. -/
theorem eraseTwo_drop (w : List (Fin d)) {L i : ℕ} (hi : i ≤ L) (hw : i + 2 ≤ w.length) :
    (eraseTwo w i).drop L = w.drop (L + 2) := by
  simp only [eraseTwo, List.drop_append, List.length_take, min_eq_left (show i ≤ w.length by omega),
    List.drop_drop]
  rw [List.drop_eq_nil_of_le (show (w.take i).length ≤ L by simp; omega), List.nil_append]
  congr 1; omega

/-- Erasing two entries before the cut, after taking. -/
theorem eraseTwo_take (w : List (Fin d)) {L i : ℕ} (hi : i ≤ L) (hw : i + 2 ≤ w.length) :
    (eraseTwo w i).take L = eraseTwo (w.take (L + 2)) i := by
  simp only [eraseTwo, List.take_append, List.length_take, min_eq_left (show i ≤ w.length by omega),
    List.take_take, List.drop_take]
  rw [min_eq_right hi, min_eq_left (show i ≤ L + 2 by omega)]
  congr 2
  omega

/-- A cup before the cut commutes with the suffix extension. -/
theorem step_suffixExt_cup {L i : ℕ} (hi : i ≤ L) (A : Matrix (Fin d) (Fin d) K) (s : List (Fin d))
    (ψ : List (Fin d) → K) :
    step par (.cup i A) (suffixExt L s ψ) = suffixExt (L + 2) s (step par (.cup i A) ψ) := by
  funext w
  simp only [step, suffixExt]
  by_cases hw : w.length = L + 2 + s.length ∧ w.drop (L + 2) = s
  · have hel : (eraseTwo w i).length = L + s.length := by simp [eraseTwo]; omega
    have hiL : i + 1 < (w.take (L + 2)).length := by simp; omega
    simp only [hw, show i + 1 < L + 2 + s.length by omega, hel, hiL, eraseTwo_drop w hi (by omega),
      eraseTwo_take w hi (by omega),
      and_self, ↓reduceIte,
      at'_take (show i + 1 < L + 2 by omega), at'_take (show i < L + 2 by omega)]
  · simp only [hw, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso
      apply hw
      have hel : (eraseTwo w i).length = w.length - 2 := by simp [eraseTwo]; omega
      refine ⟨by omega, ?_⟩
      rw [← eraseTwo_drop w hi (by omega)]; exact h2.2
    · ring
    · rfl

/-- Inserting two entries before the cut, after dropping. -/
theorem insertTwo_drop (w : List (Fin d)) {L i : ℕ} (hiL : i + 2 ≤ L) (hw : i ≤ w.length)
    (x y : Fin d) : (insertTwo w i x y).drop L = w.drop (L - 2) := by
  simp only [insertTwo, List.drop_append, List.length_take, min_eq_left hw]
  rw [List.drop_eq_nil_of_le (show (w.take i).length ≤ L by simp; omega), List.nil_append]
  have : L - i = (L - i - 2) + 1 + 1 := by omega
  rw [this, List.drop_succ_cons, List.drop_succ_cons, List.drop_drop]
  congr 1; omega

/-- Inserting two entries before the cut, after taking. -/
theorem insertTwo_take (w : List (Fin d)) {L i : ℕ} (hiL : i + 2 ≤ L) (hw : i ≤ w.length)
    (x y : Fin d) : (insertTwo w i x y).take L = insertTwo (w.take (L - 2)) i x y := by
  simp only [insertTwo, List.take_append, List.length_take, min_eq_left hw, List.take_take,
    List.drop_take]
  have : L - i = (L - i - 2) + 1 + 1 := by omega
  rw [this, List.take_succ_cons, List.take_succ_cons, min_eq_right (show i ≤ L by omega),
    min_eq_left (show i ≤ L - 2 by omega), show L - i - 2 = L - 2 - i by omega]

/-- A cap before the cut commutes with the suffix extension. -/
theorem step_suffixExt_cap {L i : ℕ} (hi : i + 1 < L) (A : Matrix (Fin d) (Fin d) K) (s : List (Fin d))
    (ψ : List (Fin d) → K) :
    step par (.cap i A) (suffixExt L s ψ) = suffixExt (L - 2) s (step par (.cap i A) ψ) := by
  funext w
  simp only [step, suffixExt]
  by_cases hw : w.length = L - 2 + s.length ∧ w.drop (L - 2) = s
  · have hiw : i ≤ w.length := by omega
    have hiL : i ≤ (w.take (L - 2)).length := by simp; omega
    have hins : ∀ x y : Fin d, (insertTwo w i x y).length = L + s.length := fun x y => by
      simp [insertTwo]; omega
    simp only [hw, show i ≤ L - 2 + s.length by omega, hiL, hins, insertTwo_drop w (show i + 2 ≤ L by omega) hiw,
      insertTwo_take w (show i + 2 ≤ L by omega) hiw, and_self, ↓reduceIte]
  · simp only [hw, ↓reduceIte]
    split_ifs with h1
    · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      have hn : ¬ ((insertTwo w i x y).length = L + s.length ∧ (insertTwo w i x y).drop L = s) := by
        rintro ⟨h2, h3⟩
        apply hw
        refine ⟨by simp [insertTwo] at h2; omega, ?_⟩
        rw [← insertTwo_drop w (show i + 2 ≤ L by omega) h1 x y]; exact h3
      simp only [hn, ↓reduceIte, mul_zero]
    · rfl

/-- The entries of a prefix. -/
theorem getD_take (w : List (Fin d)) {L j : ℕ} (hj : j < L) (z : Fin d) :
    (w.take L).getD j z = w.getD j z := by
  simp [List.getD_eq_getElem?_getD, hj]

/-- Swapping before the cut commutes with taking. -/
theorem swapAt_take (w : List (Fin d)) {L i : ℕ} (hi : i + 1 < L) :
    (swapAt w i).take L = swapAt (w.take L) i := by
  simp only [swapAt, List.take_set]
  rw [getD_take w hi, getD_take w (show i < L by omega)]

/-- Swapping before the cut does not change the drop. -/
theorem swapAt_drop (w : List (Fin d)) {L i : ℕ} (hi : i + 1 < L) :
    (swapAt w i).drop L = w.drop L := by
  simp only [swapAt]
  rw [List.drop_set_of_lt hi, List.drop_set_of_lt (show i < L by omega)]

/-- A crossing before the cut commutes with the suffix extension. -/
theorem step_suffixExt_cross {L i : ℕ} (hi : i + 1 < L) (s : List (Fin d)) (ψ : List (Fin d) → K) :
    step par (.cross i) (suffixExt L s ψ) = suffixExt L s (step par (.cross i) ψ) := by
  funext w
  simp only [step, suffixExt, length_swapAt, swapAt_take w hi, swapAt_drop w hi]
  by_cases hw : w.length = L + s.length ∧ w.drop L = s
  · have hiL : i + 1 < (w.take L).length := by simp; omega
    simp only [hw, show i + 1 < L + s.length by omega, hiL, and_self, ↓reduceIte,
      at'_take (show i < L by omega), at'_take hi]
  · simp only [hw, ↓reduceIte, mul_zero, ite_self]

/-! ## Words with a prefix -/

/-- Setting an entry after the cut does not change the prefix. -/
theorem take_set_ge (w : List (Fin d)) {k j : ℕ} (h : k ≤ j) (x : Fin d) :
    (w.set j x).take k = w.take k := by
  rw [List.take_set, List.set_eq_of_length_le (by simp; omega)]

/-- Setting an entry after the cut, after dropping. -/
theorem drop_set_add (w : List (Fin d)) (k i : ℕ) (x : Fin d) :
    (w.set (k + i) x).drop k = (w.drop k).set i x := by
  rw [List.drop_set]; simp

/-- The colours after dropping a prefix. -/
theorem at'_drop (w : List (Fin d)) (k i : ℕ) : at' w (k + i) = at' (w.drop k) i := by
  simp [at', List.getD_eq_getElem?_getD]

/-- Erasing after the prefix does not change it. -/
theorem eraseTwo_take_prefix (w : List (Fin d)) (k i : ℕ) :
    (eraseTwo w (k + i)).take k = w.take k := by
  simp only [eraseTwo, List.take_append, List.take_take, List.length_take]
  rcases Nat.lt_or_ge w.length (k + i) with h | h
  · rw [min_eq_right (show w.length ≤ k + i by omega), List.drop_eq_nil_of_le (by omega)]
    simp
  · rw [min_eq_left (show k ≤ k + i by omega), min_eq_left h, show k - (k + i) = 0 by omega,
      List.take_zero, List.append_nil]

/-- Erasing after the prefix, after dropping. -/
theorem eraseTwo_drop_prefix (w : List (Fin d)) (k i : ℕ) (hw : k ≤ w.length) :
    (eraseTwo w (k + i)).drop k = eraseTwo (w.drop k) i := by
  rw [eraseTwo, eraseTwo, List.drop_append_of_le_length (by simp; omega), List.drop_take,
    List.drop_drop, show k + i - k = i by omega, show k + (i + 2) = k + i + 2 by omega]

/-- Inserting after the prefix does not change it. -/
theorem insertTwo_take_prefix (w : List (Fin d)) (k i : ℕ) (hw : k + i ≤ w.length) (x y : Fin d) :
    (insertTwo w (k + i) x y).take k = w.take k := by
  rw [insertTwo, List.take_append_of_le_length (by simp; omega), List.take_take,
    min_eq_left (show k ≤ k + i by omega)]

/-- Inserting after the prefix, after dropping. -/
theorem insertTwo_drop_prefix (w : List (Fin d)) (k i : ℕ) (hw : k + i ≤ w.length) (x y : Fin d) :
    (insertTwo w (k + i) x y).drop k = insertTwo (w.drop k) i x y := by
  rw [insertTwo, insertTwo, List.drop_append_of_le_length (by simp; omega), List.drop_take,
    List.drop_drop, show k + i - k = i by omega]

/-- Swapping after the prefix does not change it. -/
theorem swapAt_take_prefix (w : List (Fin d)) (k i : ℕ) : (swapAt w (k + i)).take k = w.take k := by
  simp only [swapAt]
  rw [take_set_ge _ (show k ≤ k + i + 1 by omega), take_set_ge _ (show k ≤ k + i by omega)]

/-- The entries of a list after dropping a prefix. -/
theorem getD_drop' {α : Type} (w : List α) (k j : ℕ) (z : α) :
    (w.drop k).getD j z = w.getD (k + j) z := by
  simp [List.getD_eq_getElem?_getD]

/-- Swapping after the prefix, after dropping. -/
theorem swapAt_drop_prefix (w : List (Fin d)) (k i : ℕ) :
    (swapAt w (k + i)).drop k = swapAt (w.drop k) i := by
  simp only [swapAt]
  rw [show k + i + 1 = k + (i + 1) by omega, drop_set_add, drop_set_add, getD_drop', getD_drop']

/-- A list with prefix `p` is at least as long as `p`. -/
theorem length_le_of_take_eq {p w : List (Fin d)} (h : w.take p.length = p) : p.length ≤ w.length := by
  have := congrArg List.length h
  simp at this
  omega

/-- **A shifted move runs after a fixed prefix** as the move on the rest of the word. -/
theorem step_prefixExt (m : Move K d) (p : List (Fin d)) (ψ : List (Fin d) → K) :
    step par (shiftMove p.length m) (prefixExt p ψ) = prefixExt p (step par m ψ) := by
  funext w
  cases m with
  | mat i A =>
    simp only [shiftMove, step, prefixExt, take_set_ge w (Nat.le_add_right _ _), drop_set_add,
      at'_drop, List.length_drop]
    by_cases ht : w.take p.length = p
    · have := length_le_of_take_eq ht
      by_cases hi : i < w.length - p.length
      · simp [ht, hi, show p.length + i < w.length by omega]
      · simp [ht, hi, show ¬ p.length + i < w.length by omega]
    · simp [ht]
  | cup i A =>
    simp only [shiftMove, step, prefixExt, eraseTwo_take_prefix, List.length_drop]
    by_cases ht : w.take p.length = p
    · have := length_le_of_take_eq ht
      rw [eraseTwo_drop_prefix w _ i this, show p.length + i + 1 = p.length + (i + 1) by omega,
        at'_drop, at'_drop]
      by_cases hi : i + 1 < w.length - p.length
      · simp [ht, hi, show p.length + (i + 1) < w.length by omega]
      · simp [ht, hi, show ¬ p.length + (i + 1) < w.length by omega]
    · simp [ht]
  | cap i A =>
    simp only [shiftMove, step, prefixExt, List.length_drop]
    by_cases ht : w.take p.length = p
    · have := length_le_of_take_eq ht
      by_cases hi : i ≤ w.length - p.length
      · have hi' : p.length + i ≤ w.length := by omega
        simp only [ht, hi, hi', ↓reduceIte, insertTwo_take_prefix w _ i hi',
          insertTwo_drop_prefix w _ i hi']
      · simp [ht, hi, show ¬ p.length + i ≤ w.length by omega]
    · by_cases hi' : p.length + i ≤ w.length
      · simp only [hi', ↓reduceIte, insertTwo_take_prefix w _ i hi', ht, mul_zero,
          Finset.sum_const_zero]
      · simp [ht, hi']
  | cross i =>
    simp only [shiftMove, step, prefixExt, swapAt_take_prefix, swapAt_drop_prefix, List.length_drop]
    by_cases ht : w.take p.length = p
    · have := length_le_of_take_eq ht
      rw [show p.length + i + 1 = p.length + (i + 1) by omega, at'_drop, at'_drop]
      by_cases hi : i + 1 < w.length - p.length
      · simp [ht, hi, show p.length + (i + 1) < w.length by omega]
      · simp [ht, hi, show ¬ p.length + (i + 1) < w.length by omega]
    · simp [ht]

/-! ## Programs -/

/-- A move in range commutes with the suffix extension. -/
theorem step_suffixExt (m : Move K d) {L : ℕ} (hm : MoveInRange m L) (s : List (Fin d))
    (ψ : List (Fin d) → K) :
    step par m (suffixExt L s ψ) = suffixExt (widthAfter m L) s (step par m ψ) := by
  cases m with
  | mat i A => exact step_suffixExt_mat par hm A s ψ
  | cup i A => exact step_suffixExt_cup par hm A s ψ
  | cap i A => exact step_suffixExt_cap par hm A s ψ
  | cross i => exact step_suffixExt_cross par hm s ψ

/-- **A program in range runs unchanged before a fixed suffix.** -/
theorem run_suffixExt : ∀ (P : List (Move K d)) {L : ℕ}, InRange P L → ∀ (s : List (Fin d))
    (ψ : List (Fin d) → K), run par P (suffixExt L s ψ) = suffixExt (widthOut P L) s (run par P ψ)
  | [], _, _, _, _ => rfl
  | m :: P, L, ⟨hm, hP⟩, s, ψ => by
    change run par P (step par m (suffixExt L s ψ)) = _
    rw [step_suffixExt par m hm s ψ, run_suffixExt P hP s]
    rfl

/-- **A shifted program runs after a fixed prefix.** -/
theorem run_prefixExt : ∀ (P : List (Move K d)) (p : List (Fin d)) (ψ : List (Fin d) → K),
    run par (P.map (shiftMove p.length)) (prefixExt p ψ) = prefixExt p (run par P ψ)
  | [], _, _ => rfl
  | m :: P, p, ψ => by
    change run par (P.map (shiftMove p.length)) (step par (shiftMove p.length m) (prefixExt p ψ)) = _
    rw [step_prefixExt par m p ψ, run_prefixExt P p]
    rfl

/-- One move is linear in the state. -/
theorem step_sum {ι : Type} (m : Move K d) (S : Finset ι) (c : ι → K) (φ : ι → List (Fin d) → K) :
    step par m (fun w => ∑ j ∈ S, c j * φ j w) = fun w => ∑ j ∈ S, c j * step par m (φ j) w := by
  funext w
  cases m with
  | mat i A =>
    simp only [step]; split_ifs
    · simp only [Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun (x : Fin d) _ => Finset.sum_congr rfl fun j _ => by ring
    · simp
  | cup i A =>
    simp only [step]; split_ifs
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    · simp
  | cap i A =>
    simp only [step]; split_ifs
    · simp only [Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun (x : Fin d) _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun (y : Fin d) _ => Finset.sum_congr rfl fun j _ => by ring
    · simp
  | cross i =>
    simp only [step]; split_ifs
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    · simp

/-- A program is linear in the state. -/
theorem run_sum {ι : Type} : ∀ (P : List (Move K d)) (S : Finset ι) (c : ι → K)
    (φ : ι → List (Fin d) → K),
    run par P (fun w => ∑ j ∈ S, c j * φ j w) = fun w => ∑ j ∈ S, c j * run par P (φ j) w
  | [], _, _, _ => rfl
  | m :: P, S, c, φ => by
    change run par P (step par m _) = _
    rw [step_sum par m S c φ, run_sum P S c (fun j => step par m (φ j))]
    rfl

/-- The state of one word. -/
def delta (x : List (Fin d)) : List (Fin d) → K := fun w => if w = x then 1 else 0

/-- **The kernel of a program**: its entry from the word `x` to the word `y`. -/
def kern (P : List (Move K d)) (y x : List (Fin d)) : K := run par P (delta x) y

/-- The delta state at a concatenation is the product of the delta states. -/
theorem delta_append (x s : List (Fin d)) :
    delta (K := K) (x ++ s) = suffixExt x.length s (delta x) := by
  funext w
  simp only [delta, suffixExt]
  by_cases h : w = x ++ s
  · subst h; simp
  · simp only [h, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso; apply h
      rw [← List.take_append_drop x.length w, h2, h1.2]
    · rfl
    · rfl

/-- Running a concatenated program runs the parts in order. -/
theorem run_append (P Q : List (Move K d)) (ψ : List (Fin d) → K) :
    run par (P ++ Q) ψ = run par Q (run par P ψ) := by
  simp [run, List.foldl_append]

/-- A state supported on words of length `M` is the sum of its values times the word states. -/
theorem eq_sum_delta {M : ℕ} (φ : List (Fin d) → K) (hφ : ∀ w, w.length ≠ M → φ w = 0) :
    φ = fun w => ∑ z : Fin M → Fin d, φ (List.ofFn z) * delta (List.ofFn z) w := by
  funext w
  by_cases hw : w.length = M
  · subst hw
    rw [Finset.sum_eq_single (fun j => w.get j)]
    · simp [delta]
    · intro z _ hz
      have : List.ofFn z ≠ w := fun h => hz (List.ofFn_injective (h.trans (List.ofFn_get w).symm))
      simp [delta, Ne.symm this]
    · simp
  · rw [hφ w hw]
    refine (Finset.sum_eq_zero fun z _ => ?_).symm
    have : w ≠ List.ofFn z := fun h => hw (by rw [h]; simp)
    simp [delta, this]

/-- The states reached from one word have the program's output width. -/
theorem run_delta_support (P : List (Move K d)) (x : List (Fin d)) (hP : InRange P x.length)
    (w : List (Fin d)) (hw : w.length ≠ widthOut P x.length) : run par P (delta x) w = 0 := by
  have h := run_suffixExt par P hP [] (delta x)
  have hx : suffixExt x.length [] (delta x) = (delta x : List (Fin d) → K) := by
    rw [← delta_append, List.append_nil]
  rw [hx] at h
  rw [h]
  simp [suffixExt, hw]

/-- **The kernel of a concatenation** is the product of the kernels. -/
theorem kern_append (P Q : List (Move K d)) (x y : List (Fin d)) (hP : InRange P x.length) :
    kern par (P ++ Q) y x = ∑ z : Fin (widthOut P x.length) → Fin d,
      kern par Q y (List.ofFn z) * kern par P (List.ofFn z) x := by
  simp only [kern]
  rw [run_append]
  conv_lhs => rw [eq_sum_delta (run par P (delta x)) (run_delta_support par P x hP), run_sum]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

/-- The suffix extension of a state is a sum over the prefixes. -/
theorem suffixExt_eq_sum (M : ℕ) (s : List (Fin d)) (φ : List (Fin d) → K) :
    suffixExt M s φ = fun w => ∑ z : Fin M → Fin d, φ (List.ofFn z) * prefixExt (List.ofFn z) (delta s) w := by
  funext w
  simp only [suffixExt, prefixExt, List.length_ofFn, delta]
  by_cases h : w.length = M + s.length ∧ w.drop M = s
  · have hM : M ≤ w.length := by omega
    have hz₀ : List.ofFn (fun j : Fin M => w.get ⟨j, by omega⟩) = w.take M := by
      apply List.ext_get <;> simp [hM]
    simp only [h, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single (fun j : Fin M => w.get ⟨j, by omega⟩)]
    · rw [hz₀]; simp
    · intro z _ hz
      have hne : w.take M ≠ List.ofFn z := by
        intro h'
        apply hz
        apply List.ofFn_injective
        rw [hz₀, h']
      simp [hne]
    · simp
  · simp only [h, ↓reduceIte]
    refine (Finset.sum_eq_zero fun z _ => ?_).symm
    by_cases ht : w.take M = List.ofFn z
    · have hd : w.drop M ≠ s := by
        intro hd
        apply h
        refine ⟨?_, hd⟩
        have h1 := congrArg List.length ht
        have h2 := congrArg List.length hd
        simp only [List.length_take, List.length_ofFn, List.length_drop] at h1 h2
        omega
      simp [ht, hd]
    · simp [ht]

/-- **The kernel of a tensor product**: a program on the first part followed by a shifted program
on the second part has the product kernel. -/
theorem kern_tensor (P Q : List (Move K d)) (x₁ x₂ y₁ y₂ : List (Fin d)) (hP : InRange P x₁.length)
    (hy : y₁.length = widthOut P x₁.length) :
    kern par (P ++ Q.map (shiftMove y₁.length)) (y₁ ++ y₂) (x₁ ++ x₂) =
      kern par P y₁ x₁ * kern par Q y₂ x₂ := by
  simp only [kern]
  rw [run_append, delta_append, run_suffixExt par P hP, suffixExt_eq_sum, run_sum]
  beta_reduce
  have hz₀ : List.ofFn (fun j : Fin (widthOut P x₁.length) => y₁.get ⟨j, by omega⟩) = y₁ := by
    apply List.ext_get <;> simp [hy]
  rw [Finset.sum_eq_single (fun j : Fin (widthOut P x₁.length) => y₁.get ⟨j, by omega⟩)]
  · rw [hz₀, run_prefixExt par Q y₁ (delta x₂), prefixExt_append]
  · intro z _ hz
    have hlen : (List.ofFn z).length = y₁.length := by simp [hy]
    rw [← hlen, run_prefixExt par Q (List.ofFn z) (delta x₂)]
    have htk : (y₁ ++ y₂).take (List.ofFn z).length = y₁ := by rw [hlen]; simp
    have hne : (y₁ ++ y₂).take (List.ofFn z).length ≠ List.ofFn z := by
      rw [htk]
      intro h
      apply hz
      apply List.ofFn_injective
      rw [hz₀, h]
    simp only [prefixExt, hne, ↓reduceIte, mul_zero]
  · simp

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
