module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.RolesUnit

/-!
# Tracking transitions through strand programs

The transitions of the strands of a word (`trList`) are carried through each move of a program whose
letters move transitions (`TrLetter`): a letter from `g` to `g'` sets the transition of its strand to
`g'` and needs `g` there, a cup inserts the transitions of its kernel, a cap removes two, a crossing
exchanges two (`track_step`). A program of such moves carries every nonzero kernel entry from a word
of transitions `L` to the word of transitions computed by the moves, and the transitions the letters
need are those of `L` (`track_kern`). A list of transitions read by blocks (`blocksTr`) is the
expansion of the transitions of the letters (`trList_of_blocksTr`, `blocksTr_of_trList`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix

variable {G : Type} [_root_.Group G] [DecidableEq G] {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {K : Type} [Field K] (par : Fin sd → ZMod 2)

/-- The transitions of the strands of a word. -/
def trList (w : List (Fin sd)) : List (Option G) := w.map (trOf crd)

/-- A letter moving the transition `g` to `g'` (a matrix letter), or joining `g` (first slot) and `g'`
(second slot) (a cup or cap kernel): every nonzero entry is between coordinates of these transitions. -/
def TrLetter (A : Matrix (Fin sd) (Fin sd) K) (g' g : G) : Prop :=
  ∀ y x, A y x ≠ 0 → trOf crd y = some g' ∧ trOf crd x = some g

/-- Graded move letters are transport letters. -/
theorem trLetter_gradedL_moveL (g' g : G) (M : Matrix (Fin n) (Fin n) K) :
    TrLetter crd (gradedL crd (moveL g' g M)) g' g := by
  intro y x h
  obtain ⟨a', i', a, i, rfl, rfl, hne⟩ := gradedL_ne_zero crd h
  obtain ⟨rfl, rfl⟩ := moveL_ne_zero hne
  exact ⟨trOf_crd crd _ _, trOf_crd crd _ _⟩

/-- The zero letter is a transport letter. -/
theorem trLetter_zero (g' g : G) : TrLetter crd (0 : Matrix (Fin sd) (Fin sd) K) g' g :=
  fun _ _ h => absurd rfl h

/-- A tracked move: a letter with its transitions, or a crossing. -/
inductive TMove (K : Type) (sd : ℕ) (G : Type) where
  | mat (i : ℕ) (A : Matrix (Fin sd) (Fin sd) K) (g' g : G)
  | cup (i : ℕ) (A : Matrix (Fin sd) (Fin sd) K) (g₁ g₂ : G)
  | cap (i : ℕ) (A : Matrix (Fin sd) (Fin sd) K) (g₁ g₂ : G)
  | cross (i : ℕ)

namespace TMove

/-- The move. -/
def toMove : TMove K sd G → Move K sd
  | .mat i A _ _ => .mat i A
  | .cup i A _ _ => .cup i A
  | .cap i A _ _ => .cap i A
  | .cross i => .cross i

/-- The letter carries its transitions. -/
def Good : TMove K sd G → Prop
  | .mat _ A g' g => TrLetter crd A g' g
  | .cup _ A g₁ g₂ => TrLetter crd A g₂ g₁
  | .cap _ A g₁ g₂ => TrLetter crd A g₂ g₁
  | .cross _ => True

/-- The transitions after the move. -/
def after : TMove K sd G → List (Option G) → List (Option G)
  | .mat i _ g' _, L => L.set i (some g')
  | .cup i _ g₁ g₂, L => insertTwo L i (some g₁) (some g₂)
  | .cap i _ _ _, L => eraseTwo L i
  | .cross i, L => swapAt L i

/-- The transitions the move needs. -/
def needs : TMove K sd G → List (Option G) → Prop
  | .mat i _ _ g, L => L[i]? = some (some g)
  | .cup _ _ _ _, _ => True
  | .cap i _ g₁ g₂, L => L[i]? = some (some g₁) ∧ L[i + 1]? = some (some g₂)
  | .cross _, _ => True

end TMove

/-- The transitions of a list after setting an entry. -/
theorem trList_set (w : List (Fin sd)) (i : ℕ) (u : Fin sd) :
    trList crd (w.set i u) = (trList crd w).set i (trOf crd u) := by
  simp [trList, List.map_set]

/-- The transitions after erasing two entries. -/
theorem trList_eraseTwo (w : List (Fin sd)) (i : ℕ) : trList crd (eraseTwo w i) = eraseTwo (trList crd w) i := by
  simp [trList, eraseTwo, List.map_take, List.map_drop]

/-- The transitions after inserting two entries. -/
theorem trList_insertTwo (w : List (Fin sd)) (i : ℕ) (x y : Fin sd) :
    trList crd (insertTwo w i x y) = insertTwo (trList crd w) i (trOf crd x) (trOf crd y) := by
  simp [trList, insertTwo, List.map_take, List.map_drop]

/-- The transitions after swapping two entries. -/
theorem trList_swapAt (w : List (Fin sd)) (i : ℕ) (hi : i + 1 < w.length) :
    trList crd (swapAt w i) = swapAt (trList crd w) i := by
  apply List.ext_getElem (by simp [trList, length_swapAt])
  intro j h1 h2
  have e1 := getD_swapAt w i hi j
  have e2 := getD_swapAt (trList crd w) i (by simpa [trList] using hi) j
  simp only [List.getD_eq_getElem?_getD] at e1 e2
  simp only [trList, List.getElem_map]
  have hj : j < w.length := by simpa [trList, length_swapAt] using h1
  have hj' : (Equiv.swap i (i + 1)) j < w.length := by
    rcases eq_or_ne j i with rfl | h
    · simp; omega
    rcases eq_or_ne j (i + 1) with rfl | h'
    · simp; omega
    · rw [Equiv.swap_apply_of_ne_of_ne h h']; exact hj
  rw [List.getElem?_eq_getElem (by simpa [length_swapAt] using hj), List.getElem?_eq_getElem hj',
    Option.getD_some, Option.getD_some] at e1
  have h2' : j < (trList crd w).length := by simpa [trList] using hj
  rw [List.getElem?_eq_getElem (by simpa [length_swapAt] using h2'),
    List.getElem?_eq_getElem (by simpa [trList] using hj'), Option.getD_some, Option.getD_some] at e2
  rw [e1] at *
  simp only [trList, List.getElem_map] at e2
  rw [e2]

/-- Swapping twice at the same position recovers the list. -/
theorem swapAt_swapAt' {α : Type} [Inhabited α] (w : List α) {i : ℕ} (hi : i + 1 < w.length) :
    swapAt (swapAt w i) i = w := by
  apply List.ext_getElem (by simp [length_swapAt])
  intro j h1 h2
  have e1 := getD_swapAt (swapAt w i) i (by rw [length_swapAt]; exact hi) j
  have e2 := getD_swapAt w i hi (Equiv.swap i (i + 1) j)
  rw [Equiv.swap_apply_self] at e2
  rw [e2] at e1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at e1
  exact e1

/-- Reinserting two erased entries recovers the list. -/
theorem insertTwo_eraseTwo {α : Type} (l : List α) (i : ℕ) (hi : i + 1 < l.length) :
    insertTwo (eraseTwo l i) i l[i] l[i + 1] = l := by
  have h1 : (l.take i).length = i := by simp; omega
  have hd : l.drop i = l[i] :: l[i + 1] :: l.drop (i + 2) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  simp only [insertTwo, eraseTwo, List.take_left' h1, List.drop_left' h1]
  rw [← hd, List.take_append_drop]

/-- Erasing two inserted entries recovers the list. -/
theorem eraseTwo_insertTwo' {α : Type} (y : List α) {i : ℕ} (hi : i ≤ y.length) (a b : α) :
    eraseTwo (insertTwo y i a b) i = y := by
  have h1 : (y.take i).length = i := List.length_take_of_le hi
  simp only [insertTwo, eraseTwo, List.take_left' h1]
  have e : (y.take i ++ a :: b :: y.drop i).drop (i + 2) = y.drop i := by
    rw [List.drop_append, h1]
    simp
  rw [e]
  exact List.take_append_drop i y

/-- **One tracked move** carries the support: the transitions after it are computed by the move, and
the transitions it needs were present. -/
theorem track_step (μ : TMove K sd G) (hμ : μ.Good crd) {ψ : List (Fin sd) → K} {C : Prop}
    {L : List (Option G)} (hψ : SuppIn ψ fun w => C ∧ trList crd w = L) :
    SuppIn (step par μ.toMove ψ) fun w => (C ∧ μ.needs L) ∧ trList crd w = μ.after L := by
  cases μ with
  | mat i A g' g =>
    intro w hw
    obtain ⟨hi, u, hA, hC, hL⟩ := suppIn_mat par hψ i A w hw
    obtain ⟨h1, h2⟩ := hμ _ _ hA
    have hwi : trOf crd w[i] = some g' := by simpa [at', List.getD_eq_getElem?_getD, hi] using h1
    rw [trList_set, h2] at hL
    subst hL
    refine ⟨⟨hC, by simp [TMove.needs, trList, hi]⟩, ?_⟩
    simp only [TMove.after, List.set_set]
    apply List.ext_getElem (by simp [trList])
    intro j h3 h4
    simp only [trList, List.getElem_set, List.getElem_map]
    split_ifs with hj
    · subst hj; rw [hwi]
    · rfl
  | cup i A g₁ g₂ =>
    intro w hw
    obtain ⟨hi, hA, hC, hL⟩ := suppIn_cup par hψ i A w hw
    obtain ⟨h1, h2⟩ := hμ _ _ hA
    refine ⟨⟨hC, trivial⟩, ?_⟩
    rw [trList_eraseTwo] at hL
    subst hL
    have hi' : i + 1 < (trList crd w).length := by simpa [trList] using hi
    have e1 : (trList crd w)[i] = some g₁ := by
      simpa [trList, at', List.getD_eq_getElem?_getD, show i < w.length by omega] using h2
    have e2 : (trList crd w)[i + 1] = some g₂ := by
      simpa [trList, at', List.getD_eq_getElem?_getD, hi] using h1
    simp only [TMove.after]
    rw [← e1, ← e2, insertTwo_eraseTwo _ i hi']
  | cap i A g₁ g₂ =>
    intro w hw
    obtain ⟨hi, x, y, hA, hC, hL⟩ := suppIn_cap par hψ i A w hw
    obtain ⟨h1, h2⟩ := hμ _ _ hA
    rw [trList_insertTwo] at hL
    subst hL
    have hl : i ≤ (trList crd w).length := by simpa [trList] using hi
    refine ⟨⟨hC, ?_, ?_⟩, ?_⟩
    · simp [insertTwo, hl, h2, List.length_take]
    · simp [insertTwo, hl, h1, List.length_take]
    · simp only [TMove.after]
      exact (eraseTwo_insertTwo' _ hl _ _).symm
  | cross i =>
    intro w hw
    obtain ⟨hi, hC, hL⟩ := suppIn_cross par hψ i w hw
    refine ⟨⟨hC, trivial⟩, ?_⟩
    rw [trList_swapAt crd w i hi] at hL
    subst hL
    simp only [TMove.after]
    rw [swapAt_swapAt' _ (by simpa [trList] using hi)]

/-- The transitions after a list of tracked moves. -/
def afterAll : List (TMove K sd G) → List (Option G) → List (Option G)
  | [], L => L
  | μ :: μs, L => afterAll μs (μ.after L)

/-- The transitions a list of tracked moves needs. -/
def needsAll : List (TMove K sd G) → List (Option G) → Prop
  | [], _ => True
  | μ :: μs, L => μ.needs L ∧ needsAll μs (μ.after L)

/-- Running good moves tracks the transitions. -/
theorem track_run : ∀ (μs : List (TMove K sd G)), (∀ μ ∈ μs, μ.Good crd) → ∀ {ψ : List (Fin sd) → K} {C : Prop}
    {L : List (Option G)}, SuppIn ψ (fun w => C ∧ trList crd w = L) →
    SuppIn (run par (μs.map TMove.toMove) ψ) fun w => (C ∧ needsAll μs L) ∧ trList crd w = afterAll μs L
  | [], _, ψ, C, L, h => suppIn_mono h fun w hw => ⟨⟨hw.1, trivial⟩, hw.2⟩
  | μ :: μs, hg, ψ, C, L, h => by
    have h1 := track_step crd par μ (hg μ List.mem_cons_self) h
    have h2 := track_run μs (fun μ' hμ' => hg μ' (List.mem_cons_of_mem _ hμ')) h1
    refine suppIn_mono h2 fun w hw => ⟨⟨hw.1.1.1, hw.1.1.2, hw.1.2⟩, hw.2⟩

/-- **A nonzero kernel entry of a tracked program**: the input has the transitions the moves need, and
the output has the transitions they compute. -/
theorem track_kern (μs : List (TMove K sd G)) (hg : ∀ μ ∈ μs, μ.Good crd) (x y : List (Fin sd))
    (hk : kern par (μs.map TMove.toMove) y x ≠ 0) :
    needsAll μs (trList crd x) ∧ trList crd y = afterAll μs (trList crd x) := by
  have h0 : SuppIn (delta (K := K) x) fun w => True ∧ trList crd w = trList crd x :=
    suppIn_mono (suppIn_delta x) fun w hw => ⟨trivial, by rw [hw]⟩
  have := track_run crd par μs hg h0 y hk
  exact ⟨this.1.2, this.2⟩

/-! ## Transitions of letters from transitions of strands -/

/-- A step sends the zero state to zero. -/
theorem step_zero_state (m : Move K sd) : step par m (0 : List (Fin sd) → K) = 0 := by
  funext w; cases m <;> simp [step]

/-- Running a program on the zero state gives zero. -/
theorem run_zero_state : ∀ (P : List (Move K sd)), run par P (0 : List (Fin sd) → K) = 0
  | [] => rfl
  | m :: P => by
    show run par P (step par m 0) = 0
    rw [step_zero_state, run_zero_state P]

/-- A program whose first move has a zero letter has the zero kernel. -/
theorem kern_zero_first (m : Move K sd) (hm : ∀ ψ : List (Fin sd) → K, step par m ψ = 0)
    (P : List (Move K sd)) (y x : List (Fin sd)) : kern par (m :: P) y x = 0 := by
  show run par P (step par m (delta x)) y = 0
  rw [hm, run_zero_state]; rfl

/-- A cap by the zero matrix gives zero. -/
theorem step_cap_zero (i : ℕ) (ψ : List (Fin sd) → K) : step par (.cap i 0) ψ = 0 := by
  funext w; simp [step]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
