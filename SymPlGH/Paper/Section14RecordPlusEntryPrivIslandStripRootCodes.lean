module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripCupRec

/-!
# The cups and the strips of an expression at their letters (Section 14.10; proof of Lemma 14.23)

The cup `n` of an expression, at its turn offset `x` with a word of length `m` (`cupTurnsL`), is the cup `n` among its
leaves (`cupOffs`); its letter `k` or `2m - 1 - k` carries its turn slot `x + k` (`cupTurnsL_carriers`). The strip `n`,
at its turn offset `y` with `nt` turn slots (`stripTurnsL`), is the strip `n` among its leaves (`stripOffs`), and the
read letters of its table carry its turn slots from `y` on (`stripTurnsL_carriers`). Both lie in the turn slots of the
expression (`cupTurnsL_bound`, `stripTurnsL_bound`), so the codes at the cups and strips on two slices of turn tuples
are the equalities of the turn tuples at the shifted slots (`codesOK_slices`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record

section Lists

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **The far index of the slot `k` of a cup of `m` letters**: the letter `k` of the cup on its first half, the letter
`2m - 1 - k` on its second. -/
def cupIdx (m k : ℕ) : ℕ := if k < m then k else 2 * m - 1 - k

theorem getElem?_append_cupStrip {α : Type} {A B : List α} {n : ℕ} {a : α} (h : (A ++ B)[n]? = some a) :
    A[n]? = some a ∨ B[n - A.length]? = some a := by
  by_cases hn : n < A.length
  · rw [List.getElem?_append_left hn] at h; exact Or.inl h
  · rw [List.getElem?_append_right (by omega)] at h; exact Or.inr h

theorem getD_runTgt_cup_fst (q : ℕ × Bool) (o k : ℕ) (hk : k < 2 * (portWordAt ws q).length) :
    ((runTgt ws (.cup (S := R₀.signature) q) o).getD k letDflt).1 = (o, cupIdx (portWordAt ws q).length k) := by
  unfold cupIdx
  simp only [runTgt, lettersAt]
  by_cases h : k < (portWordAt ws q).length
  · rw [if_pos h, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using h)]
    simp
  · rw [if_neg h, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range, List.getElem_reverse, List.getElem_map, List.getElem_range]
    simp only [Prod.mk.injEq, true_and]
    omega

theorem length_cupOffs_shift (c : CExpr R₀.signature) (o : ℕ) : (cupOffs c o).length = (cupOffs c 0).length := by
  rw [cupOffs_shift c o, List.length_map]

theorem length_stripOffs_shift (stripL : ℕ → Bool) (c : CExpr R₀.signature) (o : ℕ) :
    (stripOffs stripL c o).length = (stripOffs stripL c 0).length := by
  rw [stripOffs_shift stripL c o, List.length_map]

/-- **The cup `n` of an expression at its letters**: the cup `n` among the leaves, whose letter `cupIdx m k` carries
the turn slot `x + k` for every `k < 2m`. -/
theorem cupTurnsL_carriers : ∀ (c : CExpr R₀.signature) (tb o n x m : ℕ),
    (cupTurnsL X ws letterCup c tb)[n]? = some (x, m) →
    ∃ (oc : ℕ) (q : ℕ × Bool), (cupOffs c o)[n]? = some oc ∧ (oc, CExpr.cup q) ∈ leavesFrom c o ∧
      m = (portWordAt ws q).length ∧
      ∀ k < 2 * m, ((oc, cupIdx m k), x + k) ∈ turnLetters X ws letterCup tabTurns c tb o
  | .comp f g, tb, o, n, x, m, h => by
      have hl : (cupTurnsL X ws letterCup f tb).length = (cupOffs f o).length := by
        rw [length_cupTurnsL, length_cupOffs_shift f o]
      simp only [cupTurnsL] at h
      by_cases hn : n < (cupTurnsL X ws letterCup f tb).length
      · rw [List.getElem?_append_left hn] at h
        obtain ⟨oc, q, h1, h2, h3, h4⟩ := cupTurnsL_carriers f tb o n x m h
        refine ⟨oc, q, ?_, List.mem_append_left _ h2, h3, fun k hk => List.mem_append_left _ (h4 k hk)⟩
        rw [cupOffs_comp, List.getElem?_append_left (by omega)]; exact h1
      · rw [List.getElem?_append_right (by omega)] at h
        obtain ⟨oc, q, h1, h2, h3, h4⟩ := cupTurnsL_carriers g _ (o + leafCount f) _ x m h
        refine ⟨oc, q, ?_, List.mem_append_right _ h2, h3, fun k hk => List.mem_append_right _ (h4 k hk)⟩
        rw [cupOffs_comp, List.getElem?_append_right (by omega), ← hl]; exact h1
  | .tensor f g, tb, o, n, x, m, h => by
      have hl : (cupTurnsL X ws letterCup f tb).length = (cupOffs f o).length := by
        rw [length_cupTurnsL, length_cupOffs_shift f o]
      simp only [cupTurnsL] at h
      by_cases hn : n < (cupTurnsL X ws letterCup f tb).length
      · rw [List.getElem?_append_left hn] at h
        obtain ⟨oc, q, h1, h2, h3, h4⟩ := cupTurnsL_carriers f tb o n x m h
        refine ⟨oc, q, ?_, List.mem_append_left _ h2, h3, fun k hk => List.mem_append_left _ (h4 k hk)⟩
        rw [cupOffs_tensor, List.getElem?_append_left (by omega)]; exact h1
      · rw [List.getElem?_append_right (by omega)] at h
        obtain ⟨oc, q, h1, h2, h3, h4⟩ := cupTurnsL_carriers g _ (o + leafCount f) _ x m h
        refine ⟨oc, q, ?_, List.mem_append_right _ h2, h3, fun k hk => List.mem_append_right _ (h4 k hk)⟩
        rw [cupOffs_tensor, List.getElem?_append_right (by omega), ← hl]; exact h1
  | .cup q, tb, o, n, x, m, h => by
      simp only [cupTurnsL] at h
      cases n with
      | succ n => simp at h
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨o, q, by simp [cupOffs, leavesFrom], by simp [leavesFrom], rfl, fun k hk => ?_⟩
          simp only [turnLetters, List.mem_map, List.mem_range]
          exact ⟨k, by rw [length_runTgt_cup]; exact hk, by rw [getD_runTgt_cup_fst ws q o k hk]⟩
  | .occ _, _, _, _, _, _, h | .read _, _, _, _, _, _, h | .select _, _, _, _, _, _, h
  | .identity _, _, _, _, _, _, h | .cap _, _, _, _, _, _, h | .table _ _ _, _, _, _, _, _, h => by
      simp [cupTurnsL] at h

/-- **The strip `n` of an expression at its letters**: the strip `n` among the leaves, a table of the class whose
read letters carry its turn slots from the turn offset of the strip on. -/
theorem stripTurnsL_carriers (stripL : ℕ → Bool) : ∀ (c : CExpr R₀.signature) (tb o n y nt : ℕ),
    (stripTurnsL X ws letterCup stripL c tb)[n]? = some (y, nt) →
    ∃ (os l : ℕ) (s t : ℕ × Bool), (stripOffs stripL c o)[n]? = some os ∧
      (os, CExpr.table l s t) ∈ leavesFrom c o ∧ stripL l = true ∧
      nt = nTurns X ws letterCup (.table l s t) ∧
      ∀ p ∈ tabTurns l s t, ((os, (portWordAt ws s).length + p.1), y + p.2) ∈ turnLetters X ws letterCup tabTurns c tb o
  | .comp f g, tb, o, n, y, nt, h => by
      have hl : (stripTurnsL X ws letterCup stripL f tb).length = (stripOffs stripL f o).length := by
        rw [length_stripTurnsL, length_stripOffs_shift stripL f o]
      simp only [stripTurnsL] at h
      by_cases hn : n < (stripTurnsL X ws letterCup stripL f tb).length
      · rw [List.getElem?_append_left hn] at h
        obtain ⟨os, l, s, t, h1, h2, h3, h4, h5⟩ := stripTurnsL_carriers stripL f tb o n y nt h
        refine ⟨os, l, s, t, ?_, List.mem_append_left _ h2, h3, h4, fun p hp => List.mem_append_left _ (h5 p hp)⟩
        rw [stripOffs_comp, List.getElem?_append_left (by omega)]; exact h1
      · rw [List.getElem?_append_right (by omega)] at h
        obtain ⟨os, l, s, t, h1, h2, h3, h4, h5⟩ := stripTurnsL_carriers stripL g _ (o + leafCount f) _ y nt h
        refine ⟨os, l, s, t, ?_, List.mem_append_right _ h2, h3, h4, fun p hp => List.mem_append_right _ (h5 p hp)⟩
        rw [stripOffs_comp, List.getElem?_append_right (by omega), ← hl]; exact h1
  | .tensor f g, tb, o, n, y, nt, h => by
      have hl : (stripTurnsL X ws letterCup stripL f tb).length = (stripOffs stripL f o).length := by
        rw [length_stripTurnsL, length_stripOffs_shift stripL f o]
      simp only [stripTurnsL] at h
      by_cases hn : n < (stripTurnsL X ws letterCup stripL f tb).length
      · rw [List.getElem?_append_left hn] at h
        obtain ⟨os, l, s, t, h1, h2, h3, h4, h5⟩ := stripTurnsL_carriers stripL f tb o n y nt h
        refine ⟨os, l, s, t, ?_, List.mem_append_left _ h2, h3, h4, fun p hp => List.mem_append_left _ (h5 p hp)⟩
        rw [stripOffs_tensor, List.getElem?_append_left (by omega)]; exact h1
      · rw [List.getElem?_append_right (by omega)] at h
        obtain ⟨os, l, s, t, h1, h2, h3, h4, h5⟩ := stripTurnsL_carriers stripL g _ (o + leafCount f) _ y nt h
        refine ⟨os, l, s, t, ?_, List.mem_append_right _ h2, h3, h4, fun p hp => List.mem_append_right _ (h5 p hp)⟩
        rw [stripOffs_tensor, List.getElem?_append_right (by omega), ← hl]; exact h1
  | .table l s t, tb, o, n, y, nt, h => by
      simp only [stripTurnsL] at h
      by_cases hs : stripL l = true
      · rw [if_pos hs] at h
        cases n with
        | succ n => simp at h
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨o, l, s, t, by simp [stripOffs, leavesFrom, hs], by simp [leavesFrom], hs, rfl, fun p hp => ?_⟩
            simp only [turnLetters, List.mem_map]
            exact ⟨p, hp, rfl⟩
      · rw [if_neg hs] at h
        simp at h
  | .occ _, _, _, _, _, _, h | .read _, _, _, _, _, _, h | .select _, _, _, _, _, _, h
  | .identity _, _, _, _, _, _, h | .cap _, _, _, _, _, _, h | .cup _, _, _, _, _, _, h => by
      simp [stripTurnsL] at h

/-- **A cup lies in the turn slots of the expression.** -/
theorem cupTurnsL_bound : ∀ (c : CExpr R₀.signature) (tb n x m : ℕ),
    (cupTurnsL X ws letterCup c tb)[n]? = some (x, m) → tb ≤ x ∧ x + 2 * m ≤ tb + nTurns X ws letterCup c
  | .comp f g, tb, n, x, m, h => by
      simp only [cupTurnsL] at h
      rw [SymPlGH.Evaluation.Odd.Record.nTurns_comp]
      rcases getElem?_append_cupStrip h with h | h
      · have := cupTurnsL_bound f tb _ x m h; omega
      · have := cupTurnsL_bound g _ _ x m h; omega
  | .tensor f g, tb, n, x, m, h => by
      simp only [cupTurnsL] at h
      rw [SymPlGH.Evaluation.Odd.Record.nTurns_tensor]
      rcases getElem?_append_cupStrip h with h | h
      · have := cupTurnsL_bound f tb _ x m h; omega
      · have := cupTurnsL_bound g _ _ x m h; omega
  | .cup q, tb, n, x, m, h => by
      simp only [cupTurnsL] at h
      rw [nTurns_cup]
      cases n with
      | succ n => simp at h
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          omega
  | .occ _, _, _, _, _, h | .read _, _, _, _, _, h | .select _, _, _, _, _, h
  | .identity _, _, _, _, _, h | .cap _, _, _, _, _, h | .table _ _ _, _, _, _, _, h => by
      simp [cupTurnsL] at h

/-- **A strip lies in the turn slots of the expression.** -/
theorem stripTurnsL_bound (stripL : ℕ → Bool) : ∀ (c : CExpr R₀.signature) (tb n y nt : ℕ),
    (stripTurnsL X ws letterCup stripL c tb)[n]? = some (y, nt) → tb ≤ y ∧ y + nt ≤ tb + nTurns X ws letterCup c
  | .comp f g, tb, n, y, nt, h => by
      simp only [stripTurnsL] at h
      rw [SymPlGH.Evaluation.Odd.Record.nTurns_comp]
      rcases getElem?_append_cupStrip h with h | h
      · have := stripTurnsL_bound stripL f tb _ y nt h; omega
      · have := stripTurnsL_bound stripL g _ _ y nt h; omega
  | .tensor f g, tb, n, y, nt, h => by
      simp only [stripTurnsL] at h
      rw [SymPlGH.Evaluation.Odd.Record.nTurns_tensor]
      rcases getElem?_append_cupStrip h with h | h
      · have := stripTurnsL_bound stripL f tb _ y nt h; omega
      · have := stripTurnsL_bound stripL g _ _ y nt h; omega
  | .table l s t, tb, n, y, nt, h => by
      simp only [stripTurnsL] at h
      split at h
      · cases n with
        | succ n => simp at h
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            omega
      · simp at h
  | .occ _, _, _, _, _, h | .read _, _, _, _, _, h | .select _, _, _, _, _, h
  | .identity _, _, _, _, _, h | .cap _, _, _, _, _, h | .cup _, _, _, _, _, h => by
      simp [stripTurnsL] at h

end Lists

section Slices

variable {Q : PlusData} (X X' : CompressedExpansion Q.R.signature) (ws ws' : WordProgram)
  (letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
  (stripL : ℕ → Bool) {d : ℕ}

/-- **The codes at the cups and strips on two slices of turn tuples** are the equalities of the turn tuples at the
slots shifted by the starts of the slices, when the tree lies in the first slice and the enlarged tree, from `o'` on,
in the second. -/
theorem codesOK_slices (tP tQ : List (Fin d)) (tb tb' NE NE' o' : ℕ) (F e : CExpr Q.R.signature)
    (hF : nTurns X ws letterCup F ≤ NE) (he : o' + nTurns X' ws' letterCup' e ≤ NE')
    (h : ∀ (n x m y nt : ℕ), (cupTurnsL X ws letterCup F 0)[2 * n + 1]? = some (x, m) →
      (stripTurnsL X' ws' letterCup' stripL e o')[n]? = some (y, nt) →
      ∀ k < 2 * m, TurnEq tP tQ (tb + x + k) (tb' + y + k) ∧ k < nt) :
    CodesOK X X' ws ws' letterCup letterCup' stripL ((tP.drop tb).take NE) ((tQ.drop tb').take NE') F e 0 o' := by
  intro n x m y nt hx hy k hk
  obtain ⟨⟨v, h1, h2⟩, hkn⟩ := h n x m y nt hx hy k hk
  have bx := cupTurnsL_bound X ws letterCup F 0 _ x m hx
  have bY := stripTurnsL_bound X' ws' letterCup' stripL e o' n y nt hy
  refine ⟨⟨v, ?_, ?_⟩, hkn⟩
  · rw [getElem?_slice _ _ _ _ (by omega), ← Nat.add_assoc]; exact h1
  · rw [getElem?_slice _ _ _ _ (by omega), ← Nat.add_assoc]; exact h2

end Slices

end SymPlGH.Paper.Section14Record
