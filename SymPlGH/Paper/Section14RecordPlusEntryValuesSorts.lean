module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesLifts
public import SymPlGH.Evaluation.Odd.Record.LiftedReadRows

/-!
# One sort for each letter of a leaf (Section 14.10, Lemma 14.47; Lemma 14.37)

A letter of a leaf of a compressed expression can stand at two places of the leaf: at the source and at the target of
an identity, or at the two legs of a bend, the second the dual of the first. Its typed letters there have one sort
(`leafEntry_sort`): at an identity they are equal; at a bend the typed letter of the dual leg is the dual of the typed
letter of the other (`LiftedLetters.word_dualWord`), of the same sort. So the sort of a letter at a lift is well
defined, and the moves of the steps of a chain compose along it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature}
  {ws : WordProgram}

/-! ## The places of the letters of a leaf -/

theorem lettersAt_place {o m k : ℕ} {b : Bool} {x : ℕ × ℕ} (h : ((lettersAt o m b)[k]?).map Prod.fst = some x) :
    k < m ∧ x = (o, k) := by
  by_cases hk : k < m
  · simp only [lettersAt, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at h
    exact ⟨hk, h.symm⟩
  · rw [List.getElem?_eq_none (by simp [lettersAt]; omega)] at h
    cases h

theorem rangeAt_place {o m n k : ℕ} {x : ℕ × ℕ}
    (h : (((List.range n).map fun j => ((o, m + j), false))[k]?).map Prod.fst = some x) :
    k < n ∧ x = (o, m + k) := by
  by_cases hk : k < n
  · simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at h
    exact ⟨hk, h.symm⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at h
    cases h

theorem cupAt_place {o n k : ℕ} {x : ℕ × ℕ}
    (h : ((lettersAt o n false ++ (lettersAt o n true).reverse)[k]?).map Prod.fst = some x) :
    k < n + n ∧ x = (o, if k < n then k else n + n - 1 - k) := by
  have hl : (lettersAt o n false).length = n := by simp [lettersAt]
  by_cases hk : k < n
  · rw [List.getElem?_append_left (by omega)] at h
    obtain ⟨h1, h2⟩ := lettersAt_place h
    exact ⟨by omega, by rw [if_pos hk]; exact h2⟩
  · rw [List.getElem?_append_right (by omega), hl] at h
    by_cases hk' : k - n < n
    · rw [List.getElem?_reverse (by simp [lettersAt]; omega)] at h
      simp only [lettersAt, List.length_map, List.length_range, List.getElem?_map] at h
      rw [List.getElem?_range (by omega)] at h
      simp only [Option.map_some, Option.some.injEq] at h
      refine ⟨by omega, ?_⟩
      rw [if_neg hk, ← h]
      congr 1
      omega
    · rw [List.getElem?_eq_none (by simp [lettersAt]; omega)] at h
      cases h

theorem capAt_place {o n k : ℕ} {x : ℕ × ℕ}
    (h : (((lettersAt o n true).reverse ++ lettersAt o n false)[k]?).map Prod.fst = some x) :
    k < n + n ∧ x = (o, if k < n then n - 1 - k else k - n) := by
  have hl : (lettersAt o n true).reverse.length = n := by simp [lettersAt]
  by_cases hk : k < n
  · rw [List.getElem?_append_left (by omega), List.getElem?_reverse (by simp [lettersAt]; omega)] at h
    simp only [lettersAt, List.length_map, List.length_range, List.getElem?_map] at h
    rw [List.getElem?_range (by omega)] at h
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨by omega, by rw [if_pos hk, ← h]⟩
  · rw [List.getElem?_append_right (by omega), hl] at h
    obtain ⟨h1, h2⟩ := lettersAt_place h
    exact ⟨by omega, by rw [if_neg hk]; exact h2⟩

/-! ## The typed letters of the dual legs of a bend -/

/-- **The typed letters of the dual leg of a bend**: the typed word of `w W^∨` at a lift has at the place
`|w| + (|w| - 1 - i)` the dual of the typed letter of `w` at `i`. -/
theorem word_cup_dual (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (w : Word) (l : H) {i : ℕ} (hi : i < w.length) {a : Fin RT.letters}
    (ha : (T.word ((w ++ WordNode.dualWord w).map X.letterOf) l)[i]? = some a) :
    (T.word ((w ++ WordNode.dualWord w).map X.letterOf) l)[w.length + (w.length - 1 - i)]? = some (RT.dual a) := by
  have hw := LiftedLetters.length_word T (w.map X.letterOf) l
  rw [List.map_append, T.word_append] at ha ⊢
  rw [List.getElem?_append_left (by simp [hw]; omega)] at ha
  rw [List.getElem?_append_right (by simp [hw]), hw, List.length_map, Nat.add_sub_cancel_left,
    LiftedLetters.word_dualWord T X.letterOf hσ hdualL w l]
  unfold RecordDatum.revDual
  rw [List.getElem?_reverse (by simp [hw]; omega), List.getElem?_map]
  simp only [List.length_map, hw, List.length_map]
  rw [show w.length - 1 - (w.length - 1 - i) = i by omega, ha]
  rfl

/-- **The typed letters of the dual leg of a cap**: the typed word of `W^∨ w` at a lift has at the place `|w| - 1 - i`
the dual of its typed letter at `|w| + i`. -/
theorem word_cap_dual (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (w : Word) (l : H) {i : ℕ} (hi : i < w.length) {a : Fin RT.letters}
    (ha : (T.word ((WordNode.dualWord w ++ w).map X.letterOf) l)[w.length + i]? = some a) :
    (T.word ((WordNode.dualWord w ++ w).map X.letterOf) l)[w.length - 1 - i]? = some (RT.dual a) := by
  set l' := wordPerm T.σ ((WordNode.dualWord w).map X.letterOf) * l with hl'
  have hback : wordPerm T.σ (w.map X.letterOf) * l' = l := by
    have h1 := LiftedLetters.wordPerm_dualWord T X.letterOf hσ w
    have h2 : wordPerm T.σ (w.map X.letterOf) * wordPerm T.σ ((WordNode.dualWord w).map X.letterOf) = 1 :=
      mul_eq_one_comm.mp h1
    rw [hl', ← mul_assoc, h2, one_mul]
  have hdl : ((WordNode.dualWord w).map X.letterOf).length = w.length := by
    rw [List.length_map, length_dualWord]
  have hw := LiftedLetters.length_word T (w.map X.letterOf) l'
  have hdw := LiftedLetters.length_word T ((WordNode.dualWord w).map X.letterOf) l
  rw [List.map_append, T.word_append] at ha ⊢
  rw [List.getElem?_append_right (by rw [hdw]; omega), hdw, hdl, Nat.add_sub_cancel_left] at ha
  rw [List.getElem?_append_left (by rw [hdw, hdl]; omega)]
  rw [← hback, LiftedLetters.word_dualWord T X.letterOf hσ hdualL w l']
  unfold RecordDatum.revDual
  rw [List.getElem?_reverse (by simp [hw]; omega), List.getElem?_map]
  simp only [List.length_map, hw, List.length_map]
  rw [show w.length - 1 - (w.length - 1 - i) = i by omega, ha]
  rfl

/-! ## One sort for each letter of a leaf -/

/-- A typed letter of a letter of one leaf: at a place of its source or of its target. -/
def OneLeafEntry (ℓ : CExpr R₀.signature) (o : ℕ) (ρ : H) (x : ℕ × ℕ) (a : Fin RT.letters) : Prop :=
  ∃ k : ℕ, (((runSrc ws ℓ o)[k]?).map Prod.fst = some x ∧
      (T.word (inLettersC X ws ℓ) (permLift (inProgram ℓ) ρ))[k]? = some a) ∨
    (((runTgt ws ℓ o)[k]?).map Prod.fst = some x ∧ (T.word (outLettersC X ws ℓ) (permLift (outP ℓ) ρ))[k]? = some a)

theorem some_inj_of {α : Type} {l : List α} {k : ℕ} {a a' : α} (h : l[k]? = some a) (h' : l[k]? = some a') :
    a = a' := Option.some.inj (h.symm.trans h')

/-- **The typed letters of a letter of one leaf have one sort**, when the dual letters undo their letters, the
typed letter of a dual is the dual of the typed letter at the lift after the letter, a dual letter has the sort of its
letter, and the permutations of the input and of the output of an identity are those of its letters. -/
theorem oneLeafEntry_sort (hin : ∀ s, inProgram s = wordPerm T.σ (inLettersC X ws s))
    (hout : ∀ s, outP s = wordPerm T.σ (outLettersC X ws s))
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b) :
    ∀ (ℓ : CExpr R₀.signature), (∀ f g, ℓ ≠ .comp f g) → (∀ f g, ℓ ≠ .tensor f g) → ∀ (o : ℕ) (ρ : H)
      {x : ℕ × ℕ} {a a' : Fin RT.letters},
      OneLeafEntry (T := T) (inProgram := inProgram) (outP := outP) (X := X) (ws := ws) ℓ o ρ x a →
      OneLeafEntry (T := T) (inProgram := inProgram) (outP := outP) (X := X) (ws := ws) ℓ o ρ x a' →
      RT.letterSort a = RT.letterSort a'
  | .comp f g, h1, _, _, _, _, _, _, _, _ => absurd rfl (h1 f g)
  | .tensor f g, _, h2, _, _, _, _, _, _, _ => absurd rfl (h2 f g)
  | .occ k0, _, _, o, ρ, x, a, a', ⟨k, hk⟩, ⟨k', hk'⟩ => by
      simp only [runSrc, runTgt] at hk hk'
      rcases hk with ⟨hx, ha⟩ | ⟨hx, ha⟩ <;> rcases hk' with ⟨hx', ha'⟩ | ⟨hx', ha'⟩
      · obtain ⟨-, e⟩ := lettersAt_place hx; obtain ⟨-, e'⟩ := lettersAt_place hx'
        have : k = k' := by have := e.symm.trans e'; simp only [Prod.mk.injEq] at this; exact this.2
        subst this; rw [some_inj_of ha ha']
      · obtain ⟨h1, e⟩ := lettersAt_place hx; obtain ⟨-, e'⟩ := rangeAt_place hx'
        have := e.symm.trans e'; simp only [Prod.mk.injEq] at this; omega
      · obtain ⟨-, e⟩ := rangeAt_place hx; obtain ⟨h1, e'⟩ := lettersAt_place hx'
        have := e.symm.trans e'; simp only [Prod.mk.injEq] at this; omega
      · obtain ⟨-, e⟩ := rangeAt_place hx; obtain ⟨-, e'⟩ := rangeAt_place hx'
        have : k = k' := by have := e.symm.trans e'; simp only [Prod.mk.injEq] at this; omega
        subst this; rw [some_inj_of ha ha']
  | .select ls, _, _, o, ρ, x, a, a', ⟨k, hk⟩, ⟨k', hk'⟩ => by
      simp only [runSrc, runTgt] at hk hk'
      rcases hk with ⟨hx, ha⟩ | ⟨hx, ha⟩ <;> rcases hk' with ⟨hx', ha'⟩ | ⟨hx', ha'⟩
      · obtain ⟨-, e⟩ := lettersAt_place hx; obtain ⟨-, e'⟩ := lettersAt_place hx'
        have : k = k' := by have := e.symm.trans e'; simp only [Prod.mk.injEq] at this; exact this.2
        subst this; rw [some_inj_of ha ha']
      · obtain ⟨h1, e⟩ := lettersAt_place hx; obtain ⟨-, e'⟩ := rangeAt_place hx'
        have := e.symm.trans e'; simp only [Prod.mk.injEq] at this; omega
      · obtain ⟨-, e⟩ := rangeAt_place hx; obtain ⟨h1, e'⟩ := lettersAt_place hx'
        have := e.symm.trans e'; simp only [Prod.mk.injEq] at this; omega
      · obtain ⟨-, e⟩ := rangeAt_place hx; obtain ⟨-, e'⟩ := rangeAt_place hx'
        have : k = k' := by have := e.symm.trans e'; simp only [Prod.mk.injEq] at this; omega
        subst this; rw [some_inj_of ha ha']
  | .table l s t, _, _, o, ρ, x, a, a', ⟨k, hk⟩, ⟨k', hk'⟩ => by
      simp only [runSrc, runTgt] at hk hk'
      rcases hk with ⟨hx, ha⟩ | ⟨hx, ha⟩ <;> rcases hk' with ⟨hx', ha'⟩ | ⟨hx', ha'⟩
      · obtain ⟨-, e⟩ := lettersAt_place hx; obtain ⟨-, e'⟩ := lettersAt_place hx'
        have : k = k' := by have := e.symm.trans e'; simp only [Prod.mk.injEq] at this; exact this.2
        subst this; rw [some_inj_of ha ha']
      · obtain ⟨h1, e⟩ := lettersAt_place hx; obtain ⟨-, e'⟩ := rangeAt_place hx'
        have := e.symm.trans e'; simp only [Prod.mk.injEq] at this; omega
      · obtain ⟨-, e⟩ := rangeAt_place hx; obtain ⟨h1, e'⟩ := lettersAt_place hx'
        have := e.symm.trans e'; simp only [Prod.mk.injEq] at this; omega
      · obtain ⟨-, e⟩ := rangeAt_place hx; obtain ⟨-, e'⟩ := rangeAt_place hx'
        have : k = k' := by have := e.symm.trans e'; simp only [Prod.mk.injEq] at this; omega
        subst this; rw [some_inj_of ha ha']
  | .read b, _, _, o, ρ, x, a, a', ⟨k, hk⟩, ⟨k', hk'⟩ => by
      have hT : ∀ {j : ℕ} {z : ℕ × ℕ}, (([((o, 1), false)] : List ((ℕ × ℕ) × Bool))[j]?).map Prod.fst = some z →
          j = 0 ∧ z = (o, 1) := by
        intro j z h
        cases j with
        | zero => simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
        | succ j => simp at h
      simp only [runSrc, runTgt] at hk hk'
      rcases hk with ⟨hx, ha⟩ | ⟨hx, ha⟩ <;> rcases hk' with ⟨hx', ha'⟩ | ⟨hx', ha'⟩
      · obtain ⟨-, e⟩ := lettersAt_place hx; obtain ⟨-, e'⟩ := lettersAt_place hx'
        have : k = k' := by have := e.symm.trans e'; simp only [Prod.mk.injEq] at this; exact this.2
        subst this; rw [some_inj_of ha ha']
      · obtain ⟨h1, e⟩ := lettersAt_place hx; obtain ⟨-, e'⟩ := hT hx'
        have := e.symm.trans e'; simp only [Prod.mk.injEq] at this; omega
      · obtain ⟨-, e⟩ := hT hx; obtain ⟨h1, e'⟩ := lettersAt_place hx'
        have := e.symm.trans e'; simp only [Prod.mk.injEq] at this; omega
      · obtain ⟨rfl, -⟩ := hT hx; obtain ⟨rfl, -⟩ := hT hx'
        rw [some_inj_of ha ha']
  | .identity q, _, _, o, ρ, x, a, a', ⟨k, hk⟩, ⟨k', hk'⟩ => by
      have hio : inLettersC X ws (.identity q) = outLettersC X ws (.identity q) := rfl
      have hl : permLift (inProgram (.identity q)) ρ = permLift (outP (.identity q)) ρ := by
        rw [hin, hout, hio]
      simp only [runSrc, runTgt] at hk hk'
      rw [hio, hl] at hk hk'
      have key : ∀ {j j' : ℕ} {b b' : Fin RT.letters},
          ((lettersAt o (portWordAt ws q).length false)[j]?).map Prod.fst = some x →
          ((lettersAt o (portWordAt ws q).length false)[j']?).map Prod.fst = some x →
          (T.word (outLettersC X ws (.identity q)) (permLift (outP (.identity q)) ρ))[j]? = some b →
          (T.word (outLettersC X ws (.identity q)) (permLift (outP (.identity q)) ρ))[j']? = some b' →
          RT.letterSort b = RT.letterSort b' := by
        intro j j' b b' hx hx' hb hb'
        obtain ⟨-, e⟩ := lettersAt_place hx; obtain ⟨-, e'⟩ := lettersAt_place hx'
        have : j = j' := by have := e.symm.trans e'; simp only [Prod.mk.injEq] at this; exact this.2
        subst this; rw [some_inj_of hb hb']
      rcases hk with ⟨hx, ha⟩ | ⟨hx, ha⟩ <;> rcases hk' with ⟨hx', ha'⟩ | ⟨hx', ha'⟩ <;> exact key hx hx' ha ha'
  | .cup q, _, _, o, ρ, x, a, a', ⟨k, hk⟩, ⟨k', hk'⟩ => by
      simp only [runSrc, runTgt, List.getElem?_nil, Option.map_none, reduceCtorEq, false_and, false_or] at hk hk'
      obtain ⟨hx, ha⟩ := hk
      obtain ⟨hx', ha'⟩ := hk'
      obtain ⟨h1, e⟩ := cupAt_place hx
      obtain ⟨h1', e'⟩ := cupAt_place hx'
      have ee := e.symm.trans e'
      simp only [Prod.mk.injEq, true_and] at ee
      set n := (portWordAt ws q).length with hn
      have hdual : ∀ {i j : ℕ} {b b' : Fin RT.letters}, i < n → j = n + (n - 1 - i) →
          (T.word (outLettersC X ws (.cup q)) (permLift (outP (.cup q)) ρ))[i]? = some b →
          (T.word (outLettersC X ws (.cup q)) (permLift (outP (.cup q)) ρ))[j]? = some b' →
          RT.letterSort b = RT.letterSort b' := by
        intro i j b b' hi hj hb hb'
        have := word_cup_dual hσ hdualL (portWordAt ws q) (permLift (outP (.cup q)) ρ) hi hb
        rw [← hj] at this
        rw [some_inj_of hb' this, hds]
      by_cases hkn : k < n <;> by_cases hkn' : k' < n
      · rw [if_pos hkn, if_pos hkn'] at ee; subst ee; rw [some_inj_of ha ha']
      · rw [if_pos hkn, if_neg hkn'] at ee; exact hdual hkn (by omega) ha ha'
      · rw [if_neg hkn, if_pos hkn'] at ee; exact (hdual hkn' (by omega) ha' ha).symm
      · rw [if_neg hkn, if_neg hkn'] at ee
        have : k = k' := by omega
        subst this; rw [some_inj_of ha ha']
  | .cap q, _, _, o, ρ, x, a, a', ⟨k, hk⟩, ⟨k', hk'⟩ => by
      simp only [runSrc, runTgt, List.getElem?_nil, Option.map_none, reduceCtorEq, false_and, or_false] at hk hk'
      obtain ⟨hx, ha⟩ := hk
      obtain ⟨hx', ha'⟩ := hk'
      obtain ⟨h1, e⟩ := capAt_place hx
      obtain ⟨h1', e'⟩ := capAt_place hx'
      have ee := e.symm.trans e'
      simp only [Prod.mk.injEq, true_and] at ee
      set n := (portWordAt ws q).length with hn
      have hdual : ∀ {i j : ℕ} {b b' : Fin RT.letters}, i < n → j = n - 1 - i →
          (T.word (inLettersC X ws (.cap q)) (permLift (inProgram (.cap q)) ρ))[n + i]? = some b →
          (T.word (inLettersC X ws (.cap q)) (permLift (inProgram (.cap q)) ρ))[j]? = some b' →
          RT.letterSort b = RT.letterSort b' := by
        intro i j b b' hi hj hb hb'
        have := word_cap_dual hσ hdualL (portWordAt ws q) (permLift (inProgram (.cap q)) ρ) hi hb
        rw [← hj] at this
        rw [some_inj_of hb' this, hds]
      by_cases hkn : k < n <;> by_cases hkn' : k' < n
      · rw [if_pos hkn, if_pos hkn'] at ee
        have : k = k' := by omega
        subst this; rw [some_inj_of ha ha']
      · rw [if_pos hkn, if_neg hkn'] at ee
        have hk'' : k' = n + (k' - n) := by omega
        rw [hk''] at ha'
        exact (hdual (i := k' - n) (by omega) (by omega) ha' ha).symm
      · rw [if_neg hkn, if_pos hkn'] at ee
        have hk'' : k = n + (k - n) := by omega
        rw [hk''] at ha
        exact hdual (i := k - n) (by omega) (by omega) ha ha'
      · rw [if_neg hkn, if_neg hkn'] at ee
        have : k = k' := by omega
        subst this; rw [some_inj_of ha ha']

/-- **The typed letters of a letter of the leaves of an expression have one sort.** -/
theorem leafEntry_sort (hin : ∀ s, inProgram s = wordPerm T.σ (inLettersC X ws s))
    (hout : ∀ s, outP s = wordPerm T.σ (outLettersC X ws s))
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b) (ρ : H) (c : CExpr R₀.signature) (o : ℕ)
    {x : ℕ × ℕ} {a a' : Fin RT.letters} (h : LeafEntry T inProgram outP X ws ρ c o x a)
    (h' : LeafEntry T inProgram outP X ws ρ c o x a') : RT.letterSort a = RT.letterSort a' := by
  obtain ⟨e, he, k, hk⟩ := h
  obtain ⟨e', he', k', hk'⟩ := h'
  have hidx : ∀ (e : ℕ × CExpr R₀.signature × H), e ∈ leafInfo (outP := outP) ρ c o → ∀ k : ℕ,
      ((((runSrc ws e.2.1 e.1)[k]?).map Prod.fst = some x ∧
          (T.word (inLettersC X ws e.2.1) (permLift (inProgram e.2.1) e.2.2))[k]? = some a) ∨
        (((runTgt ws e.2.1 e.1)[k]?).map Prod.fst = some x ∧
          (T.word (outLettersC X ws e.2.1) (permLift (outP e.2.1) e.2.2))[k]? = some a)) → x.1 = e.1 := by
    intro e he k hk
    have hl := (leafInfo_range ρ c o e he).2.2.1
    rcases hk with ⟨hx, -⟩ | ⟨hx, -⟩
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
      have := runSrc_range ws e.2.1 e.1 p (List.mem_of_getElem? hp)
      omega
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
      have := runTgt_range ws e.2.1 e.1 p (List.mem_of_getElem? hp)
      omega
  have hidx' : x.1 = e'.1 := by
    have hl := (leafInfo_range ρ c o e' he').2.2.1
    rcases hk' with ⟨hx, -⟩ | ⟨hx, -⟩
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
      have := runSrc_range ws e'.2.1 e'.1 p (List.mem_of_getElem? hp)
      omega
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
      have := runTgt_range ws e'.2.1 e'.1 p (List.mem_of_getElem? hp)
      omega
  have hee : e = e' := leafInfo_unique ρ c o e e' he he' ((hidx e he k hk).symm.trans hidx')
  subst hee
  obtain ⟨-, -, -, hc1, hc2⟩ := leafInfo_range ρ c o e he
  exact oneLeafEntry_sort hin hout hσ hdualL hds e.2.1 hc1 hc2 e.1 e.2.2 ⟨k, hk⟩ ⟨k', hk'⟩

end SymPlGH.Paper.Section14Record
