module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurns
public import SymPlGH.Paper.Section14RecordPlusEntryValuesBendData

/-!
# The data of the turn coordinates along the letters carrying them (Section 14.10, Lemma 14.47; Lemma 14.37)

The data of the turn slots of an expression (`turnDataL`) are those of its word nodes, offset by offset; the letters
carrying the turn coordinates (`turnLetters`) are those of its read cups, read caps and tables, coordinate by
coordinate. When every word node has one datum per turn slot, the datum at a turn coordinate is the datum of the word
node of its letter at the place of the coordinate among the turn slots of that node (`turnDataL_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
  (turns : List (ℕ × DecoSel R₀ ℕ)) (lifts : List (List H)) (P : DecoProgram)

/-- **The data of the turn slots of a word node** at the offset `e.1`. -/
def nodeData (e : ℕ × ℕ × CExpr R₀.signature) : List (SlotDatum RT) :=
  selDataL T lo tl hreaders₀ P ((turns.lookup e.1).getD (.lit [])) (lifts.getD e.1 [])

/-- **The letter carrying the turn slot `i` of a leaf** `e` at the leaf `o`: a letter of the target of a cup, of the
source of a cap, or a read letter of a table at one of its turn slots. -/
def LeafTurn (o : ℕ) (e : CExpr R₀.signature) (x : ℕ × ℕ) (i : ℕ) : Prop :=
  (∃ q, e = .cup q ∧ i < (runTgt ws e o).length ∧ x = ((runTgt ws e o).getD i letDflt).1) ∨
    (∃ q, e = .cap q ∧ i < (runSrc ws e o).length ∧ x = ((runSrc ws e o).getD i letDflt).1) ∨
    (∃ l s t p, e = .table l s t ∧ p ∈ tabTurns l s t ∧ x = (o, (portWordAt ws s).length + p.1) ∧ i = p.2)

/-- **One datum per turn slot gives one datum per turn coordinate.** -/
theorem length_turnDataL :
    ∀ (c : CExpr R₀.signature) (off o : ℕ),
      (∀ e ∈ wordNodesFrom c off o, (nodeData T lo tl hreaders₀ turns lifts P e).length =
        nTurns X ws letterCup e.2.2) →
      (turnDataL T lo tl hreaders₀ turns lifts P c off).length = nTurns X ws letterCup c
  | .comp f g, off, o, h => by
      simp only [turnDataL, List.length_append, SymPlGH.Evaluation.Odd.Record.nTurns_comp]
      rw [length_turnDataL f off o (fun e he => h e (List.mem_append_left _ he)),
        length_turnDataL g _ (o + leafCount f) (fun e he => h e (List.mem_append_right _ he))]
  | .tensor f g, off, o, h => by
      simp only [turnDataL, List.length_append, nTurns_tensor]
      rw [length_turnDataL f off o (fun e he => h e (List.mem_append_left _ he)),
        length_turnDataL g _ (o + leafCount f) (fun e he => h e (List.mem_append_right _ he))]
  | .table _ _ _, off, o, h => h (off, o, _) (by simp [wordNodesFrom])
  | .identity _, off, o, h => h (off, o, _) (by simp [wordNodesFrom])
  | .cup _, off, o, h => h (off, o, _) (by simp [wordNodesFrom])
  | .cap _, off, o, h => h (off, o, _) (by simp [wordNodesFrom])
  | .occ _, _, _, _ => rfl
  | .read _, _, _, _ => rfl
  | .select _, _, _, _ => rfl

/-- **The datum at a turn coordinate is the datum of the word node of its letter** at the place of the coordinate,
when every word node has one datum per turn slot and the letters of every leaf carry its turn slots only. -/
theorem turnDataL_at :
    ∀ (c : CExpr R₀.signature) (off tb o : ℕ),
      (∀ e ∈ wordNodesFrom c off o, (nodeData T lo tl hreaders₀ turns lifts P e).length =
        nTurns X ws letterCup e.2.2) →
      (∀ e ∈ wordNodesFrom c off o, ∀ x i, LeafTurn ws tabTurns e.2.1 e.2.2 x i → i < nTurns X ws letterCup e.2.2) →
      ∀ (x : ℕ × ℕ) (k : ℕ), (x, k) ∈ turnLetters X ws letterCup tabTurns c tb o →
        tb ≤ k ∧ k < tb + nTurns X ws letterCup c ∧ ∃ e ∈ wordNodesFrom c off o, ∃ i,
          (turnDataL T lo tl hreaders₀ turns lifts P c off)[k - tb]? =
            (nodeData T lo tl hreaders₀ turns lifts P e)[i]? ∧ LeafTurn ws tabTurns e.2.1 e.2.2 x i
  | .comp f g, off, tb, o, hfit, hb, x, k, hm => by
      simp only [turnLetters, List.mem_append] at hm
      have hlf := length_turnDataL T lo tl hreaders₀ X ws letterCup turns lifts P f off o
        (fun e he => hfit e (List.mem_append_left _ he))
      have hd : turnDataL T lo tl hreaders₀ turns lifts P (.comp f g) off =
          turnDataL T lo tl hreaders₀ turns lifts P f off ++ turnDataL T lo tl hreaders₀ turns lifts P g (off + nWord f) :=
        rfl
      rw [hd, SymPlGH.Evaluation.Odd.Record.nTurns_comp]
      rcases hm with hm | hm
      · obtain ⟨h1, h2, e, he, i, hi, hl⟩ := turnDataL_at f off tb o (fun e he => hfit e (List.mem_append_left _ he))
          (fun e he => hb e (List.mem_append_left _ he)) x k hm
        refine ⟨h1, by omega, e, List.mem_append_left _ he, i, ?_, hl⟩
        rw [List.getElem?_append_left (by omega)]
        exact hi
      · obtain ⟨h1, h2, e, he, i, hi, hl⟩ := turnDataL_at g (off + nWord f) _ (o + leafCount f)
          (fun e he => hfit e (List.mem_append_right _ he)) (fun e he => hb e (List.mem_append_right _ he)) x k hm
        refine ⟨by omega, by omega, e, List.mem_append_right _ he, i, ?_, hl⟩
        rw [List.getElem?_append_right (by omega), hlf, show k - tb - nTurns X ws letterCup f =
          k - (tb + nTurns X ws letterCup f) by omega]
        exact hi
  | .tensor f g, off, tb, o, hfit, hb, x, k, hm => by
      simp only [turnLetters, List.mem_append] at hm
      have hlf := length_turnDataL T lo tl hreaders₀ X ws letterCup turns lifts P f off o
        (fun e he => hfit e (List.mem_append_left _ he))
      have hd : turnDataL T lo tl hreaders₀ turns lifts P (.tensor f g) off =
          turnDataL T lo tl hreaders₀ turns lifts P f off ++ turnDataL T lo tl hreaders₀ turns lifts P g (off + nWord f) :=
        rfl
      rw [hd, nTurns_tensor]
      rcases hm with hm | hm
      · obtain ⟨h1, h2, e, he, i, hi, hl⟩ := turnDataL_at f off tb o (fun e he => hfit e (List.mem_append_left _ he))
          (fun e he => hb e (List.mem_append_left _ he)) x k hm
        refine ⟨h1, by omega, e, List.mem_append_left _ he, i, ?_, hl⟩
        rw [List.getElem?_append_left (by omega)]
        exact hi
      · obtain ⟨h1, h2, e, he, i, hi, hl⟩ := turnDataL_at g (off + nWord f) _ (o + leafCount f)
          (fun e he => hfit e (List.mem_append_right _ he)) (fun e he => hb e (List.mem_append_right _ he)) x k hm
        refine ⟨by omega, by omega, e, List.mem_append_right _ he, i, ?_, hl⟩
        rw [List.getElem?_append_right (by omega), hlf, show k - tb - nTurns X ws letterCup f =
          k - (tb + nTurns X ws letterCup f) by omega]
        exact hi
  | .cup q, off, tb, o, _, hb, x, k, hm => by
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
      obtain ⟨i, hi, rfl, rfl⟩ := hm
      have hl : LeafTurn ws tabTurns o (.cup q) ((runTgt ws (.cup (S := R₀.signature) q) o).getD i letDflt).1 i :=
        Or.inl ⟨q, rfl, hi, rfl⟩
      have : i < nTurns X ws letterCup (.cup q) := hb (off, o, .cup q) (by simp [wordNodesFrom]) _ i hl
      exact ⟨by omega, by omega, (off, o, .cup q), by simp [wordNodesFrom], i, by
        rw [show tb + i - tb = i by omega]; rfl, hl⟩
  | .cap q, off, tb, o, _, hb, x, k, hm => by
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
      obtain ⟨i, hi, rfl, rfl⟩ := hm
      have hl : LeafTurn ws tabTurns o (.cap q) ((runSrc ws (.cap (S := R₀.signature) q) o).getD i letDflt).1 i :=
        Or.inr (Or.inl ⟨q, rfl, hi, rfl⟩)
      have : i < nTurns X ws letterCup (.cap q) := hb (off, o, .cap q) (by simp [wordNodesFrom]) _ i hl
      exact ⟨by omega, by omega, (off, o, .cap q), by simp [wordNodesFrom], i, by
        rw [show tb + i - tb = i by omega]; rfl, hl⟩
  | .table l s t, off, tb, o, _, hb, x, k, hm => by
      simp only [turnLetters, List.mem_map, Prod.mk.injEq] at hm
      obtain ⟨p, hp, rfl, rfl⟩ := hm
      have hl : LeafTurn (R₀ := R₀) ws tabTurns o (.table l s t) (o, (portWordAt ws s).length + p.1) p.2 :=
        Or.inr (Or.inr ⟨l, s, t, p, rfl, hp, rfl, rfl⟩)
      have : p.2 < nTurns X ws letterCup (.table l s t) := hb (off, o, .table l s t) (by simp [wordNodesFrom]) _ _ hl
      exact ⟨by omega, by omega, (off, o, .table l s t), by simp [wordNodesFrom], p.2, by
        rw [show tb + p.2 - tb = p.2 by omega]; rfl, hl⟩
  | .identity _, _, _, _, _, _, _, _, hm => by simp [turnLetters] at hm
  | .occ _, _, _, _, _, _, _, _, hm => by simp [turnLetters] at hm
  | .read _, _, _, _, _, _, _, _, hm => by simp [turnLetters] at hm
  | .select _, _, _, _, _, _, _, _, hm => by simp [turnLetters] at hm

/-- **Every turn coordinate is carried by a letter** when every leaf carries each of its turn slots. -/
theorem exists_turnLetter :
    ∀ (c : CExpr R₀.signature) (tb o : ℕ),
      (∀ o' e, (o', e) ∈ leavesFrom c o → ∀ tb', ∀ i < nTurns X ws letterCup e,
        ∃ x, (x, tb' + i) ∈ turnLetters X ws letterCup tabTurns e tb' o') →
      ∀ k < nTurns X ws letterCup c, ∃ x, (x, tb + k) ∈ turnLetters X ws letterCup tabTurns c tb o
  | .comp f g, tb, o, h, k, hk => by
      rw [SymPlGH.Evaluation.Odd.Record.nTurns_comp] at hk
      simp only [turnLetters, List.mem_append]
      by_cases hf : k < nTurns X ws letterCup f
      · obtain ⟨x, hx⟩ := exists_turnLetter f tb o (fun o' e he => h o' e (List.mem_append_left _ he)) k hf
        exact ⟨x, Or.inl hx⟩
      · obtain ⟨x, hx⟩ := exists_turnLetter g (tb + nTurns X ws letterCup f) (o + leafCount f)
          (fun o' e he => h o' e (List.mem_append_right _ he)) (k - nTurns X ws letterCup f) (by omega)
        refine ⟨x, Or.inr ?_⟩
        rw [show tb + k = tb + nTurns X ws letterCup f + (k - nTurns X ws letterCup f) by omega]
        exact hx
  | .tensor f g, tb, o, h, k, hk => by
      rw [nTurns_tensor] at hk
      simp only [turnLetters, List.mem_append]
      by_cases hf : k < nTurns X ws letterCup f
      · obtain ⟨x, hx⟩ := exists_turnLetter f tb o (fun o' e he => h o' e (List.mem_append_left _ he)) k hf
        exact ⟨x, Or.inl hx⟩
      · obtain ⟨x, hx⟩ := exists_turnLetter g (tb + nTurns X ws letterCup f) (o + leafCount f)
          (fun o' e he => h o' e (List.mem_append_right _ he)) (k - nTurns X ws letterCup f) (by omega)
        refine ⟨x, Or.inr ?_⟩
        rw [show tb + k = tb + nTurns X ws letterCup f + (k - nTurns X ws letterCup f) by omega]
        exact hx
  | .table l s t, tb, o, h, k, hk => h o _ (by simp [leavesFrom]) tb k hk
  | .identity q, tb, o, h, k, hk => h o _ (by simp [leavesFrom]) tb k hk
  | .cup q, tb, o, h, k, hk => h o _ (by simp [leavesFrom]) tb k hk
  | .cap q, tb, o, h, k, hk => h o _ (by simp [leavesFrom]) tb k hk
  | .occ _, tb, o, h, k, hk => h o _ (by simp [leavesFrom]) tb k hk
  | .read _, tb, o, h, k, hk => h o _ (by simp [leavesFrom]) tb k hk
  | .select _, tb, o, h, k, hk => h o _ (by simp [leavesFrom]) tb k hk

/-- **The turn slots of the leaves are carried by their letters and only those** when a read cap has two turn slots
per letter of its port and every table carries exactly its turn slots `tabTurns`. -/
theorem leafTurns_of_counts
    (hcap : ∀ q, nTurns X ws letterCup (.cap q) = (portWordAt ws q).length + (portWordAt ws q).length)
    (htab : ∀ l s t, ∀ i < nTurns X ws letterCup (.table l s t), ∃ p ∈ tabTurns l s t, p.2 = i)
    (htab' : ∀ l s t, ∀ p ∈ tabTurns l s t, p.2 < nTurns X ws letterCup (.table l s t)) :
    (∀ (o : ℕ) (e : CExpr R₀.signature), (∀ f g, e ≠ .comp f g) → (∀ f g, e ≠ .tensor f g) → ∀ tb,
      ∀ i < nTurns X ws letterCup e, ∃ x, (x, tb + i) ∈ turnLetters X ws letterCup tabTurns e tb o) ∧
    (∀ (o : ℕ) (e : CExpr R₀.signature) x i, LeafTurn ws tabTurns o e x i → i < nTurns X ws letterCup e) := by
  constructor
  · intro o e hc ht tb i hi
    cases e with
    | cup q =>
        rw [nTurns_cup] at hi
        refine ⟨((runTgt ws (.cup (S := R₀.signature) q) o).getD i letDflt).1, ?_⟩
        simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq]
        exact ⟨i, by simp [runTgt, lettersAt]; omega, rfl, rfl⟩
    | cap q =>
        rw [hcap] at hi
        refine ⟨((runSrc ws (.cap (S := R₀.signature) q) o).getD i letDflt).1, ?_⟩
        simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq]
        exact ⟨i, by simp [runSrc, lettersAt]; omega, rfl, rfl⟩
    | table l s t =>
        obtain ⟨p, hp, rfl⟩ := htab l s t i hi
        exact ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
    | comp f g => exact absurd rfl (hc f g)
    | tensor f g => exact absurd rfl (ht f g)
    | occ k => exact absurd hi (by simp [nTurns, wordCoords])
    | read a => exact absurd hi (by simp [nTurns, wordCoords])
    | select ls => exact absurd hi (by simp [nTurns, wordCoords])
    | identity q => exact absurd hi (by simp [nTurns_identity])
  · intro o e x i h
    rcases h with ⟨q, rfl, hi, -⟩ | ⟨q, rfl, hi, -⟩ | ⟨l, s, t, p, rfl, hp, -, rfl⟩
    · rw [nTurns_cup]; simpa [runTgt, lettersAt] using hi
    · rw [hcap]; simpa [runSrc, lettersAt] using hi
    · exact htab' l s t p hp

end SymPlGH.Paper.Section14Record
