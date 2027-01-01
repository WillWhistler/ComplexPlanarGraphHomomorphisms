module

public import SymPlGH.Paper.Section14CompositeTreeCuts
public import SymPlGH.Paper.Section14CompositeNodes

/-!
# The blocks of a string in the words of the program (Section 14.10, Lemma 14.43, 'A cup in a front')

The blocks into which the string of a node is cut are themselves words of the program that spell the word of the
node (`refsCut_spellW`); the blocks of the cup of a node, in letters of the datum, are the expansions of these words
(`cupBlocks_eq_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **The blocks spell the word of the node** in the words of the program. -/
theorem refsCut_spellW (hB : Backward ws) :
    ∀ (f q : ℕ) (b : Bool) (cuts : List ℕ), q < ws.length →
      (refsCut Cat ws f q b cuts).flatMap (fun r => Item.word ws (.node r.1 r.2)) = Item.word ws (.node q b)
  | 0, q, b, cuts, hq => by simp [refsCut]
  | f + 1, q, b, cuts, hq => by
      by_cases hc : (cuts.any fun c => decide (0 < c ∧ c < (oflat Cat ws q b).length)) = true
      · rw [refsCut, if_pos hc]
        rcases hnode : ws.getD q .empty with _ | ⟨a, o⟩ | ⟨x, y⟩ | x
        · simp
        · simp
        · obtain ⟨hw, hx, hy⟩ := word_cat_of_split hB hq hnode
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [List.flatMap_append, refsCut_spellW hB f x false _ (by omega),
              refsCut_spellW hB f y false _ (by omega)]
            simp [Item.word, hw]
          · simp only [↓reduceIte]
            rw [List.flatMap_append, refsCut_spellW hB f y true _ (by omega),
              refsCut_spellW hB f x true _ (by omega)]
            simp [Item.word, hw, WordNode.dualWord_append]
        · obtain ⟨hw, hx⟩ := word_dual_of_split hB hq hnode
          simp only
          rw [refsCut_spellW hB f x (!b) cuts (by omega)]
          cases b <;> simp [Item.word, hw, dualWord_dualWord_v]
      · rw [refsCut, if_neg hc]
        simp

/-- The native blocks of the cup of a node. -/
def cupBlocksW (Cat : PlusCatalogue P) (ws : WordProgram) (p : ℕ) (G : List ℕ) : List Word :=
  (refsCut Cat ws (p + 1) p false (wrapCuts (Cat.flatW (ws.word p)).length 0
    (G ++ G.map ((Cat.flatW (ws.word p)).length + ·)))).map fun r => Item.word ws (.node r.1 r.2)

theorem cupBlocksW_flatten (hB : Backward ws) {p : ℕ} (hp : p < ws.length) (G : List ℕ) :
    (cupBlocksW Cat ws p G).flatten = ws.word p := by
  rw [cupBlocksW, ← List.flatMap_def, refsCut_spellW hB _ _ _ _ hp]
  rfl

/-- **The blocks of the cup of a node are the expansions of its native blocks.** -/
theorem cupBlocks_eq_map {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = wholeWord wk a) (p : ℕ) (G : List ℕ) :
    cupBlocks Cat ws p G = (cupBlocksW Cat ws p G).map (expandW wk) := by
  rw [cupBlocks, cupBlocksW, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply]
  rcases r with ⟨q, b⟩
  cases b
  · simp [oflat, Item.word, flatW_eq hwl]
  · simp only [oflat, Item.word, ↓reduceIte]
    rw [← flatW_dual hwl, flatW_eq hwl]

end SymPlGH.Paper.Section14Composite
