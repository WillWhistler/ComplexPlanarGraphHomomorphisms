module

public import SymPlGH.Paper.Section14PlusWrapFamilyBandDesc
public import SymPlGH.Paper.Section14PlusLeafDescent

/-!
# Lemma 14.36: the leaf of a position of a flattened node and its letter

At a flattened node `Y` of the program of `D⁺` whose concatenations refer to earlier nodes or, in the second part, to
the node itself, the leaf `selDesc Y j x.1` of the position `j` reached along the child slots is a node of the program,
and the occurrence reached carries at its letter the letter of the occurrence `x` of `Y` at `j`: the block letters are
the same and so are the names of the letters (`selDesc_block`, the blocks of the children `subBlock`,
`blockLetter_subBlockAt`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The leaf of the position `j` of a flattened node carries the letter of the occurrence at `j`**: for a node `Y`
of the program and any occurrence `x`, the node `selDesc Y j x.1` is a node of the program, the letter `0` of the
occurrence reached is the letter `j` of the occurrence `x`, and the name of its first letter is the name of the letter
`j` of the word of `Y`. -/
theorem selDesc_block
    (hcatw : ∀ Y' < Cat.n0 r.program, ∀ a b, (Record.tws Cat K r).getD Y' .empty = .cat a b → a < Y' ∧ b ≤ Y') :
    ∀ Y, Y < Cat.n0 r.program → ∀ (x : Occ) (j : ℕ), j < Record.flen Cat K r Y →
      ((Record.ribbonDiagram Cat K r).selDesc Y j x.1).1 < Cat.n0 r.program ∧
      blockLetter (Record.tws Cat K r) ((Record.ribbonDiagram Cat K r).selDesc Y j x.1).1
          (Record.occOf Cat K r (((Record.ribbonDiagram Cat K r).selDesc Y j x.1).2, x.2)) 0 =
        blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) j ∧
      (((Record.tws Cat K r).word ((Record.ribbonDiagram Cat K r).selDesc Y j x.1).1)[0]?).map Prod.fst =
        (((Record.tws Cat K r).word Y)[j]?).map Prod.fst := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
  intro hY x j hj
  have hw := word_eq_readBefore (Record.tws Cat K r) Y
  have hfl : ∀ X, Record.flen Cat K r X = ((Record.tws Cat K r).word X).length := fun _ => rfl
  rw [RibbonDiagram.selDesc_eq, progNode_rd hY]
  cases hn : (Record.tws Cat K r).getD Y .empty with
  | empty =>
      simp only [Record.flen, hw, hn, WordNode.read, List.length_nil] at hj
      omega
  | letter c o =>
      simp only [Record.flen, hw, hn, WordNode.read, List.length_singleton] at hj
      obtain rfl : j = 0 := by omega
      exact ⟨hY, rfl, rfl⟩
  | cat a b =>
      obtain ⟨ha, hb⟩ := hcatw Y hY a b hn
      simp only [convNode]
      have hs0 : Record.slotOf Cat K r Y 0 = some (a, 0, false) := by
        unfold Record.slotOf; rw [hn]; rfl
      have ea := hfl a
      have eb := hfl b
      have eY := hfl Y
      rcases Nat.lt_or_eq_of_le hb with hb | hb
      · have hwY : (Record.tws Cat K r).word Y =
            (Record.tws Cat K r).word a ++ (Record.tws Cat K r).word b := by
          rw [hw, hn]; simp [WordNode.read, ha, hb]
        have hs1 : Record.slotOf Cat K r Y 1 = some (b, Record.flen Cat K r a, false) := by
          unfold Record.slotOf; rw [hn]; simp [ha]
        have hla := len_rd (Cat := Cat) (K := K) (r := r) a (ha.trans hY)
        simp only [ha, hb, and_self, ↓reduceDIte, hla]
        have hjY : j < Record.flen Cat K r a + Record.flen Cat K r b := by
          simpa only [Record.flen, hwY, List.length_append] using hj
        by_cases hj1 : j < Record.flen Cat K r a
        · simp only [hj1, ↓reduceIte]
          obtain ⟨i1, i2, i3⟩ := ih a ha (ha.trans hY) (partOcc Y 0 x) j hj1
          refine ⟨i1, ?_, ?_⟩
          · refine i2.trans ?_
            rw [occOf_partOcc hs0 x, blockLetter_subBlockAt (Record.tws Cat K r) (Record.occOf Cat K r x)
              (by simp only [Record.flen, hwY, List.length_append]; omega) hj1]
            simp
          · refine i3.trans ?_
            rw [hwY, List.getElem?_append_left hj1]
        · simp only [hj1, ↓reduceIte]
          obtain ⟨i1, i2, i3⟩ := ih b hb (hb.trans hY) (partOcc Y 1 x) (j - Record.flen Cat K r a) (by omega)
          refine ⟨i1, ?_, ?_⟩
          · refine i2.trans ?_
            rw [occOf_partOcc hs1 x, blockLetter_subBlockAt (Record.tws Cat K r) (Record.occOf Cat K r x)
              (by simp only [Record.flen, hwY, List.length_append]; omega) (by omega)]
            simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1
            omega
          · refine i3.trans ?_
            rw [hwY, List.getElem?_append_right (by omega)]
      · have hwY : (Record.tws Cat K r).word Y = (Record.tws Cat K r).word a := by
          rw [hw, hn, hb]; simp [WordNode.read, ha]
        have hb' : ¬ b < Y := by omega
        simp only [ha, hb', hb, lt_irrefl, and_false, and_self, true_and, ↓reduceDIte]
        have hj1 : j < Record.flen Cat K r a := by simpa only [Record.flen, hwY] using hj
        obtain ⟨i1, i2, i3⟩ := ih a ha (ha.trans hY) (partOcc Y 0 x) j hj1
        refine ⟨i1, ?_, ?_⟩
        · refine i2.trans ?_
          rw [occOf_partOcc hs0 x, blockLetter_subBlockAt (Record.tws Cat K r) (Record.occOf Cat K r x)
            (by simp only [Record.flen, hwY]; omega) hj1]
          simp
        · refine i3.trans ?_
          rw [hwY]
  | dual a =>
      simp only [convNode]
      by_cases ha : a < Y
      · have hwY : (Record.tws Cat K r).word Y = WordNode.dualWord ((Record.tws Cat K r).word a) := by
          rw [hw, hn]; simp [WordNode.read, ha]
        have hs0 : Record.slotOf Cat K r Y 0 = some (a, 0, true) := by
          unfold Record.slotOf; rw [hn]; rfl
        have ea := hfl a
        have eY := hfl Y
        have hla := len_rd (Cat := Cat) (K := K) (r := r) a (ha.trans hY)
        simp only [ha, ↓reduceDIte, hla]
        have hj1 : j < Record.flen Cat K r a := by
          simpa only [Record.flen, hwY, WordNode.dualWord, List.length_map, List.length_reverse] using hj
        obtain ⟨i1, i2, i3⟩ := ih a ha (ha.trans hY) (partOcc Y 0 x) (Record.flen Cat K r a - 1 - j) (by omega)
        refine ⟨i1, ?_, ?_⟩
        · refine i2.trans ?_
          rw [occOf_partOcc hs0 x, blockLetter_subBlockAt (Record.tws Cat K r) (Record.occOf Cat K r x)
            (by simp only [Record.flen, hwY, WordNode.dualWord, List.length_map, List.length_reverse]; omega)
            (by omega)]
          simp only [↓reduceIte, Nat.zero_add]
          congr 1
          omega
        · refine i3.trans ?_
          rw [hwY, WordNode.dualWord, List.getElem?_map, List.getElem?_reverse (by simpa only [Record.flen] using hj1)]
          simp only [Option.map_map]
          congr 1
      · have hwY : (Record.tws Cat K r).word Y = [] := by
          rw [hw, hn]; simp [WordNode.read, ha, WordNode.dualWord]
        simp only [Record.flen, hwY, List.length_nil] at hj
        omega

end SymPlGH.Paper.Decorations
