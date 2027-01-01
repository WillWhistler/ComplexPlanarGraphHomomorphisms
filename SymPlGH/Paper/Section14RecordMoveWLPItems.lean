module

public import SymPlGH.Paper.Section14RecordMoveWLPTrees

/-!
# The items of a tree of a record and its legs (Lemma 14.23)

The items of a tree of a record in contour order (`RTree.ritems`) read, letter by letter, the legs of the tree of the
diagram that it stands for, when its readout leaves fit their strings (`RTree.readingLegs_ritems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem names_append (nm : Naming) (key side a b c : ℕ) :
    names nm key side a b ++ names nm key side (a + b) c = names nm key side a (b + c) := by
  simp only [names, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => by simp [Nat.add_assoc]

/-- **The legs of the tree of a readout leaf** are the names of its letters, when its absorbed strings fit. -/
theorem readoutC_legs (nm : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (start len : ℕ), Fits Xs len →
      (readoutC nm key k Xs start len).legs = names nm key readSide start len
  | [], start, len, _ => by simp [readoutC, CTree.legs]
  | X :: Xs, start, len, h => by
    obtain ⟨h₁, h₂⟩ := h
    simp only [readoutC, CTree.legs, readoutC_legs nm key k Xs _ _ h₂]
    rw [← List.append_assoc, names_append,
      show start + (len - X.length) = start + (X.length + (len - 2 * X.length)) by omega, names_append]
    congr 1
    omega

theorem readingLegs_app (ws : WordProgram) (nm : Naming) (a b : List RItem) :
    readingLegs ws nm (a ++ b) = readingLegs ws nm a ++ readingLegs ws nm b := by
  simp [readingLegs]

mutual
/-- **The items of a tree read its legs.** -/
theorem RTree.readingLegs_ritems (ws : WordProgram) (nm : Naming) :
    ∀ t : RTree, t.ReadoutsFit ws → readingLegs ws nm t.ritems = (t.toCTree ws nm).legs
  | .equality cs, h => by
    simp only [RTree.ritems, RTree.toCTree, CTree.legs]
    exact RForest.readingLegs_ritems ws nm cs h
  | .crossing key p inv c, h => by
    simp only [RTree.ritems, RTree.toCTree, CTree.legs]
    rw [show (⟨key, some false, p⟩ : RItem) :: (c.ritems ++ [⟨key, some true, p⟩]) =
      [⟨key, some false, p⟩] ++ c.ritems ++ [⟨key, some true, p⟩] by simp,
      readingLegs_app, readingLegs_app, RTree.readingLegs_ritems ws nm c h]
    simp [readingLegs, RItem.legs, RItem.sideCode, nearSide, farSide, length_crossWord]
  | .readout key k p d, h => by
    simp only [RTree.ritems, RTree.toCTree]
    rw [readoutC_legs nm key k _ 0 _ h]
    simp [readingLegs, RItem.legs, RItem.sideCode]
  | .corner _, _ => by simp [RTree.ritems, RTree.toCTree, CTree.legs, readingLegs]

/-- The items of a forest read its legs. -/
theorem RForest.readingLegs_ritems (ws : WordProgram) (nm : Naming) :
    ∀ cs : RForest, RTree.ReadoutsFit.RForest.ReadoutsFit ws cs →
      readingLegs ws nm cs.ritems = (cs.toCForest ws nm).legs
  | .nil, _ => by simp [RForest.ritems, RForest.toCForest, CForest.legs, readingLegs]
  | .cons t rest, h => by
    simp only [RForest.ritems, RForest.toCForest, CForest.legs]
    rw [readingLegs_app, RTree.readingLegs_ritems ws nm t h.1, RForest.readingLegs_ritems ws nm rest h.2]
end

end SymPlGH.Paper.Section14Record
