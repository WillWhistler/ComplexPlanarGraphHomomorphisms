module

public import SymPlGH.Paper.Section14RecordMoveM2Op

/-!
# Pieces and items of an interval (Lemma 14.8)

A tree has one piece of its contour for each item of its readings (`RTree.length_pieces`), so an interval without a
piece has no item (`intervalItems_nil_of_pieces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

mutual
theorem RTree.length_pieces : ∀ t : RTree, t.pieces.length = t.ritems.length
  | .equality cs => RForest.length_pieces cs
  | .crossing _ _ _ c => by simp [RTree.pieces, RTree.ritems, RTree.length_pieces c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.length_pieces : ∀ cs : RForest, cs.pieces.length = cs.ritems.length
  | .nil => rfl
  | .cons t rest => by simp [RForest.pieces, RForest.ritems, RTree.length_pieces t, RForest.length_pieces rest]
end

/-- **An interval without a piece has no item.** -/
theorem intervalItems_nil_of_pieces {fs : List (Bool × RTree)} (h : intervalPieces fs = []) :
    intervalItems fs = [] := by
  apply List.eq_nil_of_length_eq_zero
  have : (intervalPieces fs).length = (intervalItems fs).length := by
    simp only [intervalPieces, intervalItems, List.length_flatMap, RTree.length_pieces]
  rw [← this, h]; rfl

end SymPlGH.Paper.Section14Record
