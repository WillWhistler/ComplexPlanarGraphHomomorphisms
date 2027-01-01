module

public import SymPlGH.Paper.Witnesses.PinnedAssemblySortedFP

/-!
# Pinned one-face evaluation of a block from its sheet

Theorem 4.1 with pins, as an algorithm. Pinned one-face
evaluation of a block in normal form follows from pinned one-face evaluation
of its zero sheet, for an ordinary block (`ordinary_block_pinned_evaluation`)
and for a sorted block with shores (`sorted_block_pinned_evaluation`).
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

/-- **Pinned one-face evaluation of an ordinary block from its zero sheet.** -/
theorem ordinary_block_pinned_evaluation : OrdinaryBlockPinnedEvaluation :=
  ordinaryBlockPinnedEvaluation_of_ising pinned_ising_one_face

/-- **Pinned evaluation with shores of a sorted block from its zero sheet.** -/
theorem sorted_block_pinned_evaluation : SortedBlockPinnedEvaluation :=
  sortedBlockPinnedEvaluation_of_ising pinned_ising_one_face_shores

end SymPlGH.Paper.Witnesses
