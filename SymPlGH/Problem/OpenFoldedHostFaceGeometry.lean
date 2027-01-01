module

public import SymPlGH.Problem.BoundHostFirstReturn
public import SymPlGH.Problem.Fielded.FieldedDegreeTwoHostControls
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoReturns
public import SymPlGH.Source.Permutation.PermutationEraseFirstReturn
public import SymPlGH.Problem.Chronological.ChronologicalFoldedWhiteLeaf
public import SymPlGH.Source.Permutation.PermutationFirstReturnWord
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRotation

/-!
# First return on the original face of a folded white leaf

The positive face crosses the entry and tip before reaching
the retained exit. Its original return skips just that pair.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Source.PermutationSystem Equiv.Perm

variable {m : ℕ} {S : PermutationSystem (Fin m)} (M : S.LeafCut)
private abbrev face := S.left * S.right

end SymPlGH.Record
