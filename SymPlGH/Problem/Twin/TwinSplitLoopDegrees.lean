module

public import SymPlGH.Problem.Twin.TwinSplitPathSum

/-!
# Loop degrees in a twin moment package

An even position has two non-loop incident factors: the external edge
and one path edge at the first position, or two path edges internally.
The final odd position has one such factor, including when the package
has only that position. The remaining even contribution is supplied by
loops of the original interaction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open Classical

/-- Number of original-matrix loops inserted at a path position. -/
def TwinMomentPackage.loopCountAt (package : TwinMomentPackage)
    (position : Fin (package.evenDegrees.length + 1)) : ℕ :=
  if position.val < package.evenDegrees.length then
    (package.degreeAt position - 2) / 2
  else
    (package.degreeAt position - 1) / 2

end SymPlGH.GHStatement
