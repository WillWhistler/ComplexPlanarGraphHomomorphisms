module

public import SymPlGH.Problem.BlackFace.BlackFacePublicSitePermutation
public import SymPlGH.Problem.Fielded.FieldedCheckerboardMove
public import SymPlGH.Problem.BlackFace.BlackFaceNativeWireNames
public import SymPlGH.Problem.BlackFace.BlackFaceExteriorLocalAddresses
public import SymPlGH.Source.Checkerboard.CheckerboardCornerTurns
public import SymPlGH.Source.Permutation.PermutationSelectedCyclicRow
public import SymPlGH.Source.Permutation.PermutationFirstReturnExistence

/-!
# The direction of the original root word

A physical root edge runs around a vertex through its black
corners. The exterior site's socket list reads the inverse
rotation, so its next black corner is the inverse root turn.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.TwoSorted Equiv Equiv.Perm

attribute [local irreducible] publicBoundaryDiscMap publicSiteDartRow

variable (input : PlaneInput)

private abbrev old := publicBlockFaceMap input

end SymPlGH.Record
