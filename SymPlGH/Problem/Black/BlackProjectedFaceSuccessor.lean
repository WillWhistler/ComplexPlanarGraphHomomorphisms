module

public import SymPlGH.Problem.Projected.ProjectedLiveRetainedFaces
public import SymPlGH.Problem.BlackBigon.BlackBigonHostFaceSuccessor
public import SymPlGH.Problem.BlackLeaf.BlackLeafHostFaceSuccessor

/-!
# Successor projected faces of the two black retirements

The removed black face comprises its two actual erased darts.
Each remaining black base survives at the same original name,
and its entire successor face uses the old forward turn.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Source.Permutation SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted Equiv.Perm

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
