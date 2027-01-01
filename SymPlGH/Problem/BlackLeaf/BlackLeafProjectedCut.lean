module

public import SymPlGH.Problem.BlackBigon.BlackBigonNumberedProjectedCut
public import SymPlGH.Problem.BlackLeaf.BlackLeafBoundClock
public import SymPlGH.Problem.BlackBigon.BlackBigonArchivedArcs
/-!
# The two original controls on a projected black leaf

The same projected arc reader applies to a retiring petal.
Its two controls are the original tip and the original black base.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted SymPlGH.Complexity.Structured

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
