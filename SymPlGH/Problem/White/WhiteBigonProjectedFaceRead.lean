module

public import SymPlGH.Problem.Projected.ProjectedHostInverseFace
public import SymPlGH.Problem.Numbered.NumberedWhiteBigonFaceOrbit
public import SymPlGH.Problem.White.WhiteBigonMixedHostRecipe
public import SymPlGH.Problem.White.WhiteBigonProjectedArchiveAppend
/-!
# Read the numbered face of the complete projected white host

The visible Q is followed by the paid layer containing P.
Every original operand contributes its whole sequence of live
flags at its measured position, even when it has unary layers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured SymPlGH.TwoSorted

/-- The order of the original live names in the placed expression. -/
def projectedHostMarks (tree : ProjectedHostTree) : List LiveHostProjectorMark :=
  (projectedHostCornerOccurrences tree).map Prod.fst

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private abbrev Input (R : ResiduePalette P) := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
