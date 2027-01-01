module

public import SymPlGH.Problem.White.WhiteBigonProjectedFaceRoster
public import SymPlGH.Problem.BoundHostFirstReturn
public import SymPlGH.Problem.BoundHostContourSplice
public import SymPlGH.Problem.OpenFoldedHostFaceGeometry

/-!
# Read the successor projected face at an open folded petal

The entry and tip leave the inverse contour. The surviving exit
becomes the base of the new row, while the other live rows keep
their old bases.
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
