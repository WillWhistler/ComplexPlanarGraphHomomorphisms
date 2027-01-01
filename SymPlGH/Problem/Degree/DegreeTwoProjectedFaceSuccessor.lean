module

public import SymPlGH.Problem.White.WhiteBigonProjectedFaceRoster
public import SymPlGH.Problem.BoundHostFirstReturn
public import SymPlGH.Problem.BoundHostContourSplice
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoReturns
public import SymPlGH.Source.Permutation.PermutationEraseFirstReturn
public import SymPlGH.Problem.Fielded.FieldedDegreeTwoHostControls

/-!
# The projected successor face of the numbered degree-two cut

The selected row keeps the surviving original marks in their
cyclic order. Its following host flag becomes the based exit.
The typed first-return relation preserves every other black row.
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
