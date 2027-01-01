module

public import SymPlGH.Problem.Chronological.ChronologicalDegreeTwoRootFan

/-!
# The physical strip fan on the selected decorated COPY contour

The same original mark cuts the live COPY row and its physical
visit row. The latter keeps decoder ports and black corner flags
in one order, with distinct namespaces for the two kinds.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  degreeTwoStepCornerProgram degreeTwoStepAnchorProgram degreeTwoStepContourProgram
  physicalVisitsOfRootContourProgram

end SymPlGH.Record
