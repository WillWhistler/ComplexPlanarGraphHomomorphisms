module

public import SymPlGH.Problem.Chronological.ChronologicalDegreeTwoRootReplay
public import SymPlGH.Problem.Fielded.FieldedDegreeTwoPhysicalFan

/-!
# Read the degree-two COPY fan from the current decorated root

The marked root is on the unique contour containing the original
host control. Projecting away white flags gives the whole ordered
physical fan, including each retained field decoder.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  degreeTwoStepAnchorProgram

end SymPlGH.Record
