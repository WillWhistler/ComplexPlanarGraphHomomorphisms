module

public import SymPlGH.Problem.Chronological.ChronologicalDegreeTwoNoDetach
public import SymPlGH.Problem.Degree.DegreeTwoMeasuredWordTransfer

/-!
# The measured host word at an arbitrary Route S clock

The selected host interval is cut in the existing word table. Both
cuts extend its trace, so the next live state keeps every earlier
address and charges those cuts against the same constructor count.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted
open PlanarHom PlanarHom.MultiGraph Kasteleyn PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev printed (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] fieldedEvenCheckerboardTraceProgram
  degreeTwoStepMeasuredHostReplayProgram degreeTwoStepAnchorProgram degreeTwoStepFollowingHostProgram

end SymPlGH.Record
