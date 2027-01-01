module

public import SymPlGH.Problem.Chronological.ChronologicalOriginalCutColours

/-!
# Surviving corner addresses in the checkerboard trace

The next core names exactly the old live corners outside the selected
retirement word. Their original addresses and face colours are preserved.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

namespace FieldedCheckerboardCutRead

variable {source : MapCode} {well : source.WellFormed} {step nextStep : FieldedCheckerboardStep}
  (C : FieldedCheckerboardCutRead source well step)
  (N : FieldedCheckerboardCutRead source well nextStep)

end FieldedCheckerboardCutRead

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev ChronologicalSurvivingCorners.Input := FieldedEvenEdgefulInput R
open ChronologicalSurvivingCorners
abbrev ChronologicalSurvivingCorners.source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
