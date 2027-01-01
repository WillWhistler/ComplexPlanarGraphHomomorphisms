module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardChronologicalEdit
public import SymPlGH.Problem.White.WhiteBigonContactClockProgram
public import SymPlGH.Problem.White.WhiteBigonOriginalHostClockProgram
public import SymPlGH.Problem.White.WhiteBigonSignedOriginalRim

/-!
# The original gate at the counted white-bigon clock

The recorded branch, the two original gate tracks, and both
original host rows use the selected old frame of the same tick.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Set
open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted SymPlGH.Algorithm.Pfaffian

/-- The measured gate of one selected white-bigon step, with its
count and original incidence available to the layout. -/
structure CountedWhiteBigonGateSnapshot
    {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
    (C : FieldedCheckerboardCutRead source well step)
    (D : PlaneDrawing (source.checkerboardTrackGraph well)) (clock : ℕ) where
  tag : C.physicalTag = 3
  gate : NumberedWhiteBigonGateRim C.colour well step.1.1 C.origin D C.dart
  positive : PlaneOrientation.planeSign gate.chart = 1
  historyLength : step.1.1.2.length = clock
  mate : ∀ a, C.origin (C.current.pairing a) = source.pairing (C.origin a)
  forestsApart : Disjoint (source.checkerboardPrimalEdges step.1.1.2) (source.checkerboardDualEdges step.1.1.2)

namespace CountedWhiteBigonGateSnapshot

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  {C : FieldedCheckerboardCutRead source well step}
  {D : PlaneDrawing (source.checkerboardTrackGraph well)} {clock : ℕ}
  (W : CountedWhiteBigonGateSnapshot C D clock)

include W

/-- The exact white move of the recorded gate. -/
theorem move : (C.current.componentPermutationSystem C.plane.1).BigonMove C.root C.dart :=
  (C.white_bigon_branch W.tag).1.1

/-- A counted white-bigon step selects the dart and origin of the bigon. -/
theorem selected : step.2.1 = some (3,C.dart.val,(C.origin C.dart).val) :=
  (C.white_bigon_branch W.tag).2.2.1

/-- A counted white-bigon step advances the schedule at the dart. -/
theorem next : step.2.2 = numericCheckerboardScheduleAdvance step.1.1 (1,C.dart.val) :=
  (C.white_bigon_branch W.tag).2.2.2

end CountedWhiteBigonGateSnapshot

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev Input_countedWhiteBigonGateSnapshot := FieldedEvenEdgefulInput R
abbrev ProblemCountedWhiteBigonGateSnapshot.source (x : Input_countedWhiteBigonGateSnapshot R) := publicBlockFaceMap x.val.val.graph
open ProblemCountedWhiteBigonGateSnapshot
private abbrev trace (x : Input_countedWhiteBigonGateSnapshot R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] fieldedEvenCheckerboardTraceProgram fieldedEvenCheckerboardSchedulePrefix

end SymPlGH.Record
