module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardChronologicalCut
public import SymPlGH.Problem.Checkerboard.CheckerboardBigonPrimalRim
public import SymPlGH.Problem.Directed.DirectedCycleJordan
public import SymPlGH.Problem.CycleFromTwoPaths
public import SymPlGH.Problem.Checkerboard.CheckerboardWhiteCutExact
public import SymPlGH.Problem.Measured.MeasuredJordanArcPath
public import SymPlGH.Problem.White.WhiteBigonNumberedGateRim
public import SymPlGH.Problem.ProperDiskArcSides
public import SymPlGH.Problem.Arc.ArcSweepFaceAccess
public import SymPlGH.Problem.Checkerboard.CheckerboardWhiteBigonCutCells
public import SymPlGH.Problem.OrientedCycleDisk
public import SymPlGH.Problem.Swept.SweptRimToRimBasedCap
public import SymPlGH.Problem.Swept.SweptWindowContactPreparation
public import SymPlGH.Problem.Ordered.OrderedEdgeCuts
public import Mathlib.Data.Finset.Sort
public import SymPlGH.Problem.Swept.SweptSubdivisionIncidences
public import SymPlGH.Problem.AlignedMapMeasuredCuts
public import SymPlGH.Source.Numeric.NumericSweptContactInsert
public import SymPlGH.Source.Map.MapSweptContactInsert
public import SymPlGH.Source.Numeric.NumericCheckerboardMoveContinuation
public import SymPlGH.Problem.Numbered.NumberedWhiteBigonHostSplice

/-!
# Issue a selected white-bigon contact at its original clock

The original trace row selects the white disk and its named
added host track. A cleared one-ribbon cap keeps both old
marks. The measured crossing supplies exactly one insertion
request in the current numbered old-wire map.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.FieldedCheckerboardCutRead

open SymPlGH.Source SymPlGH.Source.MapCode
open Permutation PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set unitInterval
open SymPlGH.Bridge.RotationWheel

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  (C : FieldedCheckerboardCutRead source well step)

/-- The original printed selection and its next state use the
same white move at the same dense and original dart addresses. -/
theorem white_bigon_branch (tag : C.physicalTag = 3) :
    ((C.current.componentPermutationSystem C.plane.1).BigonMove C.root C.dart ∧
      C.colour.faceColour C.dart = false) ∧
    C.kind = 1 ∧ step.2.1 = some (3,C.dart.val,(C.origin C.dart).val) ∧
    step.2.2 = numericCheckerboardScheduleAdvance step.1.1 (1,C.dart.val) := by
  have branch := C.physical
  rw [tag] at branch
  have kind : C.kind = 1 := by
    change checkerboardPhysicalMoveKind C.kind (C.colour.faceColour C.dart) = 3 at tag
    generalize C.kind = k at tag ⊢
    generalize C.colour.faceColour C.dart = bit at tag
    fin_cases k <;> cases bit <;> simp_all [checkerboardPhysicalMoveKind]
  refine ⟨by simpa [PermutationSystem.PhysicalMoveAt] using branch,kind,?_,?_⟩
  · exact (congrArg (fun t : Fin 5 => some (t,C.dart.val,(C.origin C.dart).val)) tag ▸ C.selected)
  · exact kind ▸ C.advance

end SymPlGH.Record.FieldedCheckerboardCutRead
