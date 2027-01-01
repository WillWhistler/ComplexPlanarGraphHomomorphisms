module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardChronologicalEdit
public import SymPlGH.Source.Numeric.NumericCheckerboardBigonUpdate

/-!
# Read the numbered successor of a selected bigon

Either physical bigon tag uses the same dual cut. The successor
has a live rooted map with the retained original addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.FieldedCheckerboardCutRead

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Algorithm.Pfaffian

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  (C : FieldedCheckerboardCutRead source well step)

/-- A step with physical tag one or three is a bigon step. -/
theorem bigon_kind (tag : C.physicalTag = 1 ∨ C.physicalTag = 3) : C.kind = 1 := by
  change checkerboardPhysicalMoveKind C.kind (C.colour.faceColour C.dart) = 1 ∨
    checkerboardPhysicalMoveKind C.kind (C.colour.faceColour C.dart) = 3 at tag
  generalize C.kind = k at tag ⊢
  generalize C.colour.faceColour C.dart = b at tag
  fin_cases k <;> cases b <;> simp_all [checkerboardPhysicalMoveKind]

/-- The dual cut is read at the old printed flag and root. -/
def bigonCut (tag : C.physicalTag = 1 ∨ C.physicalTag = 3) :
    (C.current.componentPermutationSystem C.plane.1).faceDual.DegreeTwoCut :=
  C.colour.bigonCut (C.bigon_kind tag ▸ C.eligible)

/-- At a bigon step, the numbered successor recorded in the step is the list of original indices of
    the cut read through the current numbering, together with the move rows of the numbered bigon
    after the cut and the number of its new root. -/
theorem bigon_successor (tag : C.physicalTag = 1 ∨ C.physicalTag = 3) :
    let M := C.bigonCut tag
    step.2.2.1 = (M.originalIndices.map (fun i => step.1.1.1.1[i]?.getD 0),
      (M.numberedBigonAfter.checkerboardMoveRows,(M.number M.afterRoot).val)) := by
  intro M
  have after := M.numericBigonUpdate_correct
  rw [numericBigonUpdateProgram_run,numericDegreeTwoUpdateProgram_run] at after
  change numericCheckerboardLocalCut C.current.checkerboardMoveRows C.root.val (1,C.dart.val) = _ at after
  rw [C.advance,C.bigon_kind tag]
  change (let cut := numericCheckerboardLocalCut step.1.1.1.2.1 step.1.1.1.2.2 (1,C.dart.val)
    (cut.1.map (fun i => step.1.1.1.1[i]?.getD 0),cut.2)) = _
  rw [C.rows,← C.rootRead,after]

/-- A bigon step has a successor flag. -/
theorem bigon_has_successor_flag (tag : C.physicalTag = 1 ∨ C.physicalTag = 3) :
    0 < step.2.2.1.2.1.1.length := by
  let M := C.bigonCut tag
  rw [C.bigon_successor tag]
  change 0 < (numericSuccessorTable M.numberedBigonAfter.rotation).length
  rw [numericSuccessorTable_length]
  exact Nat.zero_lt_of_lt (M.number M.afterRoot).isLt

end SymPlGH.Record.FieldedCheckerboardCutRead
