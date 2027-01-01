module

public import SymPlGH.Problem.Fielded.FieldedDegreeTwoOfficialFan
public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoRimSeam
public import SymPlGH.Source.Numeric.NumericDegreeTwoOppositeOrientation
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoHostCharts

/-!
# The official successor in the orientation of the selected black corner

The printed reduction can name either central flag. The physical
splice uses the black one. Their dense successor and its original
dart crosswalk agree entry by entry.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev FieldedDegreeTwoBlackSuccessor.old (input : FieldedEvenEdgefulInput R) (clock : List Unit) :=
  fieldedEvenCheckerboardSchedulePrefix R input clock
open FieldedDegreeTwoBlackSuccessor

attribute [local irreducible] fieldedEvenCheckerboardStepProgram

/-- The normalized black choice has the actual step's same numeric
successor, including the chosen root and dense-to-original names. -/
theorem fieldedEvenCheckerboardStepProgram_degreeTwoBlackSuccessor
    (input : FieldedEvenEdgefulInput R) (used : List Unit)
    (fits : used.length ≤ (publicBlockFaceMap input.val.val.graph).dartCount)
    {current : MapCode} (plane : current.IsPlane)
    (colour : (current.componentPermutationSystem plane.1).CheckerboardColouring)
    (rows : (old R input used).1.2.1 = current.checkerboardMoveRows)
    (root dart : Fin current.dartCount) (rootRead : (old R input used).1.2.2 = root.val)
    (picked : numericCheckerboardMoveSelectorProgram.run (old R input used).1.2 = some (0,dart.val)) :
    let z := if colour.faceColour dart then dart else current.rotation dart
    let step := (fieldedEvenCheckerboardStepProgram R).run (input,used)
    let S := current.componentPermutationSystem plane.1
    ∃ eligible : S.DegreeTwoMove root z,
      let cut : S.DegreeTwoCut := ⟨root,z,colour,eligible⟩
      step.2.2.1 = (cut.originalIndices.map (fun i => (old R input used).1.1[i]?.getD 0),
        (cut.numberedAfter.checkerboardMoveRows,(cut.number cut.afterRoot).val)) := by
  let S := current.componentPermutationSystem plane.1
  let z := if colour.faceColour dart then dart else current.rotation dart
  let state := old R input used
  have chooseFromRows : numericCheckerboardMoveSelectorProgram.run (current.checkerboardMoveRows,root.val) =
      some (0,dart.val) := by
    rw [← rows,← rootRead]
    exact picked
  obtain ⟨_,move⟩ := current.numericCheckerboardMoveSelector_some plane.1 root chooseFromRows
  have legal : S.DegreeTwoMove root z := by
    change S.DegreeTwoMove root dart at move
    by_cases black : colour.faceColour dart = true
    · simpa only [z,ite_eq_left black] using move
    · simpa only [z,ite_eq_right black] using (degreeTwoMove_rotation move)
  let cut : S.DegreeTwoCut := ⟨root,z,colour,legal⟩
  have same : numericDegreeTwoUpdate current.checkerboardMoveRows z.val root.val =
      numericDegreeTwoUpdate current.checkerboardMoveRows dart.val root.val := by
    by_cases black : colour.faceColour dart = true
    · simp only [z,ite_eq_left black]
    · rw [show z = current.rotation dart from ite_eq_right black]
      have rotationRead : current.checkerboardMoveRows.1[dart.val]?.getD 0 = (current.rotation dart).val :=
        numericSuccessorTable_getD current.rotation dart
      rw [← rotationRead]
      apply numericDegreeTwoUpdate_flip
      · change current.checkerboardMoveRows.1[current.checkerboardMoveRows.1[dart.val]?.getD 0]?.getD 0 = dart.val
        rw [rotationRead]
        exact (numericSuccessorTable_getD current.rotation (current.rotation dart)).trans
          (congrArg Fin.val (show current.rotation (current.rotation dart) = dart from move.1.second_to_first))
      · change current.checkerboardMoveRows.2[dart.val]?.getD 0 ≠
          current.checkerboardMoveRows.2[current.checkerboardMoveRows.1[dart.val]?.getD 0]?.getD 0
        rw [rotationRead]
        simp only [numericSuccessorTable_getD]
        intro equal
        exact move.1.distinct ((current.pairingPermutation plane.1).injective (Fin.ext equal))
  have exactCut := cut.numericDegreeTwoUpdate_correct
  rw [numericDegreeTwoUpdateProgram_run] at exactCut
  change numericDegreeTwoUpdate current.checkerboardMoveRows z.val root.val = _ at exactCut
  have advance : old R input (used ++ [()]) = numericCheckerboardScheduleAdvance state (0,dart.val) := by
    unfold old fieldedEvenCheckerboardSchedulePrefix
    rw [stateAfter_append]
    change numericCheckerboardScheduleTickProgram.run (state,()) = _
    rw [numericCheckerboardScheduleTickProgram_run,picked]
  have exactState : numericCheckerboardLocalCut state.1.2.1 state.1.2.2 (0,dart.val) =
      (cut.originalIndices,(cut.numberedAfter.checkerboardMoveRows,(cut.number cut.afterRoot).val)) := by
    rw [show state.1.2.1 = _ from rows,show state.1.2.2 = _ from rootRead]
    rw [numericCheckerboardLocalCut,ite_eq_right (show (0 : Fin 3) ≠ 1 by decide),← same]
    exact exactCut
  refine ⟨legal,?_⟩
  rw [fieldedEvenCheckerboardStepProgram_exact R input used fits,show
    fieldedEvenCheckerboardSchedulePrefix R input (used ++ [()]) = _ from advance]
  change (let data := numericCheckerboardLocalCut state.1.2.1 state.1.2.2 (0,dart.val)
    (data.1.map (fun i => state.1.1[i]?.getD 0),data.2)) = _
  rw [exactState]

end SymPlGH.Record
