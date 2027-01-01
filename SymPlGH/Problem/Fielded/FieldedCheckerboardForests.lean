module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardSchedule
public import SymPlGH.Source.Numeric.NumericCheckerboardForestDisjoint

/-!
# Original edge forests of the marked checkerboard schedule

The row crosswalk and the edit records refer to the same input
occurrences. Each prefix reads its current orbits through the
recorded original vertex and face forests.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

/-- Run the marked schedule for a prefix of its clock. -/
def fieldedEvenCheckerboardSchedulePrefix (input : FieldedEvenEdgefulInput R) (clock : List Unit) :
    NumericCheckerboardScheduleState :=
  let map := publicBlockFaceMap input.val.val.graph
  let seeded := ((fieldedEvenCheckerboardSeedProgram R).run input).val
  stateAfter numericCheckerboardScheduleTickProgram.run
    (numericCheckerboardScheduleInitial map.checkerboardMoveRows seeded.seed.val.val) clock

/-- Each schedule prefix records the history of the moves. -/
theorem fieldedEvenCheckerboardSchedulePrefix_history (input : FieldedEvenEdgefulInput R)
    (plane : (publicBlockFaceMap input.val.val.graph).IsPlane) (clock : List Unit) :
    let map := publicBlockFaceMap input.val.val.graph
    let after := fieldedEvenCheckerboardSchedulePrefix R input clock
    after.1.1.length = after.1.2.1.1.length ∧
      (after.1.1 ++ numericCheckerboardRecordedDarts after.2).Perm (List.range map.dartCount) ∧
      ∀ edit ∈ after.2, edit.2.1 ⊆ edit.1.2 ∧ edit.2.2 ⊆ edit.1.2 ∧
        ∃ a b : ℕ, edit.1.2 = [a, b,
          (numericSuccessorTable map.pairing)[a]?.getD 0,
          (numericSuccessorTable map.pairing)[b]?.getD 0] := by
  let map := publicBlockFaceMap input.val.val.graph
  let seeded := ((fieldedEvenCheckerboardSeedProgram R).run input).val
  let colour := publicBlockCheckerboardColouring input.val.val.graph plane.1 seeded.success
  obtain ⟨aligned, partition, paired⟩ := map.numericCheckerboardSchedulePrefix_history plane colour seeded.seed.val clock
  have names := map.numericCheckerboardSchedulePrefix_recordEdges plane colour seeded.seed.val clock
  exact ⟨aligned, partition, fun edit listed => ⟨(names edit listed).1, (names edit listed).2, paired edit listed⟩⟩

/-- Each schedule prefix records the edge forests of the original map. -/
theorem fieldedEvenCheckerboardSchedulePrefix_forests (input : FieldedEvenEdgefulInput R)
    (plane : (publicBlockFaceMap input.val.val.graph).IsPlane) (used remaining : List Unit)
    (split : List.replicate (publicBlockFaceMap input.val.val.graph).dartCount () = used ++ remaining) :
    let map := publicBlockFaceMap input.val.val.graph
    let after := fieldedEvenCheckerboardSchedulePrefix R input used
    map.CheckerboardForestState plane.1 after ∧
      Disjoint (map.checkerboardPrimalEdges after.2) (map.checkerboardDualEdges after.2) := by
  let map := publicBlockFaceMap input.val.val.graph
  let seeded := ((fieldedEvenCheckerboardSeedProgram R).run input).val
  let colour := publicBlockCheckerboardColouring input.val.val.graph plane.1 seeded.success
  exact ⟨map.numericCheckerboardSchedulePrefix_forests plane colour seeded.seed.val used,
    map.numericCheckerboardSchedulePrefix_forests_disjoint plane colour seeded.seed.val used remaining split⟩

end SymPlGH.Record
