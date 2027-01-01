module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardForests
public import SymPlGH.Source.Checkerboard.CheckerboardTrackSeparation

/-!
# Original track incidences of the marked schedule

A live prefix retains a rooted coloured map on its printed tables.
Its original addresses give the physical chart placement and the
two forest components at each pair of original edge ends and sides.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

/-- At a nonempty prefix, the checkerboard colour, original-dart
injection, forest quotient, and geometric track addresses all read
the same marked input. The terminal state has no chart spokes. -/
theorem fieldedEvenCheckerboardSchedulePrefix_tracks (input : FieldedEvenEdgefulInput R)
    (plane : (publicBlockFaceMap input.val.val.graph).IsPlane) (used remaining : List Unit)
    (split : List.replicate (publicBlockFaceMap input.val.val.graph).dartCount () = used ++ remaining) :
    let map := publicBlockFaceMap input.val.val.graph
    let after := fieldedEvenCheckerboardSchedulePrefix R input used
    (after.1.2.1.1 = [] ∧ after.1.2.2 = 0) ∨
      ∃ (current : MapCode) (currentPlane : current.IsPlane) (root : Fin current.dartCount)
        (colour : (current.componentPermutationSystem currentPlane.1).CheckerboardColouring)
        (origin : Fin current.dartCount → Fin map.dartCount),
        after.1.2.1 = current.checkerboardMoveRows ∧ root.val = after.1.2.2 ∧
        map.CheckerboardForestRead plane.1 after current currentPlane.1 origin ∧
        (∀ d, origin (current.pairing d) = map.pairing (origin d)) ∧ Function.Injective origin ∧
        Disjoint (map.checkerboardPrimalEdges after.2) (map.checkerboardDualEdges after.2) ∧
        Disjoint (checkerboardActiveOriginalEdges plane.1 origin)
          (map.checkerboardPrimalEdges after.2 ∪ map.checkerboardDualEdges after.2) ∧
        Disjoint (checkerboardChartTracks origin colour) (map.checkerboardForestTracks plane.1 after.2) := by
  let map := publicBlockFaceMap input.val.val.graph
  let seeded := ((fieldedEvenCheckerboardSeedProgram R).run input).val
  let sourceColour := publicBlockCheckerboardColouring input.val.val.graph plane.1 seeded.success
  let after := fieldedEvenCheckerboardSchedulePrefix R input used
  obtain ⟨⟨current,rows,continuation⟩,pair⟩ :=
    map.numericCheckerboardSchedulePrefix_continuation plane sourceColour seeded.seed.val used
  change after.1.2.1 = current.checkerboardMoveRows at rows
  change current.CheckerboardContinuation after.1.2.2 at continuation
  change NumericCheckerboardOriginalPairing (numericSuccessorTable map.pairing) after at pair
  rcases continuation with ⟨noDarts,zero⟩ | ⟨currentPlane,root,rootRead,⟨colour⟩⟩
  · left
    refine ⟨List.length_eq_zero_iff.mp ?_,zero⟩
    rw [rows,numericSuccessorTable_length,noDarts]
  · right
    obtain ⟨⟨other,_,otherRows,origin,read⟩,separate⟩ :=
      fieldedEvenCheckerboardSchedulePrefix_forests R input plane used remaining split
    change after.1.2.1 = other.checkerboardMoveRows at otherRows
    have same := checkerboardMoveRows_injective (otherRows.symm.trans rows)
    subst other
    obtain ⟨length,partition,records⟩ := fieldedEvenCheckerboardSchedulePrefix_history R input plane used
    change after.1.1.length = after.1.2.1.1.length at length
    rw [rows,numericSuccessorTable_length] at length
    have mate := map.checkerboardForest_mate_read after current origin read.address rows pair
    have apart := read.active_edges_disjoint mate length partition
      (fun entry listed => ⟨(records entry listed).1,(records entry listed).2.1⟩)
    exact ⟨current,currentPlane,root,colour,origin,rows,rootRead,read,mate,
      read.origin_injective length partition,separate,apart,checkerboardChartTracks_disjoint_forest colour apart⟩

end SymPlGH.Record
