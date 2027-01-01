module

public import SymPlGH.Source.Numeric.NumericCheckerboardSourceForests
public import SymPlGH.Source.Checkerboard.CheckerboardMoveContourRead

/-!
# Forest preservation along one printed checkerboard step

The local cut determines a typed survivor map. Reindex its two
forest relations by the exact printed crosswalk. The record appends
precisely the original edge names used by these two relations.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm SymPlGH.Algorithm.Pfaffian

variable (source : MapCode) (well : source.WellFormed)

/-- The printed rows represent an active map with both forest reads. -/
def CheckerboardForestState (state : NumericCheckerboardScheduleState) : Prop :=
  ∃ (current : MapCode) (valid : current.WellFormed), state.1.2.1 = current.checkerboardMoveRows ∧
    ∃ origin, source.CheckerboardForestRead well state current valid origin

private theorem list_fin_read (row : List ℕ) (i : Fin row.length) : row[i.val]?.getD 0 = row.get i := by
  rw [List.getElem?_eq_getElem i.isLt]
  rfl

private theorem finish_forest_cut {E : Type*} (state : NumericCheckerboardScheduleState) (address : NumericCheckerboardMoveAddress)
    (current : MapCode) (origin : Fin current.dartCount → Fin source.dartCount)
    (oldReads : ∀ d, (origin d).val = state.1.1[d.val]?.getD 0)
    (next : MapCode) (valid : next.WellFormed) (after : PermutationSystem E)
    (reindex : after.Isomorphism (next.componentPermutationSystem valid)) (retained : E ↪ Fin current.dartCount)
    (row : List ℕ) (count : row.length = next.dartCount) (root : ℕ)
    (exactCut : numericCheckerboardLocalCut state.1.2.1 state.1.2.2 address = (row,(next.checkerboardMoveRows,root)))
    (exactDart : ∀ i : Fin next.dartCount, (retained (reindex.pointEquiv.symm i)).val = row[i.val]?.getD 0)
    (primal : source.CheckerboardOrbitForest (source.rotationPermutation well) after.left
      (origin ∘ retained) (source.checkerboardPrimalEdges (numericCheckerboardScheduleAdvance state address).2))
    (dual : source.CheckerboardOrbitForest (source.rotationPermutation well * source.pairingPermutation well)
      (after.left * after.right) (origin ∘ retained) (source.checkerboardDualEdges (numericCheckerboardScheduleAdvance state address).2))
    (contours : CheckerboardContourRead well after (origin ∘ retained)
      (source.checkerboardPrimalEdges (numericCheckerboardScheduleAdvance state address).2)
      (source.checkerboardDualEdges (numericCheckerboardScheduleAdvance state address).2)) :
    source.CheckerboardForestState well (numericCheckerboardScheduleAdvance state address) := by
  refine ⟨next,valid,?_,(origin ∘ retained) ∘ reindex.pointEquiv.symm,?_⟩
  · change (numericCheckerboardLocalCut state.1.2.1 state.1.2.2 address).2.1 = next.checkerboardMoveRows
    exact congrArg (fun cut : NumericDegreeTwoUpdate => cut.2.1) exactCut
  · refine ⟨?_,primal.relabel reindex.pointEquiv reindex.left_commutes,
      dual.relabel reindex.pointEquiv reindex.product_commutes, contours.relabel reindex⟩
    exact source.checkerboardForest_advance_address state current origin oldReads address
      (retained ∘ reindex.pointEquiv.symm) row count (congrArg Prod.fst exactCut) exactDart

noncomputable section

variable (current : MapCode) (plane : current.IsPlane)
variable (colour : (current.componentPermutationSystem plane.1).CheckerboardColouring)

abbrev NumericCheckerboardForestStep.active := current.componentPermutationSystem plane.1
open NumericCheckerboardForestStep

variable {state : NumericCheckerboardScheduleState}
variable (rows : state.1.2.1 = current.checkerboardMoveRows)
variable (origin : Fin current.dartCount → Fin source.dartCount)
variable (old : source.CheckerboardForestRead well state current plane.1 origin)
variable (pairing : NumericCheckerboardOriginalPairing (numericSuccessorTable source.pairing) state)
variable {root dart : Fin current.dartCount} (rootRead : state.1.2.2 = root.val)

include colour rows origin old pairing rootRead

private theorem degree_two_forest_step (move : (active current plane).DegreeTwoMove root dart) :
    source.CheckerboardForestState well (numericCheckerboardScheduleAdvance state (0,dart.val)) := by
  let M : (active current plane).DegreeTwoCut := ⟨root,dart,colour,move⟩
  have mate (d : Fin current.dartCount) :
      origin ((active current plane).right d) = source.pairing (origin d) :=
    source.checkerboardForest_mate_read state current origin old.address rows pairing d
  have primal := old.primal.degreeTwo_vertex (S := active current plane) well mate M
  have dual := old.dual.degreeTwo_face M
  have history := source.checkerboardForest_advance_history state current origin old.address rows pairing 0 dart
  change (numericCheckerboardScheduleAdvance state (0,dart.val)).2 = state.2 ++
    [numericCheckerboardEdit 0 (source.checkerboardOriginalPairWord (origin M.dart) (origin M.nextDart))] at history
  have sets := source.checkerboardEdgeSets_append well state.2 0 (origin M.dart) (origin M.nextDart)
  have cut : numericDegreeTwoUpdateProgram.run (current.checkerboardMoveRows,(dart.val,root.val)) =
      (M.originalIndices,(M.numberedAfter.checkerboardMoveRows,(M.number M.afterRoot).val)) :=
    M.numericDegreeTwoUpdate_correct
  rw [numericDegreeTwoUpdateProgram_run] at cut
  have exactCut : numericCheckerboardLocalCut state.1.2.1 state.1.2.2 (0,dart.val) =
      (M.originalIndices,(M.numberedAfter.checkerboardMoveRows,(M.number M.afterRoot).val)) := by
    rw [rows,rootRead]
    simpa only [numericCheckerboardLocalCut,ite_eq_right (show (0 : Fin 3) ≠ 1 by decide)] using cut
  apply source.finish_forest_cut well state (0,dart.val) current origin old.address M.numberedAfter
    M.numberedAfter_wellFormed M.after M.numberedAfterIso M.origin M.originalIndices rfl _ exactCut
  · intro i
    exact (M.number_symm_origin_val i).trans (list_fin_read M.originalIndices i).symm
  · rw [history,sets.1]
    exact primal
  · rw [history,sets.2]
    exact dual
  · rw [history,sets.1,sets.2]
    exact old.contours.degreeTwo mate M

private theorem bigon_forest_step (move : (active current plane).BigonMove root dart) :
    source.CheckerboardForestState well (numericCheckerboardScheduleAdvance state (1,dart.val)) := by
  let M := colour.bigonCut move
  have mate (d : Fin current.dartCount) :
      origin ((active current plane).right d) = source.pairing (origin d) :=
    source.checkerboardForest_mate_read state current origin old.address rows pairing d
  have primal := old.primal.bigon_vertex M
  have dual := old.dual.bigon_face (S := active current plane) well mate M
  have history := source.checkerboardForest_advance_history state current origin old.address rows pairing 1 dart
  change (numericCheckerboardScheduleAdvance state (1,dart.val)).2 = state.2 ++
    [numericCheckerboardEdit 1 (source.checkerboardOriginalPairWord (origin M.dart) (origin M.nextDart))] at history
  have sets := source.checkerboardEdgeSets_append well state.2 1 (origin M.dart) (origin M.nextDart)
  have cut : numericBigonUpdateProgram.run (current.checkerboardMoveRows,(dart.val,root.val)) =
      (M.originalIndices,(M.numberedBigonAfter.checkerboardMoveRows,(M.number M.afterRoot).val)) :=
    M.numericBigonUpdate_correct
  rw [numericBigonUpdateProgram_run,numericDegreeTwoUpdateProgram_run] at cut
  have exactCut : numericCheckerboardLocalCut state.1.2.1 state.1.2.2 (1,dart.val) =
      (M.originalIndices,(M.numberedBigonAfter.checkerboardMoveRows,(M.number M.afterRoot).val)) := by
    rw [rows,rootRead]
    simpa only [numericCheckerboardLocalCut,ite_eq_left (rfl : (1 : Fin 3) = 1),ite_true] using cut
  apply source.finish_forest_cut well state (1,dart.val) current origin old.address M.numberedBigonAfter
    M.numberedBigonAfter_wellFormed M.bigonAfter M.numberedBigonAfterIso M.origin M.originalIndices rfl _ exactCut
  · intro i
    exact (M.number_symm_origin_val i).trans (list_fin_read M.originalIndices i).symm
  · rw [history,sets.1]
    exact primal
  · rw [history,sets.2]
    exact dual
  · rw [history,sets.1,sets.2]
    exact old.contours.bigon mate M

private theorem leaf_forest_step (move : (active current plane).LeafMove root dart) :
    source.CheckerboardForestState well (numericCheckerboardScheduleAdvance state (2,dart.val)) := by
  let M : (active current plane).LeafCut := ⟨colour,root,dart,move⟩
  have planar : (active current plane).planarEulerMeasure = 0 :=
    current.componentPermutationSystem_planarEulerMeasure_zero plane.1
      ((current.isPlanar_iff_isPlane_of_connected plane.2.2.1 plane.2.1).mpr plane)
  have connected : (active current plane).componentCount = 1 :=
    (current.componentPermutationSystem_componentCount plane.1).trans
      (current.componentCount_eq_one_of_connected plane.2.2.1 plane.2.1)
  have mate (d : Fin current.dartCount) :
      origin ((active current plane).right d) = source.pairing (origin d) :=
    source.checkerboardForest_mate_read state current origin old.address rows pairing d
  have primal := old.primal.leaf_vertex (S := active current plane) well mate M
  have dual := old.dual.leaf_face well mate M planar connected
  have history := source.checkerboardForest_advance_history state current origin old.address rows pairing 2 dart
  change (numericCheckerboardScheduleAdvance state (2,dart.val)).2 = state.2 ++
    [numericCheckerboardEdit 2 (source.checkerboardOriginalPairWord (origin M.dart) (origin M.nextDart))] at history
  have sets := source.checkerboardEdgeSets_append well state.2 2 (origin M.dart) (origin M.nextDart)
  have cut : numericDegreeTwoUpdateProgram.run (current.checkerboardMoveRows,(dart.val,root.val)) =
      (M.originalIndices,(M.numberedAfter.checkerboardMoveRows,
        if moved : M.afterDisk.left M.attachment ≠ M.attachment then (M.number (M.afterRoot moved)).val else 0)) :=
    M.numericLeafUpdate_correct planar connected
  rw [numericDegreeTwoUpdateProgram_run] at cut
  have exactCut : numericCheckerboardLocalCut state.1.2.1 state.1.2.2 (2,dart.val) =
      (M.originalIndices,(M.numberedAfter.checkerboardMoveRows,
        if moved : M.afterDisk.left M.attachment ≠ M.attachment then (M.number (M.afterRoot moved)).val else 0)) := by
    rw [rows,rootRead]
    simpa only [numericCheckerboardLocalCut,ite_eq_right (show (2 : Fin 3) ≠ 1 by decide)] using cut
  apply source.finish_forest_cut well state (2,dart.val) current origin old.address M.numberedAfter
    M.numberedAfter_wellFormed M.after M.numberedAfterIso M.origin M.originalIndices rfl _ exactCut
  · intro i
    exact (M.number_symm_origin_val i).trans (list_fin_read M.originalIndices i).symm
  · rw [history,sets.1]
    exact primal
  · rw [history,sets.2]
    exact dual
  · rw [history,sets.1,sets.2]
    exact old.contours.leaf mate M

/-- Every eligible printed update preserves both named forests and
their exact active orbit interpretation. -/
theorem checkerboardForest_advance (kind : Fin 3) (move : (active current plane).EligibleCheckerboardMove root dart kind) :
    source.CheckerboardForestState well (numericCheckerboardScheduleAdvance state (kind,dart.val)) := by
  fin_cases kind
  · exact source.degree_two_forest_step well current plane colour rows origin old pairing rootRead move
  · exact source.bigon_forest_step well current plane colour rows origin old pairing rootRead move
  · exact source.leaf_forest_step well current plane colour rows origin old pairing rootRead move

end

end SymPlGH.Source.MapCode
