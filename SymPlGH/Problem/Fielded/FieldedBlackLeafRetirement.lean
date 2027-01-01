module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardTrace
public import SymPlGH.Problem.Selected.SelectedOccurrencePaths
public import PlanarHom.PlanarityLRRealizationGermPieces
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackComponents
public import SymPlGH.Source.Checkerboard.CheckerboardBlackLeafIncidences
/-!
# The original roots retired by a black leaf petal

The tip is always retired. The opposite root is retired if the
second old mate rotates back to the first, closing its two-site
rotation. One original flag names each completed root tree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_fieldedBlackLeafRetirement := natBitEncoding
abbrev L_fieldedBlackLeafRetirement := listBitEncoding N_fieldedBlackLeafRetirement
abbrev Pair_fieldedBlackLeafRetirement := prodBitEncoding N_fieldedBlackLeafRetirement N_fieldedBlackLeafRetirement
abbrev State_fieldedBlackLeafRetirement := numericCheckerboardScheduleStateBits
abbrev Corner_fieldedBlackLeafRetirement := physicalCornerTurnRowsBits
abbrev FieldedBlackLeafRetirement.Move := numericCheckerboardPhysicalMoveBits
open FieldedBlackLeafRetirement
abbrev FieldedBlackLeafRetirement.Selected := optionBitEncoding Move
abbrev Cut_fieldedBlackLeafRetirement := numericDegreeTwoUpdateBits
abbrev FieldedBlackLeafRetirement.Columns := prodBitEncoding numericCheckerboardMapBits N_fieldedBlackLeafRetirement
abbrev History_fieldedBlackLeafRetirement := listBitEncoding numericCheckerboardEditBits

/-- Print the original root anchors on the actual black leaf branch. -/
def blackLeafStepRootsProgram : Program FieldedCheckerboardStep (List ℕ) fieldedCheckerboardStepBits L_fieldedBlackLeafRetirement := by
  let before := projectFirst (prodBitEncoding State_fieldedBlackLeafRetirement Corner_fieldedBlackLeafRetirement) (prodBitEncoding Selected State_fieldedBlackLeafRetirement)
  let option := (projectFirst Selected State_fieldedBlackLeafRetirement).comp
    (projectSecond (prodBitEncoding State_fieldedBlackLeafRetirement Corner_fieldedBlackLeafRetirement) (prodBitEncoding Selected State_fieldedBlackLeafRetirement))
  let selected := (optionGetD Move (0,0,0)).comp option
  let kind := (projectFirst (finBitEncoding 5) Pair_fieldedBlackLeafRetirement).comp selected
  let applies := (ofFiniteDomain (finBitEncoding 5) boolBitEncoding (fun k : Fin 5 => decide (k = 2))).comp kind
  let card := (projectFirst Cut_fieldedBlackLeafRetirement History_fieldedBlackLeafRetirement).comp ((projectFirst State_fieldedBlackLeafRetirement Corner_fieldedBlackLeafRetirement).comp before)
  let origin := (projectFirst L_fieldedBlackLeafRetirement Columns).comp card
  let map := (projectFirst numericCheckerboardMapBits N_fieldedBlackLeafRetirement).comp ((projectSecond L_fieldedBlackLeafRetirement Columns).comp card)
  let rotate := (projectFirst L_fieldedBlackLeafRetirement L_fieldedBlackLeafRetirement).comp map
  let pairing := (projectSecond L_fieldedBlackLeafRetirement L_fieldedBlackLeafRetirement).comp map
  let darts := (projectSecond (finBitEncoding 5) Pair_fieldedBlackLeafRetirement).comp selected
  let d := (projectFirst N_fieldedBlackLeafRetirement N_fieldedBlackLeafRetirement).comp darts
  let tip := (projectSecond N_fieldedBlackLeafRetirement N_fieldedBlackLeafRetirement).comp darts
  let lookup := selectFramedListGetD N_fieldedBlackLeafRetirement 0
  let firstMate := lookup.comp (d.fanout pairing)
  let secondMate := lookup.comp ((lookup.comp (d.fanout rotate)).fanout pairing)
  let returns := equal.comp ((lookup.comp (secondMate.fanout rotate)).fanout firstMate)
  let base := lookup.comp (firstMate.fanout origin)
  let empty := constant fieldedCheckerboardStepBits L_fieldedBlackLeafRetirement []
  let tail := (selectByBool L_fieldedBlackLeafRetirement).comp (returns.fanout (((singletonFramedList N_fieldedBlackLeafRetirement).comp base).fanout empty))
  let roots := (consFramedList N_fieldedBlackLeafRetirement).comp (tip.fanout tail)
  exact (selectByBool L_fieldedBlackLeafRetirement).comp (applies.fanout (roots.fanout empty))

/-- The tip origin is always retired, and a second root is retired when the base closes up. -/
theorem blackLeafStepRootsProgram_run (step : FieldedCheckerboardStep) (d orig : ℕ)
    (selected : step.2.1 = some (2,d,orig)) :
    let state := step.1.1
    let map := state.1.2.1
    let u := map.2[d]?.getD 0
    let v := map.2[map.1[d]?.getD 0]?.getD 0
    blackLeafStepRootsProgram.run step =
      orig :: if map.1[v]?.getD 0 = u then [state.1.1[u]?.getD 0] else [] := by
  let state := step.1.1
  let map := state.1.2.1
  let row := step.2.1.getD (0,0,0)
  let u := map.2[row.2.1]?.getD 0
  let v := map.2[map.1[row.2.1]?.getD 0]?.getD 0
  simp only [blackLeafStepRootsProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    ofFiniteDomain_run,selectByBool_run,constant_run,selectFramedListGetD_run,consFramedList_run,
    singletonFramedList_run,equal_run]
  change (if decide (row.1 = 2) then
    row.2.2 :: if decide (map.1[v]?.getD 0 = u) then [state.1.1[u]?.getD 0] else [] else []) = _
  simp only [row,u,v,selected,Option.getD_some,decide_true,ite_true,decide_eq_true_eq]
  rfl

/-- The two possible anchors for a printed black leaf are in the
original drawing and use the actual criterion for the base root
to lose all of its incidences. -/
theorem blackLeafStepRootsProgram_exact {source current : MapCode} {well : source.WellFormed}
    {valid : current.WellFormed} {origin : Fin current.dartCount → Fin source.dartCount}
    (step : FieldedCheckerboardStep) (M : (current.componentPermutationSystem valid).LeafCut)
    (rows : step.1.1.1.2.1 = current.checkerboardMoveRows)
    (read : source.CheckerboardForestRead well step.1.1 current valid origin)
    (selected : step.2.1 = some (2,M.dart.val,(origin M.dart).val)) :
    blackLeafStepRootsProgram.run step =
      (origin M.dart).val :: if M.afterDisk.left M.attachment = M.attachment
        then [(origin M.firstMate).val] else [] := by
  rw [blackLeafStepRootsProgram_run step _ _ selected]
  have rotate : current.checkerboardMoveRows.1 = numericSuccessorTable current.rotation := rfl
  have pairing : current.checkerboardMoveRows.2 = numericSuccessorTable current.pairing := rfl
  have returns : current.rotation M.secondMate = M.firstMate ↔
      M.afterDisk.left M.attachment = M.attachment := by
    rw [← M.baseTwoDartCycle_iff_attachment_fixed]
    have next : (current.componentPermutationSystem valid).left M.firstMate = M.secondMate := M.eligible.2.2.1
    constructor
    · intro back
      refine ⟨fun equal => M.firstMate_ne_secondMate (equal.trans next),rfl,?_⟩
      rw [next]
      exact back
    · intro two
      have back := two.second_to_first
      rw [next] at back
      change current.rotation M.secondMate = M.firstMate at back
      exact back
  rw [rows,rotate,pairing]
  simp only [numericSuccessorTable_getD]
  change (origin M.dart).val :: (if (current.rotation M.secondMate).val = M.firstMate.val
    then [step.1.1.1.1[M.firstMate.val]?.getD 0] else []) = _
  have rootNumber := (read.address M.firstMate).symm
  simp only [rootNumber,Fin.val_inj,returns]

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

end SymPlGH.Record
