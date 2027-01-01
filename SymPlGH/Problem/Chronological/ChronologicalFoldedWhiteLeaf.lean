module

public import SymPlGH.Problem.Chronological.ChronologicalBlackLeafSelection
public import SymPlGH.Problem.Checkerboard.CheckerboardBigonPrimalRim
public import SymPlGH.Problem.Checkerboard.CheckerboardLiveCornerFrontier
public import SymPlGH.Source.Checkerboard.CheckerboardFoldedLeafIncidences
public import SymPlGH.Source.Numeric.NumericCheckerboardFoldedLeafSlots
/-!
# Read the folded white host at its actual retirement clock

The same printed row supplies the old black host entry, tip and
exit. An exit on the surviving base is kept in the next numbered
map. The two-corner host closes at the last physical edit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_chronologicalFoldedWhiteLeaf := natBitEncoding
abbrev Cut_chronologicalFoldedWhiteLeaf := numericDegreeTwoUpdateBits
abbrev State_chronologicalFoldedWhiteLeaf := numericCheckerboardScheduleStateBits
abbrev Step_chronologicalFoldedWhiteLeaf := fieldedCheckerboardStepBits
abbrev ChronologicalFoldedWhiteLeaf.Start := prodBitEncoding State_chronologicalFoldedWhiteLeaf physicalCornerTurnRowsBits
open ChronologicalFoldedWhiteLeaf
abbrev Chosen := optionBitEncoding numericCheckerboardPhysicalMoveBits
abbrev ChronologicalFoldedWhiteLeaf.End := prodBitEncoding Chosen State_chronologicalFoldedWhiteLeaf

/-- Read all three folded host addresses from the chronological
row and the old live crosswalk in that row. -/
def foldedWhiteStepSlotsProgram : Program FieldedCheckerboardStep NumericFoldedLeafSlots Step_chronologicalFoldedWhiteLeaf
    numericFoldedLeafSlotsBits := by
  let old := (projectFirst State_chronologicalFoldedWhiteLeaf physicalCornerTurnRowsBits).comp (projectFirst Start End)
  let core := (projectFirst Cut_chronologicalFoldedWhiteLeaf (listBitEncoding numericCheckerboardEditBits)).comp old
  let selected := (projectFirst Chosen State_chronologicalFoldedWhiteLeaf).comp (projectSecond Start End)
  let move := (optionGetD numericCheckerboardPhysicalMoveBits (0,0,0)).comp selected
  let addresses := (projectSecond (finBitEncoding 5) (prodBitEncoding N_chronologicalFoldedWhiteLeaf N_chronologicalFoldedWhiteLeaf)).comp move
  let dart := (projectFirst N_chronologicalFoldedWhiteLeaf N_chronologicalFoldedWhiteLeaf).comp addresses
  exact numericFoldedLeafSlotsProgram.comp (core.fanout dart)

/-- Running `foldedWhiteStepSlotsProgram` on `step` returns `numericFoldedLeafSlotsProgram.run
    (step.1.1.1,d)`. -/
theorem foldedWhiteStepSlotsProgram_run (step : FieldedCheckerboardStep) (d o : ℕ)
    (selected : step.2.1 = some (4,d,o)) :
    foldedWhiteStepSlotsProgram.run step = numericFoldedLeafSlotsProgram.run (step.1.1.1,d) := by
  change numericFoldedLeafSlotsProgram.run (step.1.1.1,(step.2.1.getD (0,0,0)).2.1) = _
  rw [selected]
  rfl

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev Input_chronologicalFoldedWhiteLeaf := FieldedEvenEdgefulInput R
abbrev ChronologicalFoldedWhiteLeaf.source (x : Input_chronologicalFoldedWhiteLeaf R) := publicBlockFaceMap x.val.val.graph
abbrev ChronologicalFoldedWhiteLeaf.trace (x : Input_chronologicalFoldedWhiteLeaf R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- For the actual white leaf cut, the slot writer reads the old
host precisely. The surviving exit lies on the old base root, or
the two original corners form the last host of the component. -/
theorem fieldedEvenCheckerboardTraceProgram_foldedWhiteLeafSlots (x : Input_chronologicalFoldedWhiteLeaf R)
    (plane : (source R x).IsPlane) (clock : ℕ) (active : clock < (trace R x).length)
    (C : FieldedCheckerboardCutRead (source R x) plane.1 ((trace R x).get ⟨clock,active⟩))
    (tag : C.physicalTag = 4) :
    let row := (trace R x).get ⟨clock,active⟩
    let S := C.current.componentPermutationSystem C.plane.1
    let face := S.left * S.right
    ∃ M : S.LeafCut,
      M.colouring = C.colour ∧ M.root = C.root ∧ M.dart = C.dart ∧ M.colouring.faceColour M.dart = false ∧
      foldedWhiteStepSlotsProgram.run row =
        ((C.origin M.firstMate).val,(C.origin M.nextDart).val,(C.origin (face (face M.firstMate))).val,
          decide (M.afterDisk.left M.attachment = M.attachment)) ∧
      ((∃ z : M.Survivor, M.origin z = face (face M.firstMate) ∧ M.afterColouring.faceColour z = true ∧
        S.left.SameCycle M.firstMate (M.origin z) ∧
        ∃ later : clock+1 < (trace R x).length,
          ∃ next : FieldedCheckerboardCutRead (source R x) plane.1 ((trace R x).get ⟨clock+1,later⟩),
            row.2.2 = ((trace R x).get ⟨clock+1,later⟩).1.1 ∧ next.current = M.numberedAfter ∧
            row.2.2.1.1 = M.originalIndices.map (fun j => row.1.1.1.1[j]?.getD 0)) ∨
       (IsEmpty M.Survivor ∧ TwoDartCycle face M.firstMate ∧ ¬S.left.SameCycle M.firstMate M.nextDart ∧
        (∀ a, M.colouring.faceColour a = true ↔ a = M.firstMate ∨ a = M.nextDart) ∧
        clock+1 = (trace R x).length ∧ row.2.2.1 = ([],(([],[]),0)))) := by
  intro row S face
  have selected : row.2.1 = some (4,C.dart.val,(C.origin C.dart).val) :=
    C.selected.trans (congrArg some (Prod.ext tag rfl))
  have physical := C.physical
  rw [tag] at physical
  obtain ⟨eligible,white⟩ : S.LeafMove C.root C.dart ∧ C.colour.faceColour C.dart = false := by
    simpa [PhysicalMoveAt] using physical
  have kind : C.kind = 2 := by
    change checkerboardPhysicalMoveKind C.kind (C.colour.faceColour C.dart) = 4 at tag
    rw [white] at tag
    generalize C.kind = k at tag ⊢
    fin_cases k <;> simp_all [checkerboardPhysicalMoveKind]
  let M : S.LeafCut := ⟨C.colour,C.root,C.dart,eligible⟩
  have composed := C.leaf_successor kind M rfl rfl
  have slot := M.numericFoldedLeafSlots_correct row.1.1.1.1 (fun j => (C.origin j).val)
    (fun j => (C.forest.address j).symm)
  have read := foldedWhiteStepSlotsProgram_run row C.dart.val (C.origin C.dart).val selected
  have sameOld : (row.1.1.1.1,(S.numericCheckerboardMap,M.root.val)) = row.1.1.1 :=
    Prod.ext rfl (Prod.ext C.rows.symm C.rootRead)
  change numericFoldedLeafSlotsProgram.run ((row.1.1.1.1,(S.numericCheckerboardMap,M.root.val)),C.dart.val) = _ at slot
  rw [sameOld] at slot
  refine ⟨M,rfl,rfl,rfl,white,read.trans slot,?_⟩
  by_cases terminal : M.afterDisk.left M.attachment = M.attachment
  · have planar := C.current.componentPermutationSystem_planarEulerMeasure_zero C.plane.1
      ((C.current.isPlanar_iff_isPlane_of_connected C.plane.2.2.1 C.plane.2.1).mpr C.plane)
    have connected := (C.current.componentPermutationSystem_componentCount C.plane.1).trans
      (C.current.componentCount_eq_one_of_connected C.plane.2.2.1 C.plane.2.1)
    obtain ⟨empty,cycle,apart,black⟩ := M.foldedLeaf_terminalHost planar connected white terminal
    let _ := empty
    have count : M.originalIndices.length = 0 := by
      have sizes := (Fintype.card_congr M.number).trans (Fintype.card_fin _)
      exact sizes.symm.trans Fintype.card_eq_zero
    have rows : M.numberedAfter.checkerboardMoveRows = ([],[]) := by
      change (numericSuccessorTable M.numberedAfter.rotation,numericSuccessorTable M.numberedAfter.pairing) = _
      apply Prod.ext <;> apply List.length_eq_zero_iff.mp <;> rw [numericSuccessorTable_length] <;> exact count
    have blank : row.2.2.1 = ([],(([],[]),0)) := by
      change row.2.2.1 = _ at composed
      rw [composed,dite_eq_right (fun moved => moved terminal),rows,List.length_eq_zero_iff.mp count]
      rfl
    refine Or.inr ⟨empty,cycle,apart,black,?_,blank⟩
    rcases fieldedEvenCheckerboardTraceProgram_after R x plane clock active with ⟨later,next,link⟩ | ⟨last,_,_⟩
    · have nextRows := (congrArg (fun row : NumericCheckerboardScheduleState => row.1.2.1) link).trans next.rows
      change row.2.2.1.2.1 = _ at nextRows
      rw [blank] at nextRows
      have erased := congrArg (fun m : NumericCheckerboardMap => m.1.length) nextRows
      change 0 = (numericSuccessorTable next.current.rotation).length at erased
      rw [numericSuccessorTable_length] at erased
      exact (Nat.ne_of_gt next.plane.2.1 erased.symm).elim
    · exact last
  · obtain ⟨z,exit,exitBlack,sameRoot⟩ := M.foldedLeaf_retainsBaseExit terminal white
    change row.2.2.1 = _ at composed
    rw [dite_eq_left terminal] at composed
    refine Or.inl ⟨z,exit,exitBlack,sameRoot,?_⟩
    rcases fieldedEvenCheckerboardTraceProgram_after R x plane clock active with ⟨later,next,link⟩ | ⟨_,_,blank⟩
    · have nextRows := (congrArg (fun row : NumericCheckerboardScheduleState => row.1.2.1) link).trans next.rows
      change row.2.2.1.2.1 = _ at nextRows
      rw [composed] at nextRows
      exact ⟨later,next,link,(checkerboardMoveRows_injective nextRows).symm,congrArg Prod.fst composed⟩
    · have erased := congrArg (fun row : NumericDegreeTwoUpdate => row.2.1.1.length) blank
      change row.2.2.1.2.1.1.length = 0 at erased
      rw [composed,numericSuccessorTable_length] at erased
      exact (Nat.ne_of_gt (Nat.zero_lt_of_lt (M.number z).isLt) erased).elim

end SymPlGH.Record
