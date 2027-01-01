module

public import SymPlGH.Problem.Fielded.FieldedDegreeTwoHostControls

/-!
# The original controls of the attached degree-two host

The host controls are read from the same original dart addresses
as the selected geometry. The central dart is the black member
of the literal selected degree-two pair.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.TwoSorted Equiv.Perm

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev ChronologicalDegreeTwoFringeControls.Input := FieldedEvenEdgefulInput R
open ChronologicalDegreeTwoFringeControls
abbrev ChronologicalDegreeTwoFringeControls.source (x : Input R) := publicBlockFaceMap x.val.val.graph
abbrev ChronologicalDegreeTwoFringeControls.trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  fieldedEvenCheckerboardStepProgram degreeTwoStepPlacedCutsProgram degreeTwoStepFollowingHostProgram

/-- Both host controls on the measured cut have the numbered
addresses emitted by the actual chronological step. -/
theorem fieldedEvenCheckerboardTraceProgram_degreeTwoFringeControls
    (x : Input R) (plane : (source R x).IsPlane)
    (clock : ℕ) (active : clock < (trace R x).length)
    (C : FieldedCheckerboardCutRead (source R x) plane.1 ((trace R x).get ⟨clock,active⟩))
    (tag : C.physicalTag = 0)
    (colour : (C.current.componentPermutationSystem C.plane.1).CheckerboardColouring)
    (inherited : ∀ a, colour.faceColour a = computedCheckerboardBit (source R x) (C.origin a)) :
    let step := (trace R x).get ⟨clock,active⟩
    let z := if colour.faceColour C.dart then C.dart else C.current.rotation C.dart
    let face := C.current.rotationPermutation C.plane.1 * C.current.pairingPermutation C.plane.1
    degreeTwoStepAnchorProgram.run step = (C.origin (face.symm z)).val ∧
    degreeTwoStepFollowingHostProgram.run step = (C.origin (C.current.faceRotation z)).val ∧
    degreeTwoStepRootCutsProgram.run step = ((C.origin z).val,(C.origin (C.current.pairing z)).val) := by
  intro step z face
  let used := List.replicate clock ()
  let old := fieldedEvenCheckerboardSchedulePrefix R x used
  have fits : used.length ≤ (source R x).dartCount := by
    simp only [used,List.length_replicate]
    exact active.le.trans ((fieldedEvenCheckerboardTraceProgram_length R x plane).le.trans (Nat.div_le_self ..))
  have atOld : step.1.1 = old := (fieldedEvenCheckerboardTraceProgram_prefixes R x plane clock active).1
  have old_read : (source R x).CheckerboardForestRead plane.1 old C.current C.plane.1 C.origin :=
    atOld ▸ C.forest
  have oldRows : old.1.2.1 = C.current.checkerboardMoveRows := atOld ▸ C.rows
  obtain ⟨aligned,partition,_⟩ := fieldedEvenCheckerboardSchedulePrefix_history R x plane used
  have width : old.1.1.length = C.current.dartCount := by
    change old.1.1.length = old.1.2.1.1.length at aligned
    rwa [oldRows,numericSuccessorTable_length] at aligned
  have distinct : old.1.1.Nodup :=
    (List.nodup_append'.mp (partition.nodup_iff.mpr List.nodup_range)).1
  have exactRows : step.1.1.1.1 = List.ofFn (Fin.val ∘ C.origin) := by
    rw [atOld]
    apply List.ext_getElem
    · rw [List.length_ofFn,width]
    · intro i h₁ h₂
      have live : i < C.current.dartCount := by simpa only [List.length_ofFn] using h₂
      have entry := old_read.address ⟨i,live⟩
      rw [List.getElem?_eq_getElem h₁,Option.getD_some] at entry
      simpa only [List.getElem_ofFn,Function.comp_apply] using entry.symm
  have atStep : step = (fieldedEvenCheckerboardStepProgram R).run (x,used) :=
    fieldedEvenCheckerboardTraceProgram_at R x clock active
  have corners : step.1.2 =
      (List.finRange C.current.dartCount).flatMap (fun d => if h : colour.faceColour d = true then
        [((C.origin d).val,(C.origin (checkerboardCornerRootTurn colour ⟨d,h⟩).val).val,
          (C.origin (checkerboardCornerHostTurn colour ⟨d,h⟩).val).val)] else []) := by
    rw [atStep,fieldedEvenCheckerboardStepProgram_exact R x used fits]
    change physicalCornerTurnProgram.run ((numericCheckerboardTables (source R x),old.1.2.1),old.1.1) = _
    rw [oldRows]
    exact physicalCornerTurnProgram_exact colour old_read width inherited
  have dark : (C.origin C.dart).val ∈ step.1.2.map Prod.fst ↔ colour.faceColour C.dart = true := by
    rw [corners,List.map_flatMap,List.mem_flatMap]
    constructor
    · rintro ⟨d,_,atD⟩
      split at atD
      · rename_i black
        have equal : (C.origin C.dart).val = (C.origin d).val := by
          simpa only [List.map_cons,List.map_nil,List.mem_singleton] using atD
        rw [C.forest.contours.injective (Fin.ext equal)]
        exact black
      · simp at atD
    · intro black
      refine ⟨C.dart,List.mem_finRange _,?_⟩
      simp [black]
  have selected : step.2.1 = some (0,C.dart.val,(C.origin C.dart).val) := by
    rw [← tag]
    exact C.selected
  have printed := degreeTwoStepPlacedCutsProgram_exact C.plane C.origin colour step C.dart
    selected C.rows exactRows dark
  have anchor : degreeTwoStepAnchorProgram.run step = (C.origin (face.symm z)).val := by
    rw [degreeTwoStepAnchorProgram_read,printed]
  have root : degreeTwoStepRootCutsProgram.run step =
      ((C.origin z).val,(C.origin (C.current.pairing z)).val) := by
    rw [degreeTwoStepRootCutsProgram_read,printed]
  exact ⟨anchor,degreeTwoStepFollowingHostProgram_exact step z (congrArg Prod.fst root) C.rows C.forest
    (atOld.symm ▸ width) (atOld.symm ▸ distinct),root⟩

end SymPlGH.Record
