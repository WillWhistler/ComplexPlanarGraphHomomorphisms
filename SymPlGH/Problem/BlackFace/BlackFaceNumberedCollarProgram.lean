module

public import SymPlGH.Problem.BlackFace.BlackFaceCollarSchedule
public import SymPlGH.Problem.Selected.SelectedFaceRecord
public import SymPlGH.Bridge.PottsSourceInverseRotationProgram

/-!
# Printing a marked face from its numbered rotation map

The source tables pay for the face tour and the inverse rotation
lookup. The resulting controls attach one marker before each visited
leaving dart. The writer preserves the original pairing entries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Bridge SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured

/-- A numbered face: map tables and a dart. -/
abbrev NumberedFace := (List ℕ × List ℕ) × ℕ

abbrev N_blackFaceNumberedCollarProgram := natBitEncoding
abbrev Row_blackFaceNumberedCollarProgram := listBitEncoding N_blackFaceNumberedCollarProgram
abbrev Tables_blackFaceNumberedCollarProgram := prodBitEncoding Row_blackFaceNumberedCollarProgram Row_blackFaceNumberedCollarProgram
abbrev Control_blackFaceNumberedCollarProgram := prodBitEncoding boolBitEncoding N_blackFaceNumberedCollarProgram

/-- The bit encoding of `NumberedFace`, as pairs of `Tables` and `N`. -/
abbrev numberedFaceBitEncoding : BitEncoding NumberedFace := prodBitEncoding Tables_blackFaceNumberedCollarProgram N_blackFaceNumberedCollarProgram

/-- A numbered instance consists of the two complete tables and one dart. -/
def numberedFace (map : MapCode) (start : Fin map.dartCount) : NumberedFace :=
  (markerMapNumericTables map,start.val)

/-- Scan the actual selected face, retaining the original dart numbers. -/
def selectedFaceDartTourProgram : Program NumberedFace (List ℕ) numberedFaceBitEncoding Row_blackFaceNumberedCollarProgram :=
  numericOrbitTourProgram.comp ((faceSuccessorTableProgram.comp (projectFirst Tables_blackFaceNumberedCollarProgram N_blackFaceNumberedCollarProgram)).fanout
    (projectSecond Tables_blackFaceNumberedCollarProgram N_blackFaceNumberedCollarProgram))

/-- The tour program lists the darts of the face of a plane map starting at the given dart. -/
theorem selectedFaceDartTourProgram_exact (code : MapCode) (plane : code.IsPlane) (start : Fin code.dartCount) :
    selectedFaceDartTourProgram.run (numberedFace code start) =
      (selectedFaceDarts code plane start).map Fin.val := by
  simp only [selectedFaceDartTourProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,numericOrbitTourProgram_run]
  change numericOrbitTour (faceSuccessorTableProgram.run
    (numericSuccessorTable code.rotation,numericSuccessorTable code.pairing)) start.val = _
  rw [faceSuccessorTableProgram_mapCode]
  exact numericOrbitTour_permutation_orbitPortList (code.facePermutation plane.1) start

/-- Inverting the numeric successor table of the rotation gives the successor table of the inverse
    rotation. -/
theorem numericInverseRotation_exact (code : MapCode) (well : code.WellFormed) :
    numericInverseRotationTable.run (numericSuccessorTable code.rotation) =
      numericSuccessorTable (code.rotationPermutation well).symm := by
  let rotation := code.rotationPermutation well
  rw [numericInverseRotationTable_run,List.mapIdx_eq_ofFn,numericSuccessorTable_length]
  apply congrArg List.ofFn
  funext d
  let previous := rotation.symm d
  have distinct : (numericSuccessorTable code.rotation).Nodup :=
    List.nodup_ofFn_ofInjective (fun i j eq => well.1.1 (Fin.ext eq))
  have bounded : previous.val < (numericSuccessorTable code.rotation).length := by
    rw [numericSuccessorTable_length]
    exact previous.isLt
  have entry : (numericSuccessorTable code.rotation)[previous.val] = d.val := by
    simp only [numericSuccessorTable,List.getElem_ofFn]
    change (code.rotation previous).val = d.val
    exact congrArg Fin.val (rotation.apply_symm_apply d)
  change (numericSuccessorTable code.rotation).idxOf d.val = previous.val
  have read := distinct.idxOf_getElem previous.val bounded
  rwa [entry] at read

private theorem face_corner_anchor (code : MapCode) (well : code.WellFormed) (d : Fin code.dartCount) :
    code.pairing ((code.facePermutation well).symm d) = (code.rotationPermutation well).symm d := by
  apply (code.rotationPermutation well).injective
  exact ((code.facePermutation well).apply_symm_apply d).trans ((code.rotationPermutation well).apply_symm_apply d).symm

def faceAnchorControl : Program (List ℕ × ℕ) (Bool × ℕ) (prodBitEncoding Row_blackFaceNumberedCollarProgram N_blackFaceNumberedCollarProgram) Control_blackFaceNumberedCollarProgram :=
  (constant (prodBitEncoding Row_blackFaceNumberedCollarProgram N_blackFaceNumberedCollarProgram) boolBitEncoding true).fanout
    ((selectFramedListGetD N_blackFaceNumberedCollarProgram 0).comp (swapProduct Row_blackFaceNumberedCollarProgram N_blackFaceNumberedCollarProgram))

/-- The `i`th control is the inverse vertex successor at the `i`th
leaving dart, computed on the unmodified source rotation. -/
def selectedFaceMarkerControlsProgram :
    Program NumberedFace (List (Bool × ℕ)) numberedFaceBitEncoding (listBitEncoding Control_blackFaceNumberedCollarProgram) :=
  let rotation := (projectFirst Row_blackFaceNumberedCollarProgram Row_blackFaceNumberedCollarProgram).comp (projectFirst Tables_blackFaceNumberedCollarProgram N_blackFaceNumberedCollarProgram)
  let inverse := numericInverseRotationTable.comp rotation
  (retainedWordRow faceAnchorControl).comp (inverse.fanout selectedFaceDartTourProgram)

/-- The marker controls of a selected face are the mates of its corner steps, each tagged `true`. -/
theorem selectedFaceMarkerControlsProgram_exact (code : MapCode) (plane : code.IsPlane)
    (start : Fin code.dartCount) :
    selectedFaceMarkerControlsProgram.run (numberedFace code start) =
      (selectedFaceCornerSteps code plane start).map (fun step => (true,(code.pairing step).val)) := by
  have table : (numberedFace code start).1.1 = numericSuccessorTable code.rotation := rfl
  simp only [selectedFaceMarkerControlsProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    retainedWordRow_run,faceAnchorControl,constant_run,swapProduct_run,selectFramedListGetD_run,
    selectedFaceDartTourProgram_exact code plane start,table,numericInverseRotation_exact code plane.1,
    selectedFaceCornerSteps,List.map_map]
  apply List.map_congr_left
  intro dart _
  simp only [Function.comp_apply,numericSuccessorTable_getD,face_corner_anchor]

/-- Print both complete numeric tables of the occurrence-indexed collar. -/
def selectedFaceCollarProgram : Program NumberedFace (List ℕ × List ℕ) numberedFaceBitEncoding Tables_blackFaceNumberedCollarProgram :=
  markerLeafNumericSourceProgram.comp ((projectFirst Tables_blackFaceNumberedCollarProgram N_blackFaceNumberedCollarProgram).fanout selectedFaceMarkerControlsProgram)

/-- The program is the literal geometric marker collar, in the same
original-dart and occurrence numbering as the mathematical embedding. -/
theorem selectedFaceCollarProgram_exact (code : MapCode) (plane : code.IsPlane) (start : Fin code.dartCount) :
    ∃ collar : SelectedFaceCollar code plane start,
      selectedFaceCollarProgram.run (numberedFace code start) = markerMapNumericTables collar.map := by
  change ∃ collar : SelectedFaceCollar code plane start,
    markerLeafNumericSourceProgram.run
      (markerMapNumericTables code,selectedFaceMarkerControlsProgram.run (numberedFace code start)) =
        markerMapNumericTables collar.map
  rw [selectedFaceMarkerControlsProgram_exact code plane start]
  exact exists_selectedFaceCollar_of_markerControls code plane start

end SymPlGH.Record
