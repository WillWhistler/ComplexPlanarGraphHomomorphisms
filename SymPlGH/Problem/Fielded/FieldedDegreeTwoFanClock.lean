module

public import SymPlGH.Problem.Degree.DegreeTwoCopyFanRoster
public import SymPlGH.Problem.Fielded.FieldedCheckerboardStep
public import SymPlGH.Source.Numeric.NumericDartCrosswalk
public import SymPlGH.Complexity.Structured.RetainedFramedFilter

/-!
# Read the original contour of a printed degree-two step

The selected corner is oriented toward its black face. Its
predecessor in that face names the incoming leg. The paid
rotation tour includes both colours of the original contour flags.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.Source.Permutation

abbrev N_fieldedDegreeTwoFanClock := natBitEncoding
abbrev L_fieldedDegreeTwoFanClock := listBitEncoding N_fieldedDegreeTwoFanClock
abbrev FieldedDegreeTwoFanClock.Two := prodBitEncoding N_fieldedDegreeTwoFanClock N_fieldedDegreeTwoFanClock
open FieldedDegreeTwoFanClock
abbrev FieldedDegreeTwoFanClock.Contour := prodBitEncoding N_fieldedDegreeTwoFanClock L_fieldedDegreeTwoFanClock
abbrev PlacedCuts := prodBitEncoding Contour Two
abbrev State_fieldedDegreeTwoFanClock := numericCheckerboardScheduleStateBits
abbrev Corner_fieldedDegreeTwoFanClock := physicalCornerTurnRowsBits
abbrev FieldedDegreeTwoFanClock.Move := numericCheckerboardPhysicalMoveBits
abbrev FieldedDegreeTwoFanClock.Selected := optionBitEncoding Move
abbrev Cut_fieldedDegreeTwoFanClock := numericDegreeTwoUpdateBits
abbrev FieldedDegreeTwoFanClock.Columns := prodBitEncoding numericCheckerboardMapBits N_fieldedDegreeTwoFanClock
abbrev History_fieldedDegreeTwoFanClock := listBitEncoding numericCheckerboardEditBits

/-- Read the incoming contour and both original half-edge sites
at the centre and its opposite marked root. -/
def degreeTwoStepPlacedCutsProgram :
    Program FieldedCheckerboardStep ((ℕ × List ℕ) × (ℕ × ℕ)) fieldedCheckerboardStepBits PlacedCuts := by
  let before := projectFirst (prodBitEncoding State_fieldedDegreeTwoFanClock Corner_fieldedDegreeTwoFanClock) (prodBitEncoding Selected State_fieldedDegreeTwoFanClock)
  let branch := (projectFirst Selected State_fieldedDegreeTwoFanClock).comp
    (projectSecond (prodBitEncoding State_fieldedDegreeTwoFanClock Corner_fieldedDegreeTwoFanClock) (prodBitEncoding Selected State_fieldedDegreeTwoFanClock))
  let selected := (optionGetD Move (0,0,0)).comp branch
  let active := (optionIsSome Move).comp branch
  let isDegreeTwo := (ofFiniteDomain (finBitEncoding 5) boolBitEncoding (fun k : Fin 5 => decide (k = 0))).comp
    ((projectFirst (finBitEncoding 5) Two).comp selected)
  let visits := andBoolProgram.comp (active.fanout isDegreeTwo)
  let card := (projectFirst Cut_fieldedDegreeTwoFanClock History_fieldedDegreeTwoFanClock).comp ((projectFirst State_fieldedDegreeTwoFanClock Corner_fieldedDegreeTwoFanClock).comp before)
  let origin := (projectFirst L_fieldedDegreeTwoFanClock Columns).comp card
  let map := (projectFirst numericCheckerboardMapBits N_fieldedDegreeTwoFanClock).comp ((projectSecond L_fieldedDegreeTwoFanClock Columns).comp card)
  let rotate := (projectFirst L_fieldedDegreeTwoFanClock L_fieldedDegreeTwoFanClock).comp map
  let pair := (projectSecond L_fieldedDegreeTwoFanClock L_fieldedDegreeTwoFanClock).comp map
  let darts := (projectSecond (finBitEncoding 5) Two).comp selected
  let localDart := (projectFirst N_fieldedDegreeTwoFanClock N_fieldedDegreeTwoFanClock).comp darts
  let originalDart := (projectSecond N_fieldedDegreeTwoFanClock N_fieldedDegreeTwoFanClock).comp darts
  let corners := (mapFramedList (projectFirst N_fieldedDegreeTwoFanClock Two)).comp ((projectSecond State_fieldedDegreeTwoFanClock Corner_fieldedDegreeTwoFanClock).comp before)
  let atCorner := (firstIndexFramedList N_fieldedDegreeTwoFanClock).comp (originalDart.fanout corners)
  let black := lessThan.comp (atCorner.fanout ((lengthFramedList N_fieldedDegreeTwoFanClock).comp corners))
  let turned := (selectFramedListGetD N_fieldedDegreeTwoFanClock 0).comp (localDart.fanout rotate)
  let z := (selectByBool N_fieldedDegreeTwoFanClock).comp (black.fanout (localDart.fanout turned))
  let face := faceSuccessorTableProgram.comp map
  let b := (firstIndexFramedList N_fieldedDegreeTwoFanClock).comp (z.fanout face)
  let atOriginal (site : Program FieldedCheckerboardStep ℕ fieldedCheckerboardStepBits N_fieldedDegreeTwoFanClock) :=
    (selectFramedListGetD N_fieldedDegreeTwoFanClock 0).comp (site.fanout origin)
  let incoming := atOriginal b
  let fan := degreeTwoContourProgram.comp ((rotate.fanout origin).fanout b)
  let opposite := (selectFramedListGetD N_fieldedDegreeTwoFanClock 0).comp (z.fanout pair)
  let selectedSites := (atOriginal z).fanout (atOriginal opposite)
  let all := (incoming.fanout fan).fanout selectedSites
  exact (selectByBool PlacedCuts).comp
    (visits.fanout (all.fanout (constant fieldedCheckerboardStepBits PlacedCuts ((0,[]),(0,0)))))

/-- Read the centre's black corner and the opposite root's splice
flag on that same original edge. -/
def degreeTwoStepRootCutsProgram : Program FieldedCheckerboardStep (ℕ × ℕ) fieldedCheckerboardStepBits Two :=
  (projectSecond Contour Two).comp degreeTwoStepPlacedCutsProgram

/-- The incoming address and the old geometric contour on the
selected degree-two branch, in the same original numbering. -/
def degreeTwoStepContourRowProgram :
    Program FieldedCheckerboardStep (ℕ × List ℕ) fieldedCheckerboardStepBits Contour :=
  (projectFirst Contour Two).comp degreeTwoStepPlacedCutsProgram

/-- Read the original address of the connector to be replaced. -/
def degreeTwoStepAnchorProgram : Program FieldedCheckerboardStep ℕ fieldedCheckerboardStepBits N_fieldedDegreeTwoFanClock :=
  (projectFirst N_fieldedDegreeTwoFanClock L_fieldedDegreeTwoFanClock).comp degreeTwoStepContourRowProgram

/-- Read the tour starting just after that connector. -/
def degreeTwoStepContourProgram : Program FieldedCheckerboardStep (List ℕ) fieldedCheckerboardStepBits L_fieldedDegreeTwoFanClock :=
  (projectSecond N_fieldedDegreeTwoFanClock L_fieldedDegreeTwoFanClock).comp degreeTwoStepContourRowProgram

/-- The degree-two step anchor program returns the anchor of the placed cuts of the step. -/
theorem degreeTwoStepAnchorProgram_read (step : FieldedCheckerboardStep) :
    degreeTwoStepAnchorProgram.run step = (degreeTwoStepPlacedCutsProgram.run step).1.1 := rfl

/-- The degree-two step contour program returns the contour of the placed cuts of the step. -/
theorem degreeTwoStepContourProgram_read (step : FieldedCheckerboardStep) :
    degreeTwoStepContourProgram.run step = (degreeTwoStepPlacedCutsProgram.run step).1.2 := rfl

/-- The degree-two step root cuts program returns the root cuts of the placed cuts of the step. -/
theorem degreeTwoStepRootCutsProgram_read (step : FieldedCheckerboardStep) :
    degreeTwoStepRootCutsProgram.run step = (degreeTwoStepPlacedCutsProgram.run step).2 := rfl

/-- The placed cuts program reads the original contour of the selected degree-two corner. -/
theorem degreeTwoStepPlacedCutsProgram_run (step : FieldedCheckerboardStep) (dart original : ℕ)
    (selected : step.2.1 = some (0,dart,original)) :
    let state := step.1.1
    let corners := step.1.2.map Prod.fst
    let map := state.1.2.1
    let z := if original ∈ corners then dart else map.1[dart]?.getD 0
    let b := (faceSuccessorTableProgram.run map).idxOf z
    degreeTwoStepPlacedCutsProgram.run step = ((state.1.1[b]?.getD 0,
      degreeTwoContourProgram.run ((map.1,state.1.1),b)),(state.1.1[z]?.getD 0,state.1.1[map.2[z]?.getD 0]?.getD 0)) := by
  let map := step.1.1.1.2.1
  let corners := step.1.2.map Prod.fst
  let picked := step.2.1.getD (0,0,0)
  let z := if decide (corners.idxOf picked.2.2 < corners.length) then picked.2.1 else map.1[picked.2.1]?.getD 0
  simp only [degreeTwoStepPlacedCutsProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    optionIsSome_run,ofFiniteDomain_run,andBoolProgram_run,selectByBool_run,constant_run,mapFramedList_run,
    firstIndexFramedList_run,lessThan_run,lengthFramedList_run,selectFramedListGetD_run]
  change (if (step.2.1.isSome && decide (picked.1 = 0)) = true then
    ((step.1.1.1.1[(faceSuccessorTableProgram.run map).idxOf z]?.getD 0,
      degreeTwoContourProgram.run ((map.1,step.1.1.1.1),(faceSuccessorTableProgram.run map).idxOf z)),
      (step.1.1.1.1[z]?.getD 0,step.1.1.1.1[map.2[z]?.getD 0]?.getD 0)) else ((0,[]),(0,0))) = _
  simp only [picked,selected,Option.isSome_some,Option.getD_some,decide_true,Bool.and_true,ite_true,z,
    decide_eq_true_eq,List.idxOf_lt_length_iff]
  rfl

private theorem successor_index {n : ℕ} (p : Equiv.Perm (Fin n)) (z : Fin n) :
    (numericSuccessorTable p).idxOf z.val = (p.symm z).val := by
  let before := p.symm z
  have inside : before.val < (numericSuccessorTable p).length := by
    rw [numericSuccessorTable_length]
    exact before.isLt
  have exactEntry : (numericSuccessorTable p)[before.val] = z.val := by
    have read := numericSuccessorTable_getD p before
    rw [List.getElem?_eq_getElem inside,Option.getD_some] at read
    exact read.trans (congrArg Fin.val (p.apply_symm_apply z))
  have distinct : (numericSuccessorTable p).Nodup :=
    List.nodup_ofFn.mpr (Fin.val_injective.comp p.injective)
  rw [← exactEntry]
  exact distinct.idxOf_getElem _ _

/-- The printed tour is the old black host predecessor's actual
rotation contour in original names. The current rotation and face
tables use the same original-address crosswalk. -/
theorem degreeTwoStepPlacedCutsProgram_exact {source current : MapCode}
    (currentPlane : current.IsPlane) (origin : Fin current.dartCount → Fin source.dartCount)
    (colour : (current.componentPermutationSystem currentPlane.1).CheckerboardColouring)
    (step : FieldedCheckerboardStep) (dart : Fin current.dartCount)
    (selected : step.2.1 = some (0,dart.val,(origin dart).val))
    (rows : step.1.1.1.2.1 = current.checkerboardMoveRows)
    (addresses : step.1.1.1.1 = List.ofFn (Fin.val ∘ origin))
    (black : (origin dart).val ∈ step.1.2.map Prod.fst ↔ colour.faceColour dart = true) :
    let q := current.rotationPermutation currentPlane.1
    let face := q * current.pairingPermutation currentPlane.1
    let z := if colour.faceColour dart then dart else current.rotation dart
    let b := face.symm z
    degreeTwoStepPlacedCutsProgram.run step = (((origin b).val,
      ((orbitPortList q b).drop 1).map (Fin.val ∘ origin)),((origin z).val,(origin (current.pairing z)).val)) := by
  let q := current.rotationPermutation currentPlane.1
  let face := q * current.pairingPermutation currentPlane.1
  let z := if colour.faceColour dart then dart else current.rotation dart
  let b := face.symm z
  have faceTable : faceSuccessorTableProgram.run current.checkerboardMoveRows = numericSuccessorTable face :=
    faceSuccessorTableProgram_mapCode current
  have start : (if (origin dart).val ∈ step.1.2.map Prod.fst then dart.val
      else current.checkerboardMoveRows.1[dart.val]?.getD 0) = z.val := by
    by_cases ink : colour.faceColour dart = true
    · rw [ite_eq_left (black.mpr ink)]
      simp only [z,ite_eq_left ink]
    · rw [ite_eq_right fun present => ink (black.mp present)]
      simpa only [z,ite_eq_right ink,MapCode.checkerboardMoveRows] using numericSuccessorTable_getD current.rotation dart
  have original (a : Fin current.dartCount) : (List.ofFn (Fin.val ∘ origin))[a.val]?.getD 0 = (origin a).val := by
    simp only [List.getElem?_ofFn,a.isLt,↓reduceDIte,Option.getD_some,Function.comp_apply]
  have mate : current.checkerboardMoveRows.2[z.val]?.getD 0 = (current.pairing z).val :=
    numericSuccessorTable_getD current.pairing z
  dsimp only
  rw [degreeTwoStepPlacedCutsProgram_run step _ _ selected,rows,addresses,faceTable,start,successor_index face z,mate]
  rw [original b,original z,original (current.pairing z),degreeTwoContourProgram_exact currentPlane.1 origin b]

def stepBlackNames : Program FieldedCheckerboardStep (List ℕ) fieldedCheckerboardStepBits L_fieldedDegreeTwoFanClock :=
  (mapFramedList (projectFirst N_fieldedDegreeTwoFanClock Two)).comp ((projectSecond State_fieldedDegreeTwoFanClock Corner_fieldedDegreeTwoFanClock).comp
    (projectFirst (prodBitEncoding State_fieldedDegreeTwoFanClock Corner_fieldedDegreeTwoFanClock) (prodBitEncoding Selected State_fieldedDegreeTwoFanClock)))

/-- Read the retained black-corner COPY incidences in their old
order. A live fringe tree contributes through its own visit row. -/
def degreeTwoStepCornerProgram : Program FieldedCheckerboardStep (List ℕ) fieldedCheckerboardStepBits L_fieldedDegreeTwoFanClock :=
  retainedFramedFilter fieldedCheckerboardStepBits N_fieldedDegreeTwoFanClock degreeTwoStepContourProgram (by
    let corners := stepBlackNames.comp (projectFirst fieldedCheckerboardStepBits N_fieldedDegreeTwoFanClock)
    let name := projectSecond fieldedCheckerboardStepBits N_fieldedDegreeTwoFanClock
    let position := (firstIndexFramedList N_fieldedDegreeTwoFanClock).comp (name.fanout corners)
    exact lessThan.comp (position.fanout ((lengthFramedList N_fieldedDegreeTwoFanClock).comp corners)))

/-- The corner names of a step are the names of its contour that occur as first components of
    `step.1.2`, in contour order. -/
theorem degreeTwoStepCornerProgram_run (step : FieldedCheckerboardStep) :
    degreeTwoStepCornerProgram.run step =
      (degreeTwoStepContourProgram.run step).filter (fun name => decide (name ∈ step.1.2.map Prod.fst)) := by
  simp only [degreeTwoStepCornerProgram,retainedFramedFilter_run,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,lessThan_run,firstIndexFramedList_run,lengthFramedList_run,
    List.idxOf_lt_length_iff,stepBlackNames,mapFramedList_run]
  rfl

end SymPlGH.Record
