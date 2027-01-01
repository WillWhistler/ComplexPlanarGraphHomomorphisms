module

public import SymPlGH.Problem.Fielded.FieldedDegreeTwoFanClock
public import SymPlGH.Source.Checkerboard.CheckerboardTrackSeparation

/-!
# The paid contour and black corners at an original-input degree-two step
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Source.Permutation SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev FieldedDegreeTwoOfficialFan.code (input : FieldedEvenEdgefulInput R) := publicBlockFaceMap input.val.val.graph
open FieldedDegreeTwoOfficialFan
abbrev FieldedDegreeTwoOfficialFan.prefixState (input : FieldedEvenEdgefulInput R) (clock : List Unit) :=
  fieldedEvenCheckerboardSchedulePrefix R input clock

attribute [local irreducible] degreeTwoStepAnchorProgram degreeTwoStepContourProgram degreeTwoStepRootCutsProgram
  degreeTwoStepPlacedCutsProgram fieldedEvenCheckerboardStepProgram

set_option maxHeartbeats 300000 in
/-- The numbered step of the official core instance supplies its
original contour and its retained black-corner subsequence. The
last contour entry gives the flag at the retained counit. -/
theorem fieldedEvenCheckerboardStepProgram_degreeTwoRows
    (input : FieldedEvenEdgefulInput R) (plane : (code R input).IsPlane) (used : List Unit)
    (fits : used.length ≤ (code R input).dartCount)
    {current : MapCode} (currentPlane : current.IsPlane)
    (origin : Fin current.dartCount → Fin (code R input).dartCount)
    (rows : (prefixState R input used).1.2.1 = current.checkerboardMoveRows)
    (read : (code R input).CheckerboardForestRead plane.1 (prefixState R input used) current currentPlane.1 origin)
    (dart : Fin current.dartCount)
    (picked : numericCheckerboardMoveSelectorProgram.run (prefixState R input used).1.2 = some (0,dart.val)) :
    let step := (fieldedEvenCheckerboardStepProgram R).run (input,used)
    ∃ colour : (current.componentPermutationSystem currentPlane.1).CheckerboardColouring,
      let q := current.rotationPermutation currentPlane.1
      let face := q * current.pairingPermutation currentPlane.1
      let z := if colour.faceColour dart then dart else current.rotation dart
      let b := face.symm z
      let fan := (orbitPortList q b).drop 1
      let printed := degreeTwoStepContourProgram.run step
      step.2.1 = some (0,dart.val,(origin dart).val) ∧
        degreeTwoStepAnchorProgram.run step = (origin b).val ∧
        computedCheckerboardBit (code R input) (origin b) = true ∧
        degreeTwoStepRootCutsProgram.run step = ((origin z).val,(origin (current.pairing z)).val) ∧
        printed = fan.map (Fin.val ∘ origin) ∧
        degreeTwoStepCornerProgram.run step = (fan.filter colour.faceColour).map (Fin.val ∘ origin) ∧
        ∃ h : fan ≠ [], fan.getLast h = current.pairing (face.symm b) := by
  let old := prefixState R input used
  let step := (fieldedEvenCheckerboardStepProgram R).run (input,used)
  let original := code R input
  obtain ⟨colour,inherited⟩ := fieldedEvenCheckerboardSchedulePrefix_read_colours R input plane used
    currentPlane origin rows read
  obtain ⟨aligned,partition,_⟩ := fieldedEvenCheckerboardSchedulePrefix_history R input plane used
  have count : old.1.1.length = current.dartCount := by
    change old.1.1.length = old.1.2.1.1.length at aligned
    rwa [rows,numericSuccessorTable_length] at aligned
  have distinct := read.origin_injective count partition
  have first : step.1.1 = old := by
    simp only [step,fieldedEvenCheckerboardStepProgram_exact R input used fits,old,prefixState]
  have selected : step.2.1 = some (0,dart.val,(origin dart).val) := by
    simp only [step,fieldedEvenCheckerboardStepProgram_exact R input used fits]
    rw [numericCheckerboardPhysicalBranchProgram_run,picked]
    change some (numericCheckerboardPhysicalMoveProgram.run
      ((0,dart.val),old.1.1,List.ofFn (computedCheckerboardBit original))) = _
    rw [numericCheckerboardPhysicalMoveProgram_run,← read.address dart]
    rfl
  have origins : step.1.1.1.1 = List.ofFn (Fin.val ∘ origin) := by
    rw [first]
    apply List.ext_getElem
    · rw [List.length_ofFn,count]
    · intro i h₁ h₂
      have live : i < current.dartCount := by simpa only [List.length_ofFn] using h₂
      have entry := read.address ⟨i,live⟩
      change (origin ⟨i,live⟩).val = old.1.1[i]?.getD 0 at entry
      rw [List.getElem?_eq_getElem h₁,Option.getD_some] at entry
      simpa only [List.getElem_ofFn,Function.comp_apply] using entry.symm
  have corners : step.1.2 =
      (List.finRange current.dartCount).flatMap (fun d => if h : colour.faceColour d = true then
        [((origin d).val,
          (origin (checkerboardCornerRootTurn colour ⟨d,h⟩).val).val,
          (origin (checkerboardCornerHostTurn colour ⟨d,h⟩).val).val)] else []) := by
    simp only [step,fieldedEvenCheckerboardStepProgram_exact R input used fits]
    rw [rows]
    exact physicalCornerTurnProgram_exact colour read count (fun d => (inherited d).2)
  have isBlack (x : Fin current.dartCount) :
      (origin x).val ∈ step.1.2.map Prod.fst ↔ colour.faceColour x = true := by
    rw [corners,List.map_flatMap,List.mem_flatMap]
    constructor
    · rintro ⟨d,_,present⟩
      split at present
      · have same : (origin x).val = (origin
          d).val := by simpa only [List.map_cons, List.map_nil, List.mem_singleton] using present
        have := distinct (Fin.ext same)
        exact this.symm ▸ ‹colour.faceColour d = true›
      · simp at present
    · intro ink
      exact ⟨x,List.mem_finRange x,by simp only [dite_eq_left ink,List.map_cons,List.map_nil,List.mem_singleton]⟩
  let z := if colour.faceColour dart then dart else current.rotation dart
  let face := current.rotationPermutation currentPlane.1 * current.pairingPermutation currentPlane.1
  let b := face.symm z
  have blackZ : colour.faceColour z = true := by
    by_cases ink : colour.faceColour dart = true
    · simp only [z,ite_eq_left ink,ink]
    · have flip := colour.colour_at_next_vertex dart
      change colour.faceColour (current.rotation dart) = !(colour.faceColour dart) at flip
      have white : colour.faceColour dart = false := Bool.eq_false_of_not_eq_true ink
      simpa only [z,ite_eq_right ink,white,Bool.not_false] using flip
  have blackB : colour.faceColour b = true := by
    have around := colour.colourAtFace b
    change colour.faceColour (face b) = colour.faceColour b at around
    rw [Equiv.apply_symm_apply] at around
    exact around.symm.trans blackZ
  have originalBlack : computedCheckerboardBit (code R input) (origin b) = true :=
    (inherited b).2.symm.trans blackB
  have placedCuts := degreeTwoStepPlacedCutsProgram_exact currentPlane origin colour step dart selected
    (by rw [first]; exact rows) origins (isBlack dart)
  have anchor : degreeTwoStepAnchorProgram.run step = (origin b).val := by
    rw [degreeTwoStepAnchorProgram_read,placedCuts]
  have contour : degreeTwoStepContourProgram.run step = ((orbitPortList (current.rotationPermutation currentPlane.1)
      b).drop 1).map
      (Fin.val ∘ origin) := by
    rw [degreeTwoStepContourProgram_read,placedCuts]
  have sites : degreeTwoStepRootCutsProgram.run step = ((origin z).val,(origin (current.pairing z)).val) := by
    rw [degreeTwoStepRootCutsProgram_read,placedCuts]
  refine ⟨colour,selected,anchor,originalBlack,sites,contour,?_,(degreeTwoContour_lastFlag read colour z blackZ).2.1⟩
  rw [degreeTwoStepCornerProgram_run,contour,List.filter_map]
  congr 1
  apply List.filter_congr
  intro d _
  change decide ((origin d).val ∈ step.1.2.map Prod.fst) = colour.faceColour d
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,isBlack]

end SymPlGH.Record
