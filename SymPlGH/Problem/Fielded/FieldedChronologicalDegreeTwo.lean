module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardChronologicalEdit
public import SymPlGH.Problem.Fielded.FieldedDegreeTwoBlackSuccessor

/-!
# Place a printed degree-two cut between consecutive frames

The black corner may be the other dart of the selected centre.
The root, marked host anchor and next frame are read from the
same printed step, in the same original numbering.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

namespace FieldedCheckerboardCutRead

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  (C : FieldedCheckerboardCutRead source well step)

/-- A step with physical tag zero is a degree-two step. -/
theorem degree_two_kind (tag : C.physicalTag = 0) : C.kind = 0 := by
  change checkerboardPhysicalMoveKind C.kind (C.colour.faceColour C.dart) = 0 at tag
  generalize C.kind = k at tag ⊢
  generalize C.colour.faceColour C.dart = bit at tag
  fin_cases k <;> cases bit <;> simp_all [checkerboardPhysicalMoveKind]

end FieldedCheckerboardCutRead

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev FieldedChronologicalDegreeTwo.Input := FieldedEvenEdgefulInput R
open FieldedChronologicalDegreeTwo
abbrev FieldedChronologicalDegreeTwo.source (x : Input R) := publicBlockFaceMap x.val.val.graph
abbrev FieldedChronologicalDegreeTwo.trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x
private abbrev prefixAt (x : Input R) (clock : ℕ) :=
  fieldedEvenCheckerboardSchedulePrefix R x (List.replicate clock ())

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  fieldedEvenCheckerboardStepProgram degreeTwoStepAnchorProgram degreeTwoStepRootCutsProgram

/-- The marked host control belongs to the selected original
retirement word. The new rooted map is exactly the map printed
by the next clock row, with the original crosswalk of that map. -/
theorem fieldedEvenCheckerboardTraceProgram_degreeTwoPlacement (x : Input R) (plane : (source R x).IsPlane)
    (clock : ℕ) (active : clock < (trace R x).length)
    (C : FieldedCheckerboardCutRead (source R x) plane.1 ((trace R x).get ⟨clock,active⟩))
    (tag : C.physicalTag = 0) :
    let step := (trace R x).get ⟨clock,active⟩
    ∃ M : (C.current.componentPermutationSystem C.plane.1).DegreeTwoCut,
      M.colouring.faceColour M.dart = true ∧
      degreeTwoStepRootCutsProgram.run step = ((C.origin M.dart).val,(C.origin M.firstMate).val) ∧
      degreeTwoStepAnchorProgram.run step = (C.origin M.secondMate).val ∧
      computedCheckerboardBit (source R x) (C.origin M.secondMate) = true ∧
      (C.origin M.secondMate).val ∈ C.retiredDarts ∧
      step.2.2.1 = (M.originalIndices.map (fun i => step.1.1.1.1[i]?.getD 0),
        (M.numberedAfter.checkerboardMoveRows,(M.number M.afterRoot).val)) ∧
      ∃ later : clock+1 < (trace R x).length,
        ∃ next : FieldedCheckerboardCutRead (source R x) plane.1 ((trace R x).get ⟨clock+1,later⟩),
          step.2.2 = ((trace R x).get ⟨clock+1,later⟩).1.1 ∧
          next.current = M.numberedAfter := by
  let step := (trace R x).get ⟨clock,active⟩
  let used := List.replicate clock ()
  let old := prefixAt R x clock
  have atStep : step = (fieldedEvenCheckerboardStepProgram R).run (x,used) :=
    fieldedEvenCheckerboardTraceProgram_at R x clock active
  have atOld : step.1.1 = old := (fieldedEvenCheckerboardTraceProgram_prefixes R x plane clock active).1
  have fits : used.length ≤ (source R x).dartCount := by
    simp only [used,List.length_replicate]
    exact active.le.trans ((fieldedEvenCheckerboardTraceProgram_length R x plane).le.trans (Nat.div_le_self ..))
  have two : C.kind = 0 := C.degree_two_kind tag
  have oldRows : old.1.2.1 = C.current.checkerboardMoveRows := atOld ▸ C.rows
  have oldRoot : old.1.2.2 = C.root.val := atOld ▸ C.rootRead.symm
  have oldForest : (source R x).CheckerboardForestRead plane.1 old C.current C.plane.1 C.origin :=
    atOld ▸ C.forest
  have picked : numericCheckerboardMoveSelectorProgram.run old.1.2 = some (0,C.dart.val) := by
    rw [← atOld,← two]
    exact C.picked
  obtain ⟨colour,_,anchor,origBlack,sites,_,_,_⟩ :=
    fieldedEvenCheckerboardStepProgram_degreeTwoRows R x plane used fits C.plane C.origin
      oldRows oldForest C.dart picked
  obtain ⟨legal,successor⟩ := fieldedEvenCheckerboardStepProgram_degreeTwoBlackSuccessor R x used fits
    C.plane colour oldRows C.root C.dart oldRoot picked
  let z := if colour.faceColour C.dart then C.dart else C.current.rotation C.dart
  let system := C.current.componentPermutationSystem C.plane.1
  let M : system.DegreeTwoCut := ⟨C.root,z,colour,legal⟩
  have ink : colour.faceColour z = true := by
    by_cases ink : colour.faceColour C.dart = true
    · simp only [z,ite_eq_left ink,ink]
    · have turn := colour.colour_at_next_vertex C.dart
      change colour.faceColour (C.current.rotation C.dart) = !colour.faceColour C.dart at turn
      simpa only [z,ite_eq_right ink,Bool.eq_false_of_not_eq_true ink,Bool.not_false] using turn
  have oldHost : ((C.current.rotationPermutation C.plane.1 * C.current.pairingPermutation C.plane.1).symm z) =
      M.secondMate := M.previousBlackChart_eq_secondMate
  change degreeTwoStepAnchorProgram.run ((fieldedEvenCheckerboardStepProgram R).run (x,used)) =
    (C.origin ((C.current.rotationPermutation C.plane.1 * C.current.pairingPermutation C.plane.1).symm z)).val at anchor
  rw [oldHost,← atStep] at anchor
  change computedCheckerboardBit (source R x)
    (C.origin ((C.current.rotationPermutation C.plane.1 * C.current.pairingPermutation C.plane.1).symm z)) =
        true at origBlack
  rw [oldHost] at origBlack
  change degreeTwoStepRootCutsProgram.run ((fieldedEvenCheckerboardStepProgram R).run (x,used)) =
    ((C.origin M.dart).val,(C.origin M.firstMate).val) at sites
  rw [← atStep] at sites
  have degree : system.DegreeTwoMove C.root C.dart := by
    have valid := C.eligible
    rw [two] at valid
    exact valid
  have mark : (C.origin M.secondMate).val ∈ C.retiredDarts := by
    have paired : ∀ d, C.origin (C.current.pairing d) = (source R x).pairing (C.origin d) := by
      let seeded := ((fieldedEvenCheckerboardSeedProgram R).run x).val
      let originalColour := publicBlockCheckerboardColouring x.val.val.graph plane.1 seeded.success
      have pair : NumericCheckerboardOriginalPairing (numericSuccessorTable (source R x).pairing) step.1.1 :=
        atOld.symm ▸ ((source R x).numericCheckerboardSchedulePrefix_continuation plane originalColour
          seeded.seed.val used).2
      exact (source R x).checkerboardForest_mate_read step.1.1 C.current C.origin C.forest.address C.rows pair
    have second : M.secondMate = C.current.pairing (C.current.rotation z) := rfl
    have raw : C.otherDart = C.current.rotation C.dart := by simp [FieldedCheckerboardCutRead.otherDart,two]
    rw [FieldedCheckerboardCutRead.retiredDarts,raw,MapCode.checkerboardOriginalPairWord,second,paired]
    by_cases black : colour.faceColour C.dart = true
    · simp [z,black]
    · rw [show z = C.current.rotation C.dart from ite_eq_right black,
        show C.current.rotation (C.current.rotation C.dart) = C.dart from degree.1.second_to_first]
      simp
  have exactNext : step.2.2.1 =
      (M.originalIndices.map (fun i => step.1.1.1.1[i]?.getD 0),
        (M.numberedAfter.checkerboardMoveRows,(M.number M.afterRoot).val)) := by
    rw [atOld,atStep]
    exact successor
  refine ⟨M,ink,sites,anchor,origBlack,mark,exactNext,?_⟩
  rcases fieldedEvenCheckerboardTraceProgram_after R x plane clock active with ⟨later,next,link⟩ | ⟨_,_,last⟩
  · have rows : step.2.2.1.2.1 = next.current.checkerboardMoveRows :=
      (congrArg (fun s : NumericCheckerboardScheduleState => s.1.2.1) link).trans next.rows
    rw [exactNext] at rows
    exact ⟨later,next,link,(checkerboardMoveRows_injective rows).symm⟩
  · have blank := congrArg (fun s : NumericDegreeTwoUpdate => s.2.1.1.length) last
    change step.2.2.1.2.1.1.length = 0 at blank
    rw [exactNext,numericSuccessorTable_length] at blank
    have positive := Nat.zero_lt_of_lt (M.number M.afterRoot).isLt
    exact (Nat.ne_of_gt positive blank).elim

end SymPlGH.Record
