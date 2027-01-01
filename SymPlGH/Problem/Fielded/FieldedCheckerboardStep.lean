module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardPrefixProgram
public import SymPlGH.Problem.BlackFace.BlackFaceCheckerboardDartRows
public import SymPlGH.Source.Numeric.NumericCheckerboardPhysicalBranch

/-!
# One numbered physical step from the official marked input

The step presents the old map, its original corner addresses, the
chosen physical move and the resulting map in a single record.
The branch uses the original face colour at the selected dart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev StateBits_fieldedCheckerboardStep := numericCheckerboardScheduleStateBits
abbrev CornerBits := physicalCornerTurnRowsBits
abbrev MoveBits := optionBitEncoding numericCheckerboardPhysicalMoveBits
abbrev ColourBits := listBitEncoding boolBitEncoding
abbrev StartBits := prodBitEncoding StateBits_fieldedCheckerboardStep CornerBits

/-- Keep the exact old rotation and address tables with the chosen
branch and the resulting state. -/
abbrev FieldedCheckerboardStep :=
  (NumericCheckerboardScheduleState × List PhysicalCornerTurnRow) ×
    (Option NumericCheckerboardPhysicalMove × NumericCheckerboardScheduleState)

/-- The bit encoding of `FieldedCheckerboardStep`. -/
abbrev fieldedCheckerboardStepBits : BitEncoding FieldedCheckerboardStep :=
  prodBitEncoding StartBits (prodBitEncoding MoveBits StateBits_fieldedCheckerboardStep)

def originalColoursProgram : Program (FieldedEvenEdgefulInput R) (List Bool)
    (fieldedEvenEdgefulInputBits R) ColourBits := by
  let source := (seededCheckerboardMapProgram.restrictInput (predicate := HasEvenCheckerboardLaw R)).comp
    (fieldedEvenCheckerboardSeedProgram R)
  let map := (projectFirst checkerboardMapBits natBitEncoding).comp source
  let rows := (projectSecond boolBitEncoding checkerboardDartRowBits).comp
    (numberedCheckerboardDartRowsProgram.comp map)
  exact (mapFramedList (projectSecond natBitEncoding boolBitEncoding)).comp rows

private theorem originalColoursProgram_exact (input : FieldedEvenEdgefulInput R) :
    let original := publicBlockFaceMap input.val.val.graph
    (originalColoursProgram R).run input = List.ofFn (computedCheckerboardBit original) := by
  simp only [originalColoursProgram,Program.comp_run,Program.restrictInput_run,
    projectFirst_run,projectSecond_run,mapFramedList_run,seededCheckerboardMapProgram_exact,
    numberedCheckerboardDartRowsProgram_exact,List.map_ofFn,fieldedEvenCheckerboardSeedProgram_source]
  rfl

/-- The selected step uses the same computed prefix for the
geometric corner rows and for the state transition. -/
def fieldedEvenCheckerboardStepProgram :
    Program (FieldedEvenEdgefulInput R × List Unit) FieldedCheckerboardStep
      (fieldedCheckerboardClockBits R) fieldedCheckerboardStepBits := by
  let start := fieldedEvenCheckerboardPrefixCornerProgram R
  let old := (projectFirst StateBits_fieldedCheckerboardStep CornerBits).comp start
  let cut := (projectFirst numericDegreeTwoUpdateBits (listBitEncoding numericCheckerboardEditBits)).comp old
  let colour := (originalColoursProgram R).comp
    (projectFirst (fieldedEvenEdgefulInputBits R) (listBitEncoding unitBitEncoding))
  let branch := numericCheckerboardPhysicalBranchProgram.comp (cut.fanout colour)
  let after := numericCheckerboardScheduleTickProgram.comp
    (old.fanout (constant (fieldedCheckerboardClockBits R) unitBitEncoding ()))
  exact start.fanout (branch.fanout after)

/-- The step program computes the numbered physical step after the used clock ticks. -/
theorem fieldedEvenCheckerboardStepProgram_exact (input : FieldedEvenEdgefulInput R) (used : List Unit)
    (fits : used.length ≤ (publicBlockFaceMap input.val.val.graph).dartCount) :
    let original := publicBlockFaceMap input.val.val.graph
    let old := fieldedEvenCheckerboardSchedulePrefix R input used
    let colours := List.ofFn (computedCheckerboardBit original)
    (fieldedEvenCheckerboardStepProgram R).run (input,used) =
      ((old,physicalCornerTurnProgram.run ((numericCheckerboardTables original,old.1.2.1),old.1.1)),
        (numericCheckerboardPhysicalBranchProgram.run (old.1,colours),
          fieldedEvenCheckerboardSchedulePrefix R input (used ++ [()]))) := by
  simp only [fieldedEvenCheckerboardStepProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,constant_run,fieldedEvenCheckerboardPrefixCornerProgram_exact R input used fits,
    originalColoursProgram_exact]
  unfold fieldedEvenCheckerboardSchedulePrefix
  rw [stateAfter_append_singleton]

/-- The next operation is legal on the same live drawing whose
printed address and corner rows the step presents. -/
theorem fieldedEvenCheckerboardStepProgram_selects (input : FieldedEvenEdgefulInput R) (used : List Unit)
    (plane : (publicBlockFaceMap input.val.val.graph).IsPlane)
    (fits : used.length ≤ (publicBlockFaceMap input.val.val.graph).dartCount)
    {current : MapCode} (currentPlane : current.IsPlane)
    (origin : Fin current.dartCount → Fin (publicBlockFaceMap input.val.val.graph).dartCount)
    (rows : (fieldedEvenCheckerboardSchedulePrefix R input used).1.2.1 = current.checkerboardMoveRows)
    (read : (publicBlockFaceMap input.val.val.graph).CheckerboardForestRead plane.1
      (fieldedEvenCheckerboardSchedulePrefix R input used) current currentPlane.1 origin)
    (root : Fin current.dartCount)
    (rootRead : root.val = (fieldedEvenCheckerboardSchedulePrefix R input used).1.2.2) :
    ∃ (colour : (current.componentPermutationSystem currentPlane.1).CheckerboardColouring)
      (dart : Fin current.dartCount) (tag : Fin 5),
      ((fieldedEvenCheckerboardStepProgram R).run (input,used)).2.1 = some (tag,dart.val,(origin dart).val) ∧
      (current.componentPermutationSystem currentPlane.1).PhysicalMoveAt colour root dart tag := by
  let original := publicBlockFaceMap input.val.val.graph
  let old := fieldedEvenCheckerboardSchedulePrefix R input used
  let seeded := ((fieldedEvenCheckerboardSeedProgram R).run input).val
  let colours := List.ofFn (computedCheckerboardBit original)
  obtain ⟨colour,inherit⟩ := fieldedEvenCheckerboardSchedulePrefix_read_colours R input plane used
    currentPlane origin rows read
  obtain ⟨kind,number,bound,selected,eligible⟩ :=
    current.numericCheckerboardMoveSelector_total currentPlane colour root
  let d : Fin current.dartCount := ⟨number,bound⟩
  let tag := checkerboardPhysicalMoveKind kind (colour.faceColour d)
  refine ⟨colour,d,tag,?_,(current.componentPermutationSystem currentPlane.1).physicalMoveAt_of_eligible
    colour kind eligible⟩
  have same : old.1.2 = (current.checkerboardMoveRows,root.val) := Prod.ext rows rootRead.symm
  have originalDart : old.1.1[d.val]?.getD 0 = (origin d).val := (read.address d).symm
  have paletteBit : colours[(origin d).val]?.getD false =
      (publicBlockCheckerboardColouring input.val.val.graph plane.1 seeded.success).faceColour (origin d) := by
    have fitsOriginal : (origin d).val < original.dartCount := (origin d).isLt
    simp only [colours,List.getElem?_ofFn,fitsOriginal,↓reduceDIte,Option.getD_some]
    rfl
  rw [fieldedEvenCheckerboardStepProgram_exact R input used fits]
  change numericCheckerboardPhysicalBranchProgram.run (old.1,colours) = _
  rw [numericCheckerboardPhysicalBranchProgram_run,same,selected]
  change some (numericCheckerboardPhysicalMoveProgram.run ((kind,d.val),old.1.1,colours)) = _
  rw [numericCheckerboardPhysicalMoveProgram_run,originalDart,paletteBit,← (inherit d).2]

end SymPlGH.Record
