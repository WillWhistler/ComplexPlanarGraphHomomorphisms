module

public import SymPlGH.Problem.Fielded.FieldedChronologicalDegreeTwo
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoHostCharts
public import SymPlGH.Source.Map.MapOrbitPortList
/-!
# The two original host controls of a selected degree-two move

The clock row selects the incoming control and the centre.
The old face successor of that centre names the second control.
All three names use the original dart address row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_fieldedDegreeTwoHostControls := natBitEncoding
abbrev Nats := listBitEncoding N_fieldedDegreeTwoHostControls
abbrev State_fieldedDegreeTwoHostControls := numericCheckerboardScheduleStateBits
abbrev Corner_fieldedDegreeTwoHostControls := physicalCornerTurnRowsBits
abbrev FieldedDegreeTwoHostControls.Branch := optionBitEncoding numericCheckerboardPhysicalMoveBits
open FieldedDegreeTwoHostControls
abbrev FieldedDegreeTwoHostControls.Frame := numericDegreeTwoUpdateBits
abbrev History_fieldedDegreeTwoHostControls := listBitEncoding numericCheckerboardEditBits
abbrev Rooted_fieldedDegreeTwoHostControls := numericCheckerboardMoveInputBits

/-- Read the other host control along the old positive face turn
from the selected centre. Both lookups use the original crosswalk. -/
def degreeTwoStepFollowingHostProgram : Program FieldedCheckerboardStep ℕ fieldedCheckerboardStepBits N_fieldedDegreeTwoHostControls := by
  let before := (projectFirst State_fieldedDegreeTwoHostControls Corner_fieldedDegreeTwoHostControls).comp (projectFirst (prodBitEncoding State_fieldedDegreeTwoHostControls Corner_fieldedDegreeTwoHostControls)
      (prodBitEncoding Branch State_fieldedDegreeTwoHostControls))
  let live := (projectFirst Frame History_fieldedDegreeTwoHostControls).comp before
  let originals := (projectFirst Nats Rooted_fieldedDegreeTwoHostControls).comp live
  let map := (projectFirst numericCheckerboardMapBits N_fieldedDegreeTwoHostControls).comp ((projectSecond Nats Rooted_fieldedDegreeTwoHostControls).comp live)
  let centre := (projectFirst N_fieldedDegreeTwoHostControls N_fieldedDegreeTwoHostControls).comp degreeTwoStepRootCutsProgram
  let localDart := (firstIndexFramedList N_fieldedDegreeTwoHostControls).comp (centre.fanout originals)
  let turn := (selectFramedListGetD N_fieldedDegreeTwoHostControls 0).comp (localDart.fanout (faceSuccessorTableProgram.comp map))
  exact (selectFramedListGetD N_fieldedDegreeTwoHostControls 0).comp (turn.fanout originals)

/-- The following host program reads the original host after the centre of the degree-two move. -/
theorem degreeTwoStepFollowingHostProgram_run (step : FieldedCheckerboardStep) :
    let originals := step.1.1.1.1
    let map := step.1.1.1.2.1
    let centre := (degreeTwoStepRootCutsProgram.run step).1
    let localDart := originals.idxOf centre
    let after := (faceSuccessorTableProgram.run map)[localDart]?.getD 0
    degreeTwoStepFollowingHostProgram.run step = originals[after]?.getD 0 := by
  simp only [degreeTwoStepFollowingHostProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,firstIndexFramedList_run,selectFramedListGetD_run]

/-- On the old original frame this is precisely the next black
host turn of the selected central corner, with its standing name. -/
theorem degreeTwoStepFollowingHostProgram_exact {source current : MapCode} {well : source.WellFormed}
    {valid : current.WellFormed} {origin : Fin current.dartCount → Fin source.dartCount}
    (step : FieldedCheckerboardStep) (d : Fin current.dartCount)
    (centre : (degreeTwoStepRootCutsProgram.run step).1 = (origin d).val)
    (rows : step.1.1.1.2.1 = current.checkerboardMoveRows)
    (read : source.CheckerboardForestRead well step.1.1 current valid origin)
    (aligned : step.1.1.1.1.length = current.dartCount) (distinct : step.1.1.1.1.Nodup) :
    degreeTwoStepFollowingHostProgram.run step = (origin (current.faceRotation d)).val := by
  let names := step.1.1.1.1
  have within : d.val < names.length := Nat.lt_of_lt_of_eq d.isLt aligned.symm
  have number : names[d.val] = (origin d).val := by
    have readName := (read.address d).symm
    rw [List.getElem?_eq_getElem within,Option.getD_some] at readName
    exact readName
  have index : names.idxOf (origin d).val = d.val :=
    number ▸ distinct.idxOf_getElem d.val within
  rw [degreeTwoStepFollowingHostProgram_run]
  change names[((faceSuccessorTableProgram.run step.1.1.1.2.1)[names.idxOf
    (degreeTwoStepRootCutsProgram.run step).1]?.getD 0)]?.getD 0 = _
  rw [centre,index,rows]
  change names[((faceSuccessorTableProgram.run (numericCheckerboardTables current))[d.val]?.getD 0)]?.getD 0 = _
  rw [faceSuccessorTableProgram_mapCode,numericSuccessorTable_getD]
  exact (read.address _).symm

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev Input_fieldedDegreeTwoHostControls := FieldedEvenEdgefulInput R
abbrev FieldedDegreeTwoHostControls.source (x : Input_fieldedDegreeTwoHostControls R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input_fieldedDegreeTwoHostControls R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  fieldedEvenCheckerboardStepProgram degreeTwoStepAnchorProgram degreeTwoStepRootCutsProgram

end SymPlGH.Record
