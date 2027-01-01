module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardChronologicalCut
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Pay the clock and the retirement entry of each selected step

The retirement key is the length of the old history. Reading that
key in the next history gives the exact new entry. The original
dart partition certifies all retained and retired addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.TwoSorted

abbrev N_fieldedCheckerboardChronologicalEdit := natBitEncoding
abbrev Edit_fieldedCheckerboardChronologicalEdit := numericCheckerboardEditBits
abbrev History_fieldedCheckerboardChronologicalEdit := listBitEncoding Edit_fieldedCheckerboardChronologicalEdit
abbrev FieldedCheckerboardChronologicalEdit.Frame := numericDegreeTwoUpdateBits
open FieldedCheckerboardChronologicalEdit
abbrev State_fieldedCheckerboardChronologicalEdit := numericCheckerboardScheduleStateBits
abbrev FieldedCheckerboardChronologicalEdit.Start := prodBitEncoding State_fieldedCheckerboardChronologicalEdit physicalCornerTurnRowsBits
abbrev FieldedCheckerboardChronologicalEdit.Move := optionBitEncoding numericCheckerboardPhysicalMoveBits
abbrev FieldedCheckerboardChronologicalEdit.End := prodBitEncoding Move State_fieldedCheckerboardChronologicalEdit

/-- Read the retirement clock and entry from the two actual state
histories. An absent entry is represented explicitly. -/
def fieldedCheckerboardStepEditProgram : Program FieldedCheckerboardStep (ℕ × Option NumericCheckerboardEdit)
    fieldedCheckerboardStepBits (prodBitEncoding N_fieldedCheckerboardChronologicalEdit (optionBitEncoding Edit_fieldedCheckerboardChronologicalEdit)) :=
  let readHistory := projectSecond Frame History_fieldedCheckerboardChronologicalEdit
  let before := (projectFirst State_fieldedCheckerboardChronologicalEdit physicalCornerTurnRowsBits).comp (projectFirst Start End)
  let after := (projectSecond Move State_fieldedCheckerboardChronologicalEdit).comp (projectSecond Start End)
  let clock := (lengthFramedList Edit_fieldedCheckerboardChronologicalEdit).comp (readHistory.comp before)
  clock.fanout ((selectOptionalFramedList Edit_fieldedCheckerboardChronologicalEdit).comp (clock.fanout (readHistory.comp after)))

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev Input_fieldedCheckerboardChronologicalEdit := FieldedEvenEdgefulInput R
abbrev FieldedCheckerboardChronologicalEdit.source (x : Input_fieldedCheckerboardChronologicalEdit R) := publicBlockFaceMap x.val.val.graph
abbrev FieldedCheckerboardChronologicalEdit.trace (x : Input_fieldedCheckerboardChronologicalEdit R) := (fieldedEvenCheckerboardTraceProgram R).run x
private abbrev prefixAt (x : Input_fieldedCheckerboardChronologicalEdit R) (clock : ℕ) :=
  fieldedEvenCheckerboardSchedulePrefix R x (List.replicate clock ())

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  numericCheckerboardScheduleAdvance

/-- There is a next printed cut on every live successor. At the
last row its successor is exactly the full terminal schedule. -/
theorem fieldedEvenCheckerboardTraceProgram_after (x : Input_fieldedCheckerboardChronologicalEdit R) (plane : (source R x).IsPlane)
    (clock : ℕ) (active : clock < (trace R x).length) :
    let step := (trace R x).get ⟨clock,active⟩
    (∃ later : clock+1 < (trace R x).length,
      ∃ _C : FieldedCheckerboardCutRead (source R x) plane.1 ((trace R x).get ⟨clock+1,later⟩),
        step.2.2 = ((trace R x).get ⟨clock+1,later⟩).1.1) ∨
    (clock+1 = (trace R x).length ∧ step.2.2 = (fieldedEvenCheckerboardScheduleProgram R).run x ∧
      step.2.2.1 = ([],(([],[]),0))) := by
  by_cases later : clock+1 < (trace R x).length
  · obtain ⟨C⟩ := fieldedEvenCheckerboardTraceProgram_cut R x plane (clock+1) later
    exact Or.inl ⟨later,C,fieldedEvenCheckerboardTraceProgram_successors R x plane later⟩
  · have terminal : clock+1 = (trace R x).length := Nat.le_antisymm active (Nat.le_of_not_gt later)
    let step := (trace R x).get ⟨clock,active⟩
    have reaches : step.2.2 = (fieldedEvenCheckerboardScheduleProgram R).run x := by
      rw [show step.2.2 = prefixAt R x (clock+1) from
        (fieldedEvenCheckerboardTraceProgram_prefixes R x plane clock active).2,terminal]
      exact fieldedEvenCheckerboardTraceProgram_terminal R x plane
    refine Or.inr ⟨terminal,reaches,?_⟩
    change step.2.2.1 = _
    rw [reaches]
    exact (fieldedEvenCheckerboardScheduleProgram_terminates R x plane).1

end SymPlGH.Record
