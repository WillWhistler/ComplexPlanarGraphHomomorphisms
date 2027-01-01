module

public import SymPlGH.Problem.Cyclic.CyclicMarkTagProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedWordLabelWriter
public import SymPlGH.Problem.SplitInsertionParityProgram

/-!
# Local words and closed cyclic queries

The original plane graph is passed through. One degree read and one
word pass write the full cyclic tag record on both shores.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.CyclicTaggedInput

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical

variable {l r period : ℕ} {P : Presentation l r} {R : ResiduePalette P}

abbrev WordRowsBits_cyclicClosedQuery (size : ℕ) := listBitEncoding (listBitEncoding (finBitEncoding size))

def writeTagRecord (positive : 0 < period)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (leftUnit : Fin P.leftFields.length) (rightUnit : Fin P.rightFields.length) :
    Program (FieldedInput P) (CyclicInstanceRecord P period)
      (fieldedInputBits P) (cyclicInstanceRecordBits P period) := by
  let L := WordRowsBits_cyclicClosedQuery P.leftFields.length
  let S := WordRowsBits_cyclicClosedQuery P.rightFields.length
  let N := listBitEncoding natBitEncoding
  let graph := fieldedGraphProgram P
  let marked := (projectSecond publicInputBits (prodBitEncoding L S)).comp (typedWordRecordProgram P)
  let degrees := splitDegreeRowsProgram.comp graph
  let left := (cyclicTaggedRowsProgram R.left_grade leftUnit positive R.leftPositive leftDivides).comp
    (((projectFirst L S).comp marked).fanout ((projectFirst N N).comp degrees))
  let right := (cyclicTaggedRowsProgram R.right_grade rightUnit positive R.rightPositive rightDivides).comp
    (((projectSecond L S).comp marked).fanout ((projectSecond N N).comp degrees))
  exact graph.fanout (left.fanout right)

theorem writeTagRecord_run (positive : 0 < period)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (leftUnit : Fin P.leftFields.length) (rightUnit : Fin P.rightFields.length)
    (left_grade : R.left_grade leftUnit = 0) (right_grade : R.right_grade rightUnit = 0)
    (input : ResidueInput R) :
    (writeTagRecord positive leftDivides rightDivides leftUnit rightUnit).run input.val =
      (ofLocal positive leftDivides rightDivides leftUnit rightUnit left_grade right_grade input).record := by
  change (input.val.graph,
    (cyclicTaggedRowsProgram R.left_grade leftUnit positive R.leftPositive leftDivides).run
      (List.ofFn input.val.leftMarks,(splitDegreeRowsProgram.run input.val.graph).1),
    (cyclicTaggedRowsProgram R.right_grade rightUnit positive R.rightPositive rightDivides).run
      (List.ofFn input.val.rightMarks,(splitDegreeRowsProgram.run input.val.graph).2)) = _
  rw [splitDegreeRowsProgram_run,cyclicTaggedRowsProgram_run,cyclicTaggedRowsProgram_run]
  rfl

/-- Encode the exact lift of any legal local word, including empty rows. -/
def ofLocalProgram (positive : 0 < period)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (leftUnit : Fin P.leftFields.length) (rightUnit : Fin P.rightFields.length)
    (left_grade : R.left_grade leftUnit = 0) (right_grade : R.right_grade rightUnit = 0) :
    Program (ResidueInput R) (CyclicTaggedInput R period) (residueInputBits R) (bits R period) := by
  let lift := ofLocal positive leftDivides rightDivides leftUnit rightUnit left_grade right_grade
  exact Program.ofPolytime _ _ lift (by
    apply PolytimeComputable.transport_encoding (inputMap := Subtype.val)
      (raw := (writeTagRecord positive leftDivides rightDivides leftUnit rightUnit).polytime)
    · intro _; rfl
    · intro input
      rw [writeTagRecord_run positive leftDivides rightDivides leftUnit rightUnit left_grade right_grade input]
      rfl)

/-- Running `ofLocalProgram` on `input` returns `ofLocal positive leftDivides rightDivides leftUnit
    rightUnit left_grade right_grade input`. -/
@[simp] theorem ofLocalProgram_run (positive : 0 < period)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (leftUnit : Fin P.leftFields.length) (rightUnit : Fin P.rightFields.length)
    (left_grade : R.left_grade leftUnit = 0) (right_grade : R.right_grade rightUnit = 0)
    (input : ResidueInput R) :
    (ofLocalProgram positive leftDivides rightDivides leftUnit rightUnit left_grade right_grade).run input =
      ofLocal positive leftDivides rightDivides leftUnit rightUnit left_grade right_grade input := rfl

/-- One legal full-period tagged query has the same value as the local word. -/
def ofLocalFiniteQuery (positive : 0 < period)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (leftUnit : Fin P.leftFields.length) (rightUnit : Fin P.rightFields.length)
    (left_grade : R.left_grade leftUnit = 0) (right_grade : R.right_grade rightUnit = 0)
    (leftValue : P.leftFields.get leftUnit = 1) (rightValue : P.rightFields.get rightUnit = 1) :
    StructuredFiniteQuery (residueInputBits R) (bits R period)
      (valueBitEncoding P.field.toValueCodecPresentation) (valueBitEncoding P.field.toValueCodecPresentation)
      (residueValue R) (value (R := R) (period := period)) :=
  (ProgramRecovery.ofParsimonious _ (source := residueValue R) (target := value (R := R) (period := period))
    ⟨ofLocalProgram positive leftDivides rightDivides leftUnit rightUnit left_grade right_grade,
      fun input => ofLocal_value positive leftDivides rightDivides leftUnit rightUnit left_grade right_grade
        (congrFun leftValue) (congrFun rightValue) input⟩).toStructuredFiniteQuery 0

end SymPlGH.TwoSorted.CyclicTaggedInput
