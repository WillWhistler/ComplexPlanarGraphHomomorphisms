module

public import SymPlGH.Problem.Fielded.FieldedPaidEntranceCorrection
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine

/-!
# Read the paid entrance factor in the record field basis
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_fieldedEntranceCoordinateCorrection := FieldedNonzeroConnectedInput D.residuePalette
abbrev InputBits_fieldedEntranceCoordinateCorrection := fieldedNonzeroConnectedInputBits D.residuePalette

variable (compiler : Program (Input_fieldedEntranceCoordinateCorrection D) (InitialPaidEntranceReport D) (InputBits_fieldedEntranceCoordinateCorrection D) (initialPaidEntranceReportBits D))
  (chartScale : D.presentation.field.K)

/-- The entrance calculation uses the public field words. Recode
its exact result before applying the record evaluator's field
arithmetic. -/
def fieldedPaidEntranceCoordinateCorrectionProgram :
    Program (Input_fieldedEntranceCoordinateCorrection D) D.presentation.field.K (InputBits_fieldedEntranceCoordinateCorrection D)
      (D.presentation.field.toMatrixValuePresentation d).bitEncoding := by
  let F := D.presentation.field.toValueCodecPresentation
  let recode := Program.ofPolytime (valueBitEncoding F) F.bitEncoding
    (id : F.K → F.K) (bitized_value_to_coordinates_polytime F)
  exact recode.comp (fieldedPaidEntranceCorrectionProgram D compiler chartScale)

/-- The coordinate correction program returns the output of the paid entrance correction program. -/
@[simp] theorem fieldedPaidEntranceCoordinateCorrectionProgram_run (x : Input_fieldedEntranceCoordinateCorrection D) :
    (fieldedPaidEntranceCoordinateCorrectionProgram D compiler chartScale (d := d)).run x =
      (fieldedPaidEntranceCorrectionProgram D compiler chartScale).run x := rfl

end SymPlGH.Record
