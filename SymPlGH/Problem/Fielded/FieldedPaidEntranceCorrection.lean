module

public import SymPlGH.Problem.Original.OriginalEntranceDecodeProgram
public import SymPlGH.Problem.UniformFieldedInitialEntrance
public import SymPlGH.Problem.Fielded.FieldedScaledLedgerOutput
public import SymPlGH.Problem.AdaptivePublicAnswerWriter

/-!
# Apply the decoded entrance payment before materialising a record value
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Problem.CaiChen SymPlGH.Complexity.Structured SymPlGH.Bridge
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.Statement
open scoped NumberField BigOperators

section Entrance

variable {q : ℕ} {P : SymPlGH.TwoSorted.Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)
  (compiler : Program (FieldedNonzeroConnectedInput D.residuePalette) (InitialPaidEntranceReport D)
    (fieldedNonzeroConnectedInputBits D.residuePalette) (initialPaidEntranceReportBits D))
  (chartScale : D.presentation.field.K)

abbrev Input_fieldedPaidEntranceCorrection := FieldedNonzeroConnectedInput D.residuePalette
abbrev Bits_fieldedPaidEntranceCorrection := fieldedNonzeroConnectedInputBits D.residuePalette
abbrev Raw_fieldedPaidEntranceCorrection := entranceSquarePaidQueryInputBits D.presentation
abbrev Paid_fieldedPaidEntranceCorrection := paidEntranceFieldBits D.presentation
abbrev FieldedPaidEntranceCorrection.Public := valueBitEncoding D.presentation.field.toValueCodecPresentation
open FieldedPaidEntranceCorrection
abbrev Marks_fieldedPaidEntranceCorrection := listBitEncoding foldedOwnerVacuumRowBits

/-- Read the inverse entrance scale on the emitted query, including
the correction for its original negative edges. -/
def fieldedPaidEntranceCorrectionProgram : Program (Input_fieldedPaidEntranceCorrection D) D.presentation.field.K (Bits_fieldedPaidEntranceCorrection D) (Public D) := by
  let result := prodBitEncoding (residueInputBits D.residuePalette) (Paid_fieldedPaidEntranceCorrection D)
  let report := (projectSecond (Raw_fieldedPaidEntranceCorrection D) (prodBitEncoding result Marks_fieldedPaidEntranceCorrection)).comp compiler
  let payment := (projectSecond (residueInputBits D.residuePalette) (Paid_fieldedPaidEntranceCorrection D)).comp
    ((projectFirst result Marks_fieldedPaidEntranceCorrection).comp report)
  let recode := SymPlGH.GHStatement.ghFieldAnswerToPublic D.presentation.field
  exact (fieldedOriginalEntranceDecodeProgram D chartScale).comp
    ((Program.identity (Bits_fieldedPaidEntranceCorrection D)).fanout ((recode.comp payment).fanout (constant (Bits_fieldedPaidEntranceCorrection D) (Public D) 1)))

end Entrance

end SymPlGH.Record
