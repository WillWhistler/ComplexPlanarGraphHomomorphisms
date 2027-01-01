module

public import SymPlGH.Problem.ConnectedNativeRecordEvaluation
public import SymPlGH.Problem.Fielded.FieldedEntranceCoordinateCorrection
public import SymPlGH.Complexity.Structured.OptionBindWithRetained

/-!
# Evaluate the paid terminal record on the original fielded graph
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2800

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted
open scoped NumberField

variable {q d k : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  {G Terminal : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] (terminalBits : BitEncoding Terminal)

abbrev Input_connectedPaidRecordClient := FieldedNonzeroConnectedInput D.residuePalette
abbrev InputBits_connectedPaidRecordClient := fieldedNonzeroConnectedInputBits D.residuePalette
abbrev ConnectedPaidRecordClient.K := SymPlGH.Statement.Presentation.K (D.presentation.field.toMatrixValuePresentation d)
open ConnectedPaidRecordClient
private abbrev Value := valueBitEncoding D.presentation.field.toValueCodecPresentation
local notation "E" => ScalarLedger G k
local notation "Ledger" => scalarLedgerBits G k

abbrev Assignment_connectedPaidRecordClient (d : ℕ) := listBitEncoding (finBitEncoding d)
abbrev Frame_connectedPaidRecordClient (d : ℕ) := recordFrameCodeBits d

variable (fallbackRecord : Terminal)
  (closed : Program (Input_connectedPaidRecordClient D) (Option Terminal) (InputBits_connectedPaidRecordClient D) (optionBitEncoding terminalBits))
  (read : Program (Terminal × List (Fin d)) (Option (ScalarLedger G k))
    (prodBitEncoding terminalBits (Record.Assignment_connectedPaidRecordClient d)) (optionBitEncoding (scalarLedgerBits G k)))
  (frame : Program Terminal (RecordFrameCode d) terminalBits (Frame_connectedPaidRecordClient d))

variable (entrance : Program (Input_connectedPaidRecordClient D) (InitialPaidEntranceReport D) (InputBits_connectedPaidRecordClient D) (initialPaidEntranceReportBits D))
  (chartScale : D.presentation.field.K)

end SymPlGH.Record
