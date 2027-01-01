module

public import SymPlGH.Problem.Checkerboard.CheckerboardRuntimeLedger
public import SymPlGH.Problem.Checkerboard.CheckerboardLiveReplayClose
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayReceiptCorrection
public import SymPlGH.Problem.ConnectedPaidRecordClient

/-!
# Evaluate the terminal record of the paid live replay
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxRecDepth 3200

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.Bridge SymPlGH.Core SymPlGH.Problem.CaiChen SymPlGH.TwoSorted
open scoped NumberField Classical

variable {q d k a w cols count : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R) {G Kind : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
  (kindBits : BitEncoding Kind)

abbrev Input_checkerboardLiveReplayValue := FieldedNonzeroConnectedInput D.residuePalette
abbrev Bits_checkerboardLiveReplayValue := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev trace (x : Input_checkerboardLiveReplayValue D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
private abbrev source (x : Input_checkerboardLiveReplayValue D) := publicBlockFaceMap x.val.val.val.val.graph
private abbrev Base := D.presentation.field.toMatrixValuePresentation d
abbrev CheckerboardLiveReplayValue.K := D.presentation.field.K
open CheckerboardLiveReplayValue
local notation "E" => ScalarLedger G k
local notation "Receipt" => CheckerboardReplayPayment G k
local notation "State" => CheckerboardPaidWordState G k Kind a w cols
local notation "StateBits" => optionBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits)
local notation "ReplayProgram" => Program (Input_checkerboardLiveReplayValue D) (Option State) (Bits_checkerboardLiveReplayValue D) (StateBits)
local notation "Owners" => NumberedWordReplayOwners OriginalDecoderOccurrences Kind a w cols
local notation "VM" => ClosedOwnerVM Kind a w cols
local notation "Full" => CheckerboardClosedFullRecord Kind a w cols
local notation "FullBits" => checkerboardClosedFullRecordBits kindBits a w cols

variable (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (route : Fin count → Bool → WordBlockRoute cols) (column : Fin cols)
  (catalogue : Program (Input_checkerboardLiveReplayValue D) PaidCoefficientCatalogue (Bits_checkerboardLiveReplayValue D) paidCoefficientCatalogueBits)
  (positive : 0 < cols) (leftColumn rightColumn : Fin cols)
  (entrance : Program (Input_checkerboardLiveReplayValue D) (InitialPaidEntranceReport D) (Bits_checkerboardLiveReplayValue D) (initialPaidEntranceReportBits D))
  (chartScale : D.presentation.field.K)

variable {Layout Extra : Type} (layoutBits : BitEncoding Layout) (layoutDefault : Layout)
  (dataBits : BitEncoding Extra)

local notation "Runtime" => State × Layout
local notation "RuntimeBits" => prodBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits) layoutBits
local notation "Step" => fieldedCheckerboardStepBits
local notation "PaidView" => mapOptionProgram
  (projectFirst (checkerboardPaidWordStateBits G k a w cols kindBits) layoutBits) (default,layoutDefault)
local notation "Terminal" => Full × Extra
local notation "TerminalBits" => prodBitEncoding (FullBits) dataBits

local notation "Live" => CheckerboardLiveReplayRead (G := G) (k := k) D kindBits kinds ports stencil route column
local notation
    "Last" => checkerboardClosedFoldWordOwnerCutProgram (G := G) (k := k) kindBits originalDecoderOccurrencesBits
  kinds ports (originalDecoderOwnerLetterProgram kindBits kinds stencil) (originalDecoderRouteProgram route) column
attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  fieldedCheckerboardReplayProgram checkerboardClosedFullRecordProgram CheckerboardLiveReplayRead
  checkerboardClosedFoldWordOwnerCutProgram checkerboardClosedOwnerVMProgram

end SymPlGH.Record
