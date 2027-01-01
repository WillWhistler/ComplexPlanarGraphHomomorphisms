module

public import SymPlGH.Problem.Native.NativeOwnerWitnessAddresses
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Compile and read one ordered owner record

The geometric output supplies an owner roster and one occurrence
chart. Both tapes are written from that output. A probe query reads
the selected cell in its original entry prefix, using the same
physical assignment and ledger dispatcher.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {Kind Context : Type} {a w cols b d k : ℕ}
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
  (kindBits : BitEncoding Kind) (bits : BitEncoding Context)

local notation "N" => natBitEncoding
local notation "Chart" => ℕ × List ℕ
local notation "ChartBits" => nativeOccurrenceChartBits
local notation "Scope" => listBitEncoding unitBitEncoding
local notation "Roster" => OwnerColumnRoster Kind a w cols
local notation "RosterBits" => ownerColumnRosterBits kindBits a w cols
local notation "Binding" => LedgerBinding Kind a w
local notation "BindingBits" => ledgerBindingBits w a kindBits
local notation "Tape" => List Binding × ℕ
local notation "TapeBits" => prodBitEncoding (listBitEncoding BindingBits) N
local notation "TagBits" => finBitEncoding (b+1)
local notation "E" => ScalarLedger G k
local notation "LedgerBits" => scalarLedgerBits G k
local notation "Cell" => Fin (b+1) × E
local notation "CellBits" => prodBitEncoding TagBits LedgerBits
local notation "WordBits" => listBitEncoding (finBitEncoding d)
local notation "KindBits" => prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d))
local notation "WitnessKind" => OwnerWitnessKind Kind a w b
local notation "WitnessKindBits" => ownerWitnessKindBits kindBits a w b
local notation "Frame" => RecordFrameCode d
local notation "FrameBits" => recordFrameCodeBits d

variable (positive : 0 < cols)
variable (emit : Program Context (OwnerColumnRoster Kind a w cols × (ℕ × List ℕ)) bits
  (prodBitEncoding (ownerColumnRosterBits kindBits a w cols) nativeOccurrenceChartBits))

/-- The common output of the owner compiler: the entry instructions
and the original occurrence chart. -/
def ownerRecordSourceProgram :
    Program Context (Tape × Chart) bits (prodBitEncoding TapeBits ChartBits) :=
  ((ownerColumnEntryTapeProgram kindBits positive).mapFirst ChartBits).comp emit

/-- The owner record source program writes the owner column entry tape of the emitted first
    component and passes the emitted second component through. -/
@[simp] theorem ownerRecordSourceProgram_run (context : Context) :
    (ownerRecordSourceProgram kindBits bits positive emit).run context =
      ((ownerColumnEntryTapeProgram kindBits positive).run (emit.run context).1,(emit.run context).2) := rfl

variable (source : Program Context ((List (LedgerBinding Kind a w) × ℕ) × (ℕ × List ℕ)) bits
  (prodBitEncoding (prodBitEncoding (listBitEncoding (ledgerBindingBits w a kindBits)) natBitEncoding)
    nativeOccurrenceChartBits))

variable (localRead : Program ((Kind × (Fin a → Fin d)) × (Fin w → Fin (b+1) × ScalarLedger G k))
  (Fin (b+1) × ScalarLedger G k)
  (prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d)))
    (finitePiBitEncoding (fun _ : Fin w => prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
  (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)))

variable (localFrame : Program (OwnerWitnessKind Kind a w b × (Fin (w*b) → RecordFrameCode d))
  (RecordFrameCode d)
  (prodBitEncoding (ownerWitnessKindBits kindBits a w b)
    (finitePiBitEncoding (fun _ : Fin (w*b) => recordFrameCodeBits d))) (recordFrameCodeBits d))

end SymPlGH.Record
