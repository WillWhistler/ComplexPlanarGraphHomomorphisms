module

public import SymPlGH.Problem.Native.NativeLedgerLogicalEntry
public import SymPlGH.Problem.Native.NativeLedgerRootWitness
public import SymPlGH.Problem.AddressedWitnessTape
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# The addressed frame tape for the same logical ledger entry

The witness tape supplies the exact root fibres at their written
addresses. The occurrence chart ties those fibres to the very
same logical variables used in the entry query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {G : Type} [CommGroup G]
variable {Context Kind : Type} {d b k w : ℕ}

local notation "E" => ScalarLedger G k
local notation "Frame" => RecordFrameCode d
local notation "F" => recordFrameCodeBits d
local notation "Markers" => listBitEncoding unitBitEncoding
local notation "RootBits" => finitePiBitEncoding (fun _ : Fin b => natBitEncoding)
local notation "ChildBits" => finitePiBitEncoding (fun _ : Fin w => natBitEncoding)

/-- The physical scope, child addresses of the frame instructions,
and the selected address of each root fibre. -/
abbrev NativeLedgerWitnessSource (Kind : Type) (w b : ℕ) :=
  (List Unit × List (Kind × (Fin w → ℕ))) × (Fin b → ℕ)

/-- The bit encoding of `NativeLedgerWitnessSource Kind w b`. -/
abbrev nativeLedgerWitnessSourceBits (kindBits : BitEncoding Kind) (w b : ℕ) :
    BitEncoding (NativeLedgerWitnessSource Kind w b) :=
  prodBitEncoding (prodBitEncoding (listBitEncoding unitBitEncoding)
    (listBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin w => natBitEncoding)))))
    (finitePiBitEncoding (fun _ : Fin b => natBitEncoding))

variable (bits : BitEncoding Context) (kindBits : BitEncoding Kind)
variable (localFrame : Program (Kind × (Fin w → RecordFrameCode d)) (RecordFrameCode d)
  (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin w => recordFrameCodeBits d))) (recordFrameCodeBits d))
variable (emit : Program Context (NativeLedgerWitnessSource Kind w b) bits (nativeLedgerWitnessSourceBits kindBits w b))
variable (chart : Program Context (ℕ × List ℕ) bits nativeOccurrenceChartBits)

variable [Fintype (CommGroup.torsion G)]
variable (physical : Program (Context × List (Fin d)) (Option (ScalarLedger G k))
  (prodBitEncoding bits (listBitEncoding (finBitEncoding d))) (optionBitEncoding (scalarLedgerBits G k)))

end SymPlGH.Record
