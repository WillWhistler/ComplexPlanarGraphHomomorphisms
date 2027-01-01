module

public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FixedProgramTable
public import SymPlGH.Complexity.Structured.FinitePiGet
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Problem.AddressedLedgerTape

/-!
# Join independently addressed operand tapes

A second instruction table starts immediately after the first.
The same offset is applied to its child references, so a reference
to an absent child still reads the second table's default.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

variable {Kind : Type} {w : ℕ} (kindBits : BitEncoding Kind)

private abbrev addressBits (w : ℕ) := finitePiBitEncoding (fun _ : Fin w => natBitEncoding)
private abbrev instructionBits (w : ℕ) := prodBitEncoding kindBits (addressBits w)
private abbrev tapeBits (w : ℕ) := listBitEncoding (instructionBits kindBits w)

open SymPlGH.UnitEquation SymPlGH.Complexity.TM2ThreadedListFold

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k b : ℕ}
variable (ledgerRead : Program (Kind × (Fin w → Fin (b+1) × ScalarLedger G k))
  (Fin (b+1) × ScalarLedger G k)
  (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin w =>
    prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
  (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)))

local notation "LedgerCell" => Fin (b+1) × ScalarLedger G k
local notation "LedgerStep" => Program.run (addressedLedgerStep kindBits ledgerRead)

end SymPlGH.Record
