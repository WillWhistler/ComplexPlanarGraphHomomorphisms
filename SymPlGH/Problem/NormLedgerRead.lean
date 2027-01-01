module

public import SymPlGH.Problem.AddressedLedgerBindings
public import SymPlGH.Problem.AddressedTapeJoin
public import SymPlGH.Problem.NormCompactBindings
public import SymPlGH.Problem.Record.RecordOccurrenceLabels

/-!
# Assignment reads for a pair of sewn ledger tapes

A logical assignment to the common catalogue restricts to each of the
two original operand tables. The paid tape reads those restrictions
at the original instructions and offsets only the second child table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.UnitEquation SymPlGH.TwoSorted

variable {Kind : Type} {a w d : ℕ} (kindBits : BitEncoding Kind)

local notation "Binding" => LedgerBinding Kind a w
local notation "TapeBits" => listBitEncoding (ledgerBindingBits w a kindBits)
local notation "Tapes" => List Binding × List Binding
local notation "SourceBits" => prodBitEncoding normWordScopeBits (prodBitEncoding TapeBits TapeBits)
local notation "Assignment" => List (Fin d)
local notation "AssignmentBits" => listBitEncoding (finBitEncoding d)
local notation "Tag" => Kind × (Fin a → Fin d)
local notation "TagBits" => prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d))
local notation "Instructions" => List (Tag × (Fin w → ℕ))
local notation "InstructionBits" => listBitEncoding (prodBitEncoding TagBits
  (finitePiBitEncoding (fun _ : Fin w => natBitEncoding)))

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k b : ℕ}

local notation "Cell" => Fin (b+1) × ScalarLedger G k
local notation "CellBits" => prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)

variable (localRead : Program ((Kind × (Fin a → Fin d)) × (Fin w → Fin (b+1) × ScalarLedger G k))
  (Fin (b+1) × ScalarLedger G k)
  (prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d)))
    (finitePiBitEncoding (fun _ : Fin w =>
      prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
  (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)))

end SymPlGH.Record
