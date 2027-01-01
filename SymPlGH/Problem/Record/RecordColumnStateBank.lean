module

public import SymPlGH.Problem.FixedLeafStateRoster
public import SymPlGH.Complexity.Structured.RetainedFramedFilter

/-!
# Addressed state banks for the hierarchy

The stored address of a state names the outside column.
The state itself can carry the different predecessor chosen
by its actual Gram. Looking up a column retains the same
occurrences and the exact fibres of its stored states.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open scoped Classical

variable {d cols n : ℕ} {State : Type}
variable (stateBits : BitEncoding State)

/-- The bank rows name the outside column separately from
the state, whose payload can include a predecessor. -/
abbrev RecordColumnStateBank (d cols : ℕ) (State : Type) :=
  LeafStateRoster d (Fin cols × State)

/-- The bit encoding of a record column state bank: a leaf state roster of column-indexed states. -/
abbrev recordColumnStateBankBits (d cols : ℕ) (stateBits : BitEncoding State) :=
  leafStateRosterBits d (prodBitEncoding (finBitEncoding cols) stateBits)

local notation "Code" => recordFrameCodeBits d
local notation "Column" => finBitEncoding cols
local notation "Data" => prodBitEncoding Column stateBits
local notation "Row" => prodBitEncoding Data Code
local notation "Input" => prodBitEncoding Column (recordColumnStateBankBits d cols stateBits)
local notation "Markers" => listBitEncoding unitBitEncoding

end SymPlGH.Record
