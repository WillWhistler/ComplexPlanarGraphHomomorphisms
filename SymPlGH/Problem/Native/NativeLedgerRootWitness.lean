module

public import SymPlGH.Problem.AddressedLedgerTape
public import SymPlGH.Problem.Record.RecordLogicalWitness
public import SymPlGH.Problem.Record.RecordUnionFrame

/-!
# The logical support witness of the ledger root

The root's character table selects exactly the surviving state
fibres. The original label equalities and representative order
produce the support frame of the shared entry reader.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] {d b k n m : ℕ}

local notation "E" => ScalarLedger G k
local notation "F" => recordFrameCodeBits d
local notation "Tag" => Fin (b+1)
local notation "Bank" => Fin b → RecordFrameCode d
local notation "BankBits" => finitePiBitEncoding (fun _ : Fin b => F)
local notation "Markers" => listBitEncoding unitBitEncoding
local notation "Ties" => listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
local notation "Chart" => prodBitEncoding natBitEncoding Ties
local notation "Input" => (List Unit × Bank) × (ℕ × List (ℕ × ℕ))
local notation "InputBits" => prodBitEncoding (prodBitEncoding Markers BankBits) Chart

end SymPlGH.Record
