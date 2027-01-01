module

public import SymPlGH.Problem.White.WhiteBigonBoundHostState
public import SymPlGH.Problem.White.WhiteBigonCompactHostAtClock
public import SymPlGH.Complexity.Structured.Option

/-!
# Read the literal strip at its newly allocated archive row

A surviving slot still resolves in the old directory. Each new
slot reads the original paid word, both control flags, and the
exact index of the matching new archive layer.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.UnitEquation SymPlGH.NativeOwner SymPlGH.Record.BoundHostSlot

abbrev N_whiteBigonAllocatedHostRows := natBitEncoding

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {Owner : Type} (ownerBits : BitEncoding Owner)

local notation "Receipt" => whiteBigonNativeReplayRowBits G k
local notation "Ledger" => scalarLedgerBits G k
local notation "Paid" => WhiteBigonNativeReplayRow G k × Option Owner
local notation "PaidBits" => prodBitEncoding Receipt (optionBitEncoding ownerBits)

/-- The saved host reference uses the exact operand in the
native receipt. Its associated owner row stays in the strip. -/
def whiteBigonArchivedPaidWordProgram : Program Paid ℕ PaidBits N_whiteBigonAllocatedHostRows := by
  let receipt := projectFirst Receipt (optionBitEncoding ownerBits)
  let issued := (projectSecond numericSweptContactBits
    (prodBitEncoding numericSweptIssuedContactBits (optionBitEncoding (prodBitEncoding N_whiteBigonAllocatedHostRows Ledger)))).comp receipt
  let operand := (projectSecond numericSweptIssuedContactBits
      (optionBitEncoding (prodBitEncoding N_whiteBigonAllocatedHostRows Ledger))).comp issued
  let named := (optionGetD (prodBitEncoding N_whiteBigonAllocatedHostRows Ledger) (0,1)).comp operand
  exact (projectFirst N_whiteBigonAllocatedHostRows Ledger).comp named

variable {Strip : Type} (stripBits : BitEncoding Strip)
  (word : Program Strip ℕ stripBits N_whiteBigonAllocatedHostRows)

end SymPlGH.Record
