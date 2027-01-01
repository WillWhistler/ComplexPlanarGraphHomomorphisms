module

public import SymPlGH.Problem.OpenFoldedRootSector
public import SymPlGH.Problem.OpenFoldIssuedLedger

/-!
# Read the neutral COPY split price from the printed sectors
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.UnitEquation SymPlGH.Source
open SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "Ledger" => ScalarLedger G k
local notation "LedgerBits" => scalarLedgerBits G k
private abbrev NatBits := natBitEncoding
private abbrev SideBits := boolBitEncoding
private abbrev StepBits := fieldedCheckerboardStepBits
private abbrev RowBits := listBitEncoding physicalRootPortBits
private abbrev Fees := prodBitEncoding SideBits (LedgerBits)
private abbrev Sectors := prodBitEncoding StepBits rootRosterBits
private abbrev InputBits := prodBitEncoding (Fees (G := G) (k := k)) Sectors

end SymPlGH.Record
