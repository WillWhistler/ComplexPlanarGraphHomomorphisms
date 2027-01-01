module

public import SymPlGH.Statement.ScalarLedgerBitBounds
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Multiply a written list of fixed field factors

The exact scalar group is fixed. Count each factor name in the
written list and use a binary power of that one ledger.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.UnitEquation

open SymPlGH.Complexity.Structured

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k s : ℕ}

local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k
private abbrev Names (s : ℕ) := listBitEncoding (finBitEncoding s)

end SymPlGH.UnitEquation
