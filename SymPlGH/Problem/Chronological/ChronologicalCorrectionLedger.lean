module

public import SymPlGH.Problem.Checkerboard.CheckerboardTraceFactor
public import SymPlGH.Statement.ScalarLedgerFactors

/-!
# Combine corner corrections with the other written field factors

The original move tape supplies the inverse-order factors. The
entrance and the placed owners supply their fixed scalar names.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.Complexity.Structured

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k s : ℕ}

local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k
private abbrev Steps := listBitEncoding fieldedCheckerboardStepBits
private abbrev Factors (s : ℕ) := listBitEncoding (finBitEncoding s)

end SymPlGH.Record
