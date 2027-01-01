module

public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoOpenedHost
public import SymPlGH.Statement.ScalarLedgerPrograms
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup

/-!
# Field units at the numbered checkerboard corners
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.Complexity.Structured

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Ledger" => scalarLedgerBits G k
abbrev N_checkerboardCornerCalibration := natBitEncoding
private abbrev B := boolBitEncoding
private abbrev Step := fieldedCheckerboardStepBits

/-- Original dart addresses with the most recent measured calibration first. -/
abbrev CheckerboardCornerCalibrations (G : Type) [CommGroup G] (k : ℕ) :=
  List (ℕ × ScalarLedger G k)

/-- The bit encoding of `CheckerboardCornerCalibrations G k`. -/
abbrev checkerboardCornerCalibrationBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :
    BitEncoding (CheckerboardCornerCalibrations G k) :=
  listBitEncoding (prodBitEncoding N_checkerboardCornerCalibration (scalarLedgerBits G k))

local notation "Table" => CheckerboardCornerCalibrations G k
local notation "Bits" => checkerboardCornerCalibrationBits G k

end SymPlGH.Record
