module

public import SymPlGH.Problem.TypedRecordClosure
public import SymPlGH.Problem.Checkerboard.CheckerboardTerminalLedgerEntry
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListZipDefault

/-!
# Check the terminal assignment against its original anchor profile

The same tape supplies the typed profile and the grouped entry.
A sort mismatch returns the zero ledger cell, and the input
arity check also applies when the list is malformed.
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP (zip_ofFn_pair)
open scoped Classical

variable {d : ℕ} {LabelSort : Type} [Fintype LabelSort] [DecidableEq LabelSort]
  (sortBits : BitEncoding LabelSort) (sortOf : Fin d → LabelSort) (fallback : Fin d)

local notation "Profile" => listBitEncoding (optionBitEncoding sortBits)
local notation "Assignment" => listBitEncoding (finBitEncoding d)
local notation "Input" => prodBitEncoding Profile Assignment

variable {Kind G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {a w b k : ℕ}
  (kindBits : BitEncoding Kind)

local notation "E" => ScalarLedger G k
local notation "Tape" => TerminalOwnerLedgerTape Kind a w
local notation "TapeBits" => terminalOwnerLedgerTapeBits kindBits a w
local notation "Coefficient" => optionBitEncoding (scalarLedgerBits G k)

variable (profile : Program (TerminalOwnerLedgerTape Kind a w) (List (Option LabelSort))
    (terminalOwnerLedgerTapeBits kindBits a w) (listBitEncoding (optionBitEncoding sortBits)))
  (localRead : Program ((Kind × (Fin a → Fin d)) × (Fin w → Fin (b+1) × ScalarLedger G k))
    (Fin (b+1) × ScalarLedger G k)
    (prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d)))
      (finitePiBitEncoding (fun _ : Fin w => prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
    (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)))

end SymPlGH.Record
