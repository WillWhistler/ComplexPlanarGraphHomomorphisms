module

public import SymPlGH.Problem.NormLedgerRead
public import SymPlGH.Complexity.Structured.FramedListAllBool

/-!
# Read the two original root coefficients after sewing

The independently addressed roots read one paid ledger tape. The
offset of the reflected root is the original instruction count.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {Kind : Type} {a w d b k : ℕ} {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
variable (kindBits : BitEncoding Kind)

local notation "Binding" => LedgerBinding Kind a w
local notation "TapeBits" => listBitEncoding (ledgerBindingBits w a kindBits)
local notation "TapesBits" => prodBitEncoding TapeBits TapeBits
local notation "ScopeBits" => prodBitEncoding normWordScopeBits TapesBits
local notation "Assignment" => List (Fin d)
local notation "AssignmentBits" => listBitEncoding (finBitEncoding d)
local notation "AssignedBits" => prodBitEncoding ScopeBits AssignmentBits
local notation "RootBits" => prodBitEncoding natBitEncoding natBitEncoding
local notation "InputBits" => prodBitEncoding AssignedBits RootBits
local notation "Input" => (((NormWordScope × (List Binding × List Binding)) × Assignment) × (ℕ × ℕ))
local notation "Tag" => Kind × (Fin a → Fin d)
local notation "TagBits" => prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d))
local notation "E" => ScalarLedger G k
local notation "Cell" => Fin (b+1) × E
local notation "CellBits" => prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)
local notation "CoefficientBits" => optionBitEncoding (scalarLedgerBits G k)

variable (localRead : Program ((Kind × (Fin a → Fin d)) × (Fin w → Fin (b+1) × ScalarLedger G k))
  (Fin (b+1) × ScalarLedger G k)
  (prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d)))
    (finitePiBitEncoding (fun _ : Fin w =>
      prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
  (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)))

end SymPlGH.Record
