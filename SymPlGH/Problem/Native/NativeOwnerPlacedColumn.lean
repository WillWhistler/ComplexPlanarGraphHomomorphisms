module

public import SymPlGH.Problem.BlackLeaf.BlackLeafNormTagRead

/-!
# Read a placed instruction at its actual owner column

The addressed evaluator resolves each child at the older column
named in the printed row. All children read exactly the same
original occurrence assignment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured

variable {Kind : Type} {a w cols d b k : ℕ} {G : Type}
  [CommGroup G] [Fintype (CommGroup.torsion G)] (kindBits : BitEncoding Kind)

local notation "E" => ScalarLedger G k
local notation "Cell" => Fin (b+1) × E
local notation "CellBits" => prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)
local notation "Tag" => Kind × (Fin a → Fin d)
local notation "TagBits" => prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d))
local notation "Row" => Fin cols → OwnerColumnInstruction Kind a w cols

variable (localRead : Program ((Kind × (Fin a → Fin d)) × (Fin w → Fin (b+1) × ScalarLedger G k))
  (Fin (b+1) × ScalarLedger G k)
  (prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d)))
    (finitePiBitEncoding (fun _ : Fin w => prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
  (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)))
  (C : ℕ)
  (growth : ∀ (tag : Kind × (Fin a → Fin d)) (children : Fin w → Fin (b+1) × ScalarLedger G k) bound,
    (∀ i, ledgerMagnitude (children i).2 ≤ bound) →
    ledgerMagnitude (localRead.run (tag,children)).2 ≤ C*(1+bound))
  (fallback : Fin d)

end SymPlGH.Record
