module

public import SymPlGH.Problem.NormLedgerRoots
public import SymPlGH.Problem.NormWitnessFrame
public import SymPlGH.Problem.CaiChen.CaiChenClosedRecordFamily

/-!
# Membership and support of the paid norm entry

The two original records are reindexed by the printed catalogue.
Their product belongs to the same closed family, and the witness
program uses precisely this product's support.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Problem.CaiChen
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {Kind : Type} {a w d b k : ℕ} {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
variable (kindBits : BitEncoding Kind)

local notation "Binding" => LedgerBinding Kind a w
local notation "Tag" => Kind × (Fin a → Fin d)
local notation "TagBits" => prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d))
local notation "E" => ScalarLedger G k
local notation "Cell" => Fin (b+1) × E

variable (localRead : Program ((Kind × (Fin a → Fin d)) × (Fin w → Fin (b+1) × ScalarLedger G k))
  (Fin (b+1) × ScalarLedger G k)
  (prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d)))
    (finitePiBitEncoding (fun _ : Fin w =>
      prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
  (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)))

end SymPlGH.Record
