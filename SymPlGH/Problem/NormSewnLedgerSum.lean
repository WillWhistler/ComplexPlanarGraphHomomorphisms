module

public import SymPlGH.Problem.NormCompactBindings
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.BigOperators
public import SymPlGH.Problem.NormLedgerFamily

/-!
# The exact closed sum of the sewn ledger entry
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open scoped BigOperators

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
