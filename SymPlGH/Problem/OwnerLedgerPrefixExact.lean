module

public import SymPlGH.Problem.Native.NativeOwnerRecordCompiler

/-!
# A probe sees the same row in its local and whole record

A finished column depends only on earlier entries. Running its
probe query on the original prefix therefore reads its exact
state in the complete owner tape for that assignment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {Kind : Type} {a w b d k : ℕ}
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
  (kindBits : BitEncoding Kind)

local notation "E" => ScalarLedger G k
local notation "Cell" => Fin (b+1) × E
local notation "CellBits" => prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)
local notation "ReadTag" => Kind × (Fin a → Fin d)
local notation "ReadKindBits" => prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d))
local notation "Instruction" => ReadTag × (Fin w → ℕ)

variable (localRead : Program ((Kind × (Fin a → Fin d)) × (Fin w → Fin (b+1) × ScalarLedger G k))
  (Fin (b+1) × ScalarLedger G k)
  (prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d)))
    (finitePiBitEncoding (fun _ : Fin w => prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
  (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)))

variable (C : ℕ)
variable (growth : ∀ (tag : Kind × (Fin a → Fin d)) (children : Fin w → Fin (b+1) × ScalarLedger G k) bound,
  (∀ i, ledgerMagnitude (children i).2 ≤ bound) →
  ledgerMagnitude (localRead.run (tag,children)).2 ≤ C*(1+bound))

end SymPlGH.Record
