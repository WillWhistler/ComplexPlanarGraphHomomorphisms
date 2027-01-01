module

public import SymPlGH.Problem.BlackLeaf.BlackLeafNormOperand
public import SymPlGH.Problem.OwnerLedgerPrefixExact
public import SymPlGH.Problem.NormLedgerFamily

/-!
# Read the appended norm tags at the numbered black tip

The old directory names the child owner. The counit and the probe
use its evaluated columns, the probe through the one appended
counit owner. Missing child slots use the ledger's zero tag.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.TwoSorted

variable {Kind : Type} {a w cols d b k : ℕ} {G : Type}
  [CommGroup G] [Fintype (CommGroup.torsion G)] (kindBits : BitEncoding Kind)

local notation "E" => ScalarLedger G k
local notation "Cell" => Fin (b+1) × E
local notation "CellBits" => prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)
local notation "Tag" => Kind × (Fin a → Fin d)
local notation "TagBits" => prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d))
local notation "ArgsBits" => prodBitEncoding TagBits (finitePiBitEncoding (fun _ : Fin w => CellBits))
local notation "Instruction" => Tag × (Fin w → ℕ)
local notation "Binding" => LedgerBinding Kind a w
local notation "Row" => Fin cols → OwnerColumnInstruction Kind a w cols
local notation "Stencil" => DetachedNormRow Kind a w cols

variable (localRead : Program ((Kind × (Fin a → Fin d)) × (Fin w → Fin (b+1) × ScalarLedger G k))
  (Fin (b+1) × ScalarLedger G k)
  (prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d)))
    (finitePiBitEncoding (fun _ : Fin w => prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
  (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)))

variable (C : ℕ)
variable (growth : ∀ (tag : Kind × (Fin a → Fin d)) (children : Fin w → Fin (b+1) × ScalarLedger G k) bound,
  (∀ i, ledgerMagnitude (children i).2 ≤ bound) →
  ledgerMagnitude (localRead.run (tag,children)).2 ≤ C*(1+bound))

variable (fallback : Fin d)

end SymPlGH.Record
