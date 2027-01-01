module

public import SymPlGH.Problem.Native.NativeSewnMarkedNorm

/-!
# Transport an occupied norm read to the literal closed value

An isometric pair of occupied charts lets the ledger record use
the occupied coordinates of the paid map at its seam. Closing
the full physical rectangle has exactly that same Gram trace.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open Matrix
open scoped Matrix

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin m → Bool} {v : Fin n → Bool} {p : Fin m → R.PortCurrent} {q : Fin n → R.PortCurrent}
  {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

local notation "Colour" => Fin l ⊕ Fin r

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.Record

open SymPlGH SymPlGH.Problem.CaiChen SymPlGH.Statement SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted Matrix
open scoped Matrix NumberField

variable {l r : ℕ} {P : SymPlGH.TwoSorted.Presentation l r} {R : ResiduePalette P}
  {Kind Context : Type} {a w d b k : ℕ} {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
  (kindBits : BitEncoding Kind) (bits : BitEncoding Context)

local notation "K" => SymPlGH.Statement.Presentation.K (P.field.toMatrixValuePresentation d)
local notation "Value" => P.field.toMatrixValuePresentation d
local notation "Source" => SewnNormRecordSource Kind a w d
local notation "SourceBits" => sewnNormRecordSourceBits kindBits a w d
local notation "Tag" => Kind × (Fin a → Fin d)
local notation "E" => ScalarLedger G k
local notation "Cell" => Fin (b+1) × E
local notation "L" => scalarLedgerBits G k
local notation "Colour" => Fin l ⊕ Fin r

variable (localRead : Program ((Kind × (Fin a → Fin d)) × (Fin w → Fin (b+1) × ScalarLedger G k))
  (Fin (b+1) × ScalarLedger G k)
  (prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d)))
    (finitePiBitEncoding (fun _ : Fin w => prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
  (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)))

end SymPlGH.Record
