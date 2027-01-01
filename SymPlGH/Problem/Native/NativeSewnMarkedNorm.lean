module

public import SymPlGH.Problem.SewnNormEvaluator
public import SymPlGH.Problem.Native.NativeDetachedClosedNorm

/-!
# Read a literal reflected norm from two admitted record tapes

The seam contains both physical boundary intervals. Each tape sums
its own private names and reads its fixed-field marked coefficients.
The correction pays the two marginal scales before comparison.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Statement SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open PlanarCounting.Statement
open SymPlGH.Problem.CaiChen SymPlGH.TwoSorted MarkedRectangularOperator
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
    (finitePiBitEncoding (fun _ : Fin w =>
      prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
  (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)))

variable {m n : ℕ} {u : Fin m → Bool} {v : Fin n → Bool} {p : Fin m → R.PortCurrent} {q : Fin n → R.PortCurrent}

end SymPlGH.Record
