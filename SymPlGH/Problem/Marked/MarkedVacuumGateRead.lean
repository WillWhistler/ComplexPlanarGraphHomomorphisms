module

public import SymPlGH.Problem.Marked.MarkedOwnerNaturality
public import SymPlGH.Problem.Native.NativeCurrentVacuumTransport
public import SymPlGH.Problem.Placed.PlacedInverseTraceCap
public import SymPlGH.Problem.Marked.MarkedOwnerTracePairing

/-!
# Read a marked vacuum on either side of a physical cut

The two unitors retain the full host coordinates and insert the
single empty coordinate. The occupied chart then reads the
vacuum insertion as the original marked-column embedding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut.Chart

open SymPlGH SymPlGH.CopyPartition OrderedCoordinateMatrix CategoryTheory Idempotents MonoidalCategory
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {A H : MarkedOwnerCut.Category R embed}

local notation "E" => MarkedOwnerCut.Category R embed
local notation "Coord[" X "]" => MixedMatrixWord.Index (Fin l ⊕ Fin r) Unit (MixedMatrixCategory.word (Karoubi.X X))

/-- The read of the inverse left unitor is the unit permutation matrix. -/
alias read_leftUnitor_inv := SymPlGH.TwoSorted.MarkedOwnerCut.Chart.read_leftUnitorInv

/-- The read of the inverse right unitor is the unit permutation matrix. -/
alias read_rightUnitor_inv := SymPlGH.TwoSorted.MarkedOwnerCut.Chart.read_rightUnitorInv

end SymPlGH.TwoSorted.MarkedOwnerCut.Chart
