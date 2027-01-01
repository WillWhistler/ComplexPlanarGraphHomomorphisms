module

public import SymPlGH.Problem.BlackLeaf.BlackLeafOccupiedAnchorRead
public import SymPlGH.Problem.Marked.MarkedCentreAnchorMenu

/-!
# Place the named seam coefficient on the original marked cut

The ordered input column and the adjoint output column are
read on the two consecutive intervals of the old rectangle.
The actual outer unit is then placed at the closed end.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open Matrix
open scoped Classical Matrix BigOperators

variable {l r m n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin m → Bool} {v : Fin n → Bool} {p : Fin m → R.PortCurrent} {q : Fin n → R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r
local notation "K" => P.field.K

private def reverseAssignments (a : ℕ) : (Fin a → Colour) ≃ (Fin a → Colour) :=
  (Fin.revPerm.arrowCongr (Equiv.refl Colour))

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.TwoSorted.MarkedCentralRecordCharts

open SymPlGH.Record SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical BigOperators

variable {l r m n d count period : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {LabelSort Key : Type} {dimension : Key → ℕ} {keys : Finset Key}
  {u : Fin m → Bool} {v : Fin n → Bool} {p : Fin m → R.PortCurrent} {q : Fin n → R.PortCurrent}
  (charts : MarkedCentralRecordCharts (d := d) (LabelSort := LabelSort) R dimension)
  (sortOf : Fin d → LabelSort) {profile : Fin count → Option LabelSort}
  (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
  (units : UnitTags (R := R) (period := period))

local notation "K" => P.field.K
local notation "Colour" => Fin l ⊕ Fin r
local notation "Frame" => charts.nativeFrame sortOf leftDivides rightDivides

end SymPlGH.TwoSorted.MarkedCentralRecordCharts
