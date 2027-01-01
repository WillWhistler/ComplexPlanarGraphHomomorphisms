module

public import SymPlGH.Problem.NamedSeamTest

/-!
# Put the bent decoder's occupied read on its typed seam

The baseline has no host input. Its output anchor is the
conjugate of the actual typed input column with the contour
turned back to the original decoder order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedCentralRecordCharts

open SymPlGH.Record SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {l r n d m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {LabelSort Key : Type} {dimension : Key → ℕ} {profile : Fin m → Option LabelSort}
  (charts : MarkedCentralRecordCharts (d := d) (LabelSort := LabelSort) R dimension)
  (sortOf : Fin d → LabelSort)

local notation "K" => P.field.K
local notation "Colour" => Fin l ⊕ Fin r

end SymPlGH.TwoSorted.MarkedCentralRecordCharts

namespace SymPlGH.TwoSorted.NativeFringePlacement

open SymPlGH.Record SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.MarkedCentralRecordCharts
open scoped Classical Matrix

variable {l r n d m period : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X U : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {A : NativeMarkedSourcePacket sources one one u p X}
  {side : Bool} {H : CheckerboardEncoderControl R side (if side then rc else lc) embed}
  (F : NativeFringePlacement A H)
  {LabelSort Key : Type} {dimension : Key → ℕ} {keys : Finset Key} {profile : Fin m → Option LabelSort}
  (charts : MarkedCentralRecordCharts (d := d) (LabelSort := LabelSort) R dimension) (sortOf : Fin d → LabelSort)
  (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
  (units : UnitTags (R := R) (period := period))

local notation "K" => P.field.K
local notation "Colour" => Fin l ⊕ Fin r
local notation "Frame" => charts.nativeFrame sortOf leftDivides rightDivides

end SymPlGH.TwoSorted.NativeFringePlacement
