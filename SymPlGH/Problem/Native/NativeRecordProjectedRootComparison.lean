module

public import SymPlGH.Problem.Marked.MarkedCentralRecordCharts
public import SymPlGH.Problem.Record.RecordSharedLabelFrame

/-!
# The fixed outer projection of a tied marked test

The original operator is kept in the test. Its full projected
output determines centrality as well as the opened centre read.
An exact comparison on that output preserves both properties.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedCentralRecordCharts

open SymPlGH.Record SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix

variable {l r d period : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {LabelSort Key : Type} {dimension : Key → ℕ}
  (C : MarkedCentralRecordCharts (d := d) (LabelSort := LabelSort) R dimension) (sortOf : Fin d → LabelSort)
  {n : ℕ} {profile : Fin n → Option LabelSort} {outputs : Finset Key}
local notation "K" => P.field.K
local notation "Out" => PortState P (C.outputWidth outputs)
local notation "Pins" => Fin (C.outputWidth outputs) → Fin l ⊕ Fin r

variable (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
  (units : UnitTags (R := R) (period := period)) (character : ∀ i, Fin (dimension i))
local notation "Frame" => C.nativeFrame sortOf leftDivides rightDivides

end SymPlGH.TwoSorted.MarkedCentralRecordCharts
