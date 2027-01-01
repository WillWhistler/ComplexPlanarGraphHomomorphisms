module

public import SymPlGH.Problem.Native.NativeCodeAnchorSum

/-!
# The native last-label sum on its original anchor interval

The summed slot is placed at the end of the original input word.
All retained centre coordinates of the completed test are kept.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedCentreOutputs

open SymPlGH.Record SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.AnchorWord SymPlGH SymPlGH.NativeOwner
open scoped Matrix Classical

variable {l r d period : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {LabelSort Key : Type} {dimension : Key → ℕ}
  (sortOf : Fin d → LabelSort)
  (outputs : MarkedCentreOutputs R dimension)
  (atom : ∀ s, MarkedAnchorChart R (SortedLabel sortOf s))

local notation "K" => P.field.K
local notation "Profile[" n "]" => (Fin n → Option LabelSort)
local notation "TestCharts" => MarkedCentreOutputs.withTypedInputs sortOf outputs atom

variable (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
  (units : MarkedCentralRecordCharts.UnitTags (R := R) (period := period))

local notation "Frame" => (MarkedCentralRecordCharts.nativeFrame (TestCharts) sortOf leftDivides rightDivides)

variable {I : LabelSort → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)] [∀ s, Nonempty (I s)]
  {emb : P.field.K →+* ℂ} {side : LabelSort → Bool} {width : LabelSort → ℕ}
  {seed : ∀ s, CodeDiagramSeed (I s)}
  (placement : ∀ s, NativeCodeDiagramPlacement R (side s) (width s) emb (seed s))
  (index : ∀ s, SortedLabel sortOf s ≃ CodeWordIndex (I s) 1)
  (columns : ∀ s, CodeWordIndex (I s) 1 → PortState P (width s*1))

end SymPlGH.TwoSorted.MarkedCentreOutputs
