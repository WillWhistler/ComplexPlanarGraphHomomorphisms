module

public import SymPlGH.Problem.Native.NativeRegularBundleProjection
public import SymPlGH.Problem.Native.NativeRecordProjectedRootComparison

/-!
# An original tied root read through the regular sector

An outer projection after the continuation can be moved to the
changed old word. The exact paid comparison there fixes the full
projected output, and hence the original tied record entry.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Record SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
local notation "K" => P.field.K
local notation "Colour" => Fin l ⊕ Fin r

namespace TypedMarkedReferenceComparison

variable {Source : Type*} {start stop : Source} {A : Source → NativeReferenceChart R emb}
  (regular : ∀ s, NativeReferenceProjection (A s))

end TypedMarkedReferenceComparison

namespace MarkedCentralRecordCharts

variable {d period : ℕ} {LabelSort Key : Type} {dimension : Key → ℕ}
  (C : MarkedCentralRecordCharts (d := d) (LabelSort := LabelSort) R dimension)
  (sortOf : Fin d → LabelSort) {n : ℕ} {profile : Fin n → Option LabelSort} {outputs : Finset Key}
  (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
  (units : UnitTags (R := R) (period := period)) (character : ∀ i, Fin (dimension i))

local notation "Frame" => C.nativeFrame sortOf leftDivides rightDivides
local notation "Out" => PortState P (C.outputWidth outputs)
local notation "Pins" => Fin (C.outputWidth outputs) → Colour

variable {x y : ℕ} {inner : Fin x → Bool} {outer : Fin y → Bool}
  {inputCurrent : Fin x → R.PortCurrent} {outputCurrent : Fin y → R.PortCurrent}

end MarkedCentralRecordCharts

end SymPlGH.TwoSorted
