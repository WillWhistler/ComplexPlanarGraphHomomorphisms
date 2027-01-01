module

public import SymPlGH.Problem.Native.NativeChargedFourCyclePassage
public import SymPlGH.Problem.Cyclic.CyclicCommonSquareWord
public import SymPlGH.Problem.Marked.MarkedShoreSwap

/-!
# Original cyclic passages across the left shore

The neutral passage uses the same unit power at both domain
ends. The inverse square passage uses the powers one and minus
one. The field tables retain the edge bundles' exact scale.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "K" => D.presentation.field.K
local notation "embed" => D.presentation.field.complexEmbedding
local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "LeftRight" => Fin.append one[false] one[true]
local notation "RightLeft" => Fin.append one[true] one[false]
local notation "SquareCurrent" => inverseSquareFundamentalCurrent Local
local notation "PositiveCurrent" => leftSquareFundamentalCurrent Local

private theorem complement (conj : K →+* K) (compatible : ∀ z, embed (conj z) = star (embed z))
    (x y : Fin q) :
    D.presentation.block x y ^ (C.tagPeriod-1) = conj (D.presentation.block x y) := by
  apply D.presentation.field.complexEmbedding.injective
  rw [map_pow,compatible]
  apply (finiteOrderPhase_conjugate_eq_power _ C.tagPeriod C.tag_period_positive ?_).symm
  rw [← map_pow,C.tagPeriod_block_pow,map_one]

end SymPlGH.TwoSorted.FramedCyclicPresentation
