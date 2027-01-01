module

public import SymPlGH.Problem.Cyclic.CyclicInverseSquareOwnPassage
public import SymPlGH.Problem.Marked.MarkedLabelThroughTwoCarriers
public import SymPlGH.Problem.Marked.MarkedOperatorCup

/-!
# The physical inverse square cable

The ordinary right strand crosses the inverse square carrier and
its genuine dual consecutively. The two spectator arms keep their
typed colours and currents. The mate is a turn of the original
operator, with its order reversed on each cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "K" => D.presentation.field.K
local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "R'" => one[true]
local notation "g" => inverseSquareFundamentalCurrent Local
local notation "pin" => decoderOutput true
local notation "wireScale" => (((q : K)^2)^2)

end SymPlGH.TwoSorted.FramedCyclicPresentation
