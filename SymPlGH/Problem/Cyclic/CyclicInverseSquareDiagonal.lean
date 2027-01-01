module

public import SymPlGH.Problem.Cyclic.CyclicInverseSquareReader
public import SymPlGH.Problem.Marked.MarkedBoundaryRotate

/-!
# The diagonal code of the inverse square carrier

Rotate the actual right reader from its neutral label into the
ordered carrier and dual-carrier cut. In the singleton chart
a code colour gives the corresponding diagonal matrix unit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "g" => inverseSquareFundamentalCurrent Local
local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "Pair" => Fin.append one[true] one[true]
local notation "Coeff" => D.presentation.field.K
local notation "Colour" => Fin q ⊕ Fin q

end SymPlGH.TwoSorted.FramedCyclicPresentation
