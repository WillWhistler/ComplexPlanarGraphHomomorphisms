module

public import SymPlGH.Problem.Cyclic.CyclicFramedSignedReader
public import SymPlGH.Problem.Native.NativeSingletonCommonWord
/-!
# A neutral exterior label on an inverse square strand

The cyclic signed reader exposes one live right colour. Its
continuing carrier remains at the inverse square current. The
two cuts retain their adjacent labelled and continuing positions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "g" => inverseSquareFundamentalCurrent Local
local notation "Right[" n "]" => (fun _ : Fin n => true)
local notation "Coeff" => D.presentation.field.K

end SymPlGH.TwoSorted.FramedCyclicPresentation
