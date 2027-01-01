module

public import SymPlGH.Problem.Cyclic.CyclicSingletonRightOpenedHostRead

/-!
# Both exposed readers of one inverse square segment

Read the original endpoints of a placed carrier segment. The
first neutral label stays beside the segment until the second
is opened. Both labels lie on the same outer cut, in the order
of the input end followed by the output end.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "K" => D.presentation.field.K
local notation "N" => Fin q
local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "R'" => one[true]
local notation "g" => inverseSquareFundamentalCurrent Local
local notation "pin" => decoderOutput true
local notation "w" => (((q : K)^2)^2)
local notation "s" => ((((q : K)^2)^2)^3)

variable (G : MarkedRectangularOperator (localPalette D entry)
  (fun _ : Fin 1 => true) (fun _ : Fin 1 => true)
  (fun _ : Fin 1 => inverseSquareFundamentalCurrent (localPalette D entry))
  (fun _ : Fin 1 => inverseSquareFundamentalCurrent (localPalette D entry)))

end SymPlGH.TwoSorted.FramedCyclicPresentation
