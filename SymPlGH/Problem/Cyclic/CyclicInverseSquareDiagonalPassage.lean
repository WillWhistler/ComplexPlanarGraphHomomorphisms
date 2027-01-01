module

public import SymPlGH.Problem.Cyclic.CyclicInverseSquareSelfCable
public import SymPlGH.Problem.Cyclic.CyclicInverseSquareDiagonal

/-!
# The inverse square cable between the diagonal codes

The neutral code first opens at the actual carrier and dual
positions, and closes after the cable by the genuine adjoint.
Every external position again lies on the original right shore.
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
local notation "R'" => (fun _ : Fin 1 => true)
local notation "pin" => decoderOutput true
local notation "Colour" => Fin q ⊕ Fin q
local notation "wireScale" => (((q : K)^2)^2)

end SymPlGH.TwoSorted.FramedCyclicPresentation
