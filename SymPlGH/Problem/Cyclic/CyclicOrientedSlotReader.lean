module

public import SymPlGH.Problem.Cyclic.CyclicInverseSquareReader
public import SymPlGH.Problem.Cyclic.CyclicOrientedLeftSiteWord

/-!
# A neutral label on either oriented right carrier

On the reversed carrier, complement the edges and marks of the
existing reader. Its neutral label stays in its original position
and the continuing cut has the reversed current.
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
local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "Right" => one[true]
local notation "pin" => decoderOutput true
local notation "outCurrent" => orientedLeftSlotOutput Local

variable (M : MarkedMirrorPlacement (localPalette D entry)) (conj : D.presentation.field.K →+* D.presentation.field.K)
    (edge : ∀ x y, D.presentation.block x y ^ (M.period-1) = conj (D.presentation.block x y))
    (left : ∀ i x, D.presentation.leftFields.get (M.leftLabel i) x = conj (D.presentation.leftFields.get i x))
    (right : ∀ i y, D.presentation.rightFields.get (M.rightLabel i) y = conj (D.presentation.rightFields.get i y))

end SymPlGH.TwoSorted.FramedCyclicPresentation
