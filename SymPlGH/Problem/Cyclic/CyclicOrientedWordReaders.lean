module

public import SymPlGH.Problem.Cyclic.CyclicOrientedSlotReader
public import SymPlGH.Problem.Marked.MarkedUniformOperators

/-!
# Attach the right readers in the order of the original slots

The exterior contour lists each neutral reader immediately before
its own continuing wire. Parallel composition preserves the charge
and order of every occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "K" => D.presentation.field.K
local notation "Colour" => Fin q ⊕ Fin q
local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "Right[" n "]" => (fun _ : Fin n => true)
local notation "pin" => decoderOutput true
local notation "current" => orientedLeftSlotOutput Local

private theorem appendRight {n : ℕ} :
    Fin.append Right[2*n] (Fin.append Right[1] Right[1]) = Right[2*(n+1)] := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · rw [Fin.append_right]
    exact Fin.addCases (fun k => Fin.append_left _ _ k) (fun k => Fin.append_right _ _ k) j

variable (M : MarkedMirrorPlacement (localPalette D entry))

variable (conj : D.presentation.field.K →+* D.presentation.field.K)
    (edge : ∀ x y, D.presentation.block x y ^ (M.period-1) = conj (D.presentation.block x y))
    (left : ∀ i x, D.presentation.leftFields.get (M.leftLabel i) x = conj (D.presentation.leftFields.get i x))
    (right : ∀ i y, D.presentation.rightFields.get (M.rightLabel i) y = conj (D.presentation.rightFields.get i y))

end SymPlGH.TwoSorted.FramedCyclicPresentation
