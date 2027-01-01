module

public import SymPlGH.Problem.Cyclic.CyclicInverseSquareRestrictedCopy
public import SymPlGH.Problem.Cyclic.CyclicSingletonHostPassage

/-!
# The right square label through both physical shores and the host

Use the neutral four-cycle through the left shore and the genuine
mate of the diagonal cable through the right shore. The host chart
opens in that order, so the right label can pass the actual charged
two-port host and keep its exterior position.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "K" => D.presentation.field.K
local notation "Emb" => D.presentation.field.complexEmbedding
local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "R'" => one[true]
local notation "L" => one[false]
local notation "Neutral" => (0 : Fin 1 → ResiduePalette.PortCurrent (localPalette D entry))
local notation "N" => Fin q

private theorem neutralPair : Fin.append Neutral Neutral = (0 : Fin 2 → (localPalette D entry).PortCurrent) := by
  funext i
  fin_cases i <;> rfl

variable (positive : 0 < q) (conj : D.presentation.field.K →+* D.presentation.field.K)
    (compatible : ∀ z, D.presentation.field.complexEmbedding (conj z) =
      star (D.presentation.field.complexEmbedding z))
    (M : MarkedMirrorPlacement (localPalette D entry))
    (edge : ∀ x y : Fin q, D.presentation.block x y ^ (M.period-1) = conj (D.presentation.block x y))
    (left : ∀ (i : Fin D.presentation.leftFields.length) (x : Fin q),
      D.presentation.leftFields.get (M.leftLabel i) x = conj (D.presentation.leftFields.get i x))
    (right : ∀ (i : Fin D.presentation.rightFields.length) (y : Fin q),
      D.presentation.rightFields.get (M.rightLabel i) y = conj (D.presentation.rightFields.get i y))

end SymPlGH.TwoSorted.FramedCyclicPresentation
