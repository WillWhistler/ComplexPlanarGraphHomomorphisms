module

public import SymPlGH.Problem.NativeRight.NativeRightInterleavedBodyValue

/-!
# The original columns on the signed arm and its two host ribbons

A right site's original arm carries the occupied fine class. The two
separate left-shore hosts carry the original block and reciprocal
power, with the host normalizer on the second ribbon.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
open SymPlGH.Envelope
open scoped Classical Matrix BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}

local notation "K" => D.presentation.field.K
local notation "embed" => D.presentation.field.complexEmbedding
local notation "Colour" => Fin q ⊕ Fin q
local notation "left" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Colour)

/-- The original raw host weight on the indexed primal or dual
ribbon of a right angle. -/
def rightHostRailColumn (j : Fin 2) (i : Fin q) (a : Fin q) : ℂ :=
  if j = 0 then embed (D.presentation.block a i)
  else embed ((q : K)⁻¹ * D.presentation.block a i^(period-1))

variable [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true (rightCarryColour q q)
      D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

local notation "enc[" a "]" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) a
local notation "rows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2
local notation "cut[" a "]" => C.rightFinePacketCut DL DR a

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
