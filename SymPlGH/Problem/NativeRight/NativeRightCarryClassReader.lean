module

public import SymPlGH.Problem.NativeRight.NativeRightEntranceLiteralCoupons
public import SymPlGH.Problem.Native.NativeCoringFineRead

/-!
# Place the neutral class reader on an original charged carry
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix

end SymPlGH.CopyPartition

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle Matrix
open scoped Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {rc : CheckerboardEncoderControl D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (C : D.RightEntranceCarriers rc period phasePeriod)
  (lc : CheckerboardEncoderControl D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding)

local notation "Tag" => RightCarryLabel period phasePeriod
local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) rc.conjugate 2)
local notation "μ" => (coordinateCopy (C := Fine))ᴴ
private abbrev literalCut (tag : Tag) :
    NativePacketCut D.residuePalette D.presentation.field.complexEmbedding (fun _ : Fin 1 => true)
      (fun _ => -((2*tag.power.val : ℕ) : D.residuePalette.PortCurrent)) Fine :=
  (C.original lc tag).packet.cut

local notation "cut[" t "]" => literalCut C lc t

/-- A neutral label is read at the original incoming source
of this particular charged carry. -/
def neutralLabelAt (tag : Tag) : Tag :=
  ⟨(⟨0,Nat.zero_lt_of_lt tag.power.isLt⟩,(tag.start,tag.start)),by
    change tag.start.val.val ≡ 2*0+tag.start.val.val [MOD period]
    rw [Nat.mul_zero,Nat.zero_add]⟩

private def readBefore (tag : Tag) : RightCarryLabel.Adjacent period phasePeriod :=
  ⟨(neutralLabelAt tag,tag),rfl⟩

/-- The extra code leg is neutral at its actual physical current. -/
theorem original_neutralLabelAt_current (tag : Tag) :
    (C.original lc (neutralLabelAt tag)).currents = 0 := by
  funext i
  change -((2*0 : ℕ) : D.residuePalette.PortCurrent) = 0
  simp

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
