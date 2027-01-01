module

public import SymPlGH.Problem.FirstWhiteOriginalHostReturn

/-!
# The forward archived passage on the original charged host
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.FieldReaderCycle
open scoped Matrix Kronecker

variable {q period phasePeriod n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {C : D.RightEntranceCarriers rightControl period phasePeriod}
  {leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {u : Fin n → Bool} {p : Fin n → D.residuePalette.PortCurrent}
  {X : Type} [Fintype X] [DecidableEq X]
  (packet : NativeMarkedSourcePacket (C.source leftControl)
    (nativeSourceOne C.large) (nativeSourceOne C.large) u p X)
  (chart : C.OriginalHostPacketChart leftControl)

attribute [local irreducible] NativeMarkedSourcePacket.paidWhiteBigonHostPassage

set_option maxRecDepth 2250 in
/-- Place the literal forward passage of the archived word between
the original inverse and forward host charts. -/
def originalHostForwardPassage :
    (chart.cut.tensor packet.cut).PaidMap (packet.cut.tensor chart.cut) packet.sourceOneHostMatrix := by
  let raw := packet.paidWhiteBigonHostPassage leftControl rightControl
  let wire := NativePacketCut.PaidMap.identity packet.cut
  let paid := ((chart.reverse.tensor wire).series raw).series (wire.tensor chart.forward)
  refine ⟨paid.placed,paid.scale,?_⟩
  rw [paid.read]
  simp only [NativeMarkedSourcePacket.sourceOneHostMatrix,Fintype.card_fin,Matrix.mul_assoc]

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
