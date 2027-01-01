module

public import SymPlGH.Problem.FirstWhiteOriginalHostPacket
public import SymPlGH.Problem.NativePacket.NativePacketAdjoint
public import SymPlGH.Problem.NativeSource.NativeSourceOneHostRead
public import SymPlGH.Problem.Native.NativeWhiteBigonPaidPassage

/-!
# The returned host rectangle on its original matrix rails
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.CopyPartition SymPlGH.TwoSorted.FieldReaderCycle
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

local notation "embed" => D.presentation.field.complexEmbedding
local notation "T" => checkerboardHostLR (C.source leftControl (nativeSourceOne C.large)).matrix
local notation "Iₓ" => (1 : Matrix X X ℂ)
local notation "Psg" => successiveCablePassage packet.left.operator packet.right.operator

attribute [local irreducible] NativeMarkedSourcePacket.paidWhiteBigonHostPassage

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
