module

public import SymPlGH.Problem.NativeRight.NativeRightTailSuffixWeld
public import SymPlGH.Problem.NativePacket.NativePacketOwnerPayment
public import SymPlGH.Problem.NativePacket.NativePacketHostPayments

/-!
# The balanced host reorder on an original encoded right suffix

The genuine adjoint of the right passage exchanges the host colour
with its matching fine class. Place it between the two directed
source-one encodings, keeping both original marked payments.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope SymPlGH.CopyPartition
open SymPlGH.TwoSorted.NativePacketCut
open scoped Classical Matrix Kronecker

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (tag : RightCarryLabel period phasePeriod)

local notation "fineRows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2
local notation "Fine" => FieldReaderClass fineRows
local notation "host" => DR.control.hostPacketCut
set_option quotPrecheck false in
local notation "A" => (C.packetAt DL.control tag).val
/-- The encoding of the suffix roster. -/
abbrev suffixEncoding :
    NativeSourceOneEncoding (nativeSourceOne C.large) (C.packetAt DL.control tag).val :=
  (C.sourceOneRoster DL DR).encoding tag

local notation "enc" => suffixEncoding DL DR C tag

set_option quotPrecheck false in
local notation "readPair" => ((enc).inclusionᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))
set_option quotPrecheck false in
local notation "writePair" => ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (enc).inclusion)

/-- The original host moves before the whole encoded suffix. The
middle operator is the adjoint of the original own-shore passage. -/
def paidRightSuffixHostExchange :
    ((enc).encoded.cut.tensor host).PaidMap ((host).tensor (enc).encoded.cut)
      (writePair * ((A).right.operatorᴴ * readPair)) :=
  (((enc).read.tensor (PaidMap.identity host)).series ((A).right.reversePaid DR.control)).series
    ((PaidMap.identity host).tensor (enc).write)

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
