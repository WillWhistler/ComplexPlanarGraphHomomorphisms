module

public import SymPlGH.Problem.NativeRight.NativeRightEntranceLiteralCoupons
public import SymPlGH.Problem.NativeSource.NativeSourceOneProjectedCup

/-!
# Read the original right sockets in the source-one menu

Each single socket receives the original selected carry encoding.
A two-socket output uses the tensor of those same encodings.
The projected cup uses the genuine mate of its own chosen cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}


variable [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {N : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

local notation "Label" => RightCarryLabel period phasePeriod
local notation "one" => nativeSourceOne C.large

/-- Fix one encoding slot per original directed carrier label. -/
def sourceOneRoster :
    NativeSourceOneRoster DL DR one (C.original DL.control) (id : Label → Label) :=
  placedSourceOneRoster DL DR one (C.original DL.control) id

/-- The two original directed incidences use their existing
individual encodings at the paired output cut. -/
def pairEncoding (s : RightCarryLabel.Adjacent period phasePeriod) :
    NativeSourceOneEncoding one (C.pairPacketAt DL.control s) :=
  let E := (C.sourceOneRoster DL DR).encoding s.val.1
  let F := (C.sourceOneRoster DL DR).encoding s.val.2
  E.tensor DL.control DR.control ((C.packetAt DL.control s.val.2).val.retypeStartEncoding s.property.symm F)

/-- The genuine dual of the selected original carrier serves
as the second named socket of its projected cup. -/
def cupMateSegment (tag : Label) : NativeOriginalSegment (C.source DL.control) :=
  let S := C.original DL.control tag
  ⟨S.last,S.first,S.arity,S.word ∘ Fin.rev,(fun i => -S.currents i.rev),S.Index,S.packet.dual⟩

/-- The projected cup uses the original selected carrier
followed by its exact signed mate. -/
def cupEncoding (tag : Label) :=
  ((C.sourceOneRoster DL DR).encoding tag).tensor DL.control DR.control
    ((C.cupMateSegment DL DR tag).encode DL DR one)

/-- The scalar input to a cup is empty at source one. -/
def emptyEncoding :=
  NativeSourceOneEncoding.based (NativeMarkedSourcePacket.empty
    (source := C.source DL.control) (a := one) DL.control DR.control)

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
