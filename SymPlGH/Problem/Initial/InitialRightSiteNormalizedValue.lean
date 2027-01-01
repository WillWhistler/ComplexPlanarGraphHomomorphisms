module

public import SymPlGH.Problem.Initial.InitialRightInterleavedSite
public import SymPlGH.Problem.NativeRight.NativeRightInterleavedBodyValue

/-!
# The original right site with its exact normalized field factor

The named decoder supplies the original field and phase on
each occupied host colour. The split recursion accounts for all
numbered payments, leaving the old chart lengths on the exposed
fine columns.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record.OriginalRightSiteDecoder

open SymPlGH.TwoSorted FieldReaderCycle MarkedRectangularOperator RightCarryLabel SymPlGH.Envelope
    SymPlGH.CopyPartition
open SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers SymPlGH.TwoSorted.NativePacketCut
open scoped Classical Matrix Kronecker BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {divides : phasePeriod ∣ period} {twoPower : ∃ a : ℕ, phasePeriod = 2^a}
  {x : FieldedNonzeroConnectedInput D.residuePalette}
  {v : Fin x.val.val.val.val.graph.val.rightVertices}
  (F : OriginalRightSiteDecoder DL DR C divides twoPower x v)

local notation "one" => nativeSourceOne (phasePeriod := phasePeriod) C.large
local notation "m" => initialRightSiteArmCount D x v
local notation "old" => endsAt divides twoPower (one) m
local notation "ret" => (old).mate
local notation "Colour" => Fin q ⊕ Fin q
local notation "K" => D.presentation.field.K
local notation "embed" => D.presentation.field.complexEmbedding
local notation "rows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2
local notation "Fine" => FieldReaderClass rows
local notation "H" => DR.control.hostPacketCut
local notation "fieldValue" => D.presentation.rightFields.get (initialRightSiteMark D x v)
local notation
    "Field" => FieldReaderClass (rightRequestedRows DR.control.conjugate fieldValue (ret).finish.val (ret).start.val)

private abbrev siteEncoding :
    NativeSourceOneEncoding (one) (C.packetAt DL.control old).val :=
  (C.sourceOneRoster DL DR).encoding old
local notation "enc" => siteEncoding (DL := DL) (DR := DR) (C := C)
  (divides := divides) (twoPower := twoPower) (x := x) (v := v)

private abbrev B := C.interleavedFullRightBody DL DR divides twoPower (one) m (initialRightSiteArmCount_pos D x v)
private abbrev readB := C.interleavedFullRightBodyRead DL DR divides twoPower (one) m
    (initialRightSiteArmCount_pos D x v)

/-- The retained phase and original marked field on an occupied
right host colour. -/
def originalRightSiteCoefficient (i : Fin q) : ℂ :=
  (embed (fieldReaderPhase DR.control.conjugate rows q i))^(ret).power.val * embed (fieldValue i)

end SymPlGH.Record.OriginalRightSiteDecoder
