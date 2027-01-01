module

public import SymPlGH.Problem.Initial.InitialLeftSiteFieldPayment
public import SymPlGH.Problem.Initial.InitialRightSitePaidRoot
public import SymPlGH.Problem.Native.NativeFramedMirrorPayment

/-!
# The original left root with its whole old output carried outside

The literal marked point, the paid original cup and the matched
decoder use the same mirror return. The free old leg is kept in
its original order, along with the neutral original physical host.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Envelope SymPlGH.CopyPartition
open SymPlGH.TwoSorted.NativePacketCut SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {L : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {N : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData L) (MR : NativeBankShoreData N)
  (C : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (x : FieldedNonzeroConnectedInput D.residuePalette) (v : Fin x.val.val.val.val.graph.val.leftVertices)

local notation "graph" => x.val.val.val.val.graph
local notation "site" => (.inl v : PublicExteriorSite graph)
local notation "m" => (checkerboardArmWord (checkerboardPrintedSiteRow graph site)).length
local notation "lead" => RightCarryLabel.endsAt divides twoPower (leftMirrorBase C.large divides) m
local notation "ret" => leftMirrorReturnAt C.large divides twoPower m
local notation "pal" => D.transpose.residuePalette
local notation "K" => D.presentation.field.K
local notation "KM" => D.transpose.presentation.field.K
local notation "emb" => D.presentation.field.complexEmbedding
local notation "f" => D.transpose.presentation.rightFields.get (initialLeftSiteMark D x v)
local notation "conj" => MR.control.conjugate
local notation "rows" => rightRequestedRows (P := D.transpose.presentation) (conj) f (ret).finish.val (ret).start.val
local notation "mass" => Finset.card (Finset.filter (fun j : Fin q => f j ≠ 0) Finset.univ)
local notation "X" => FieldReaderClass rows
local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.transpose.presentation) (conj) 2)
local notation "h" => (fun _ : Fin 1 => -((2*(ret).power.val : ℕ) : (pal).PortCurrent))
local notation "E" => NativePacketCut.empty (pal) emb
local notation "A" => (C.packetAt ML.control lead).val.cut
local notation "W" => (C.packetAt ML.control ret).val

def originalLeftRootCup : (E).PaidMap ((A).tensor (W).cut)
    (Matrix.of fun (j,k) (_ : Unit) => (1 : Matrix (Fine) (Fine) ℂ) j k) where
  placed := (C.paidNamedRightCup (lead)).placed
  scale := (C.paidNamedRightCup (lead)).scale
  read := by
    simp only [(C.packetAt ML.control (lead)).property,(C.packetAt ML.control (ret)).property]
    exact (C.paidNamedRightCup (lead)).read

/-- The exact marked chart and its paid decoder at the common
mirror return of the original selected left vertex. -/
structure OriginalLeftRootDecoder where
  chart : FieldReaderClassChart (conj) rows mass
  fieldPacket : NativeMarkedSourcePacket (C.source ML.control)
    (ret).finish (ret).start (fun _ : Fin 1 => true) (-h) X
  fieldChart : fieldPacket.cut.chart = physicalPinChart (controlEmbedding q q) * fieldClassInclusion chart emb
  fieldGauge : fieldPacket.cut.gauge = 1
  decoder : Matrix (Fin q) ((Fine) × (X)) ℂ
  paid : ((W).successive ML.control MR.control fieldPacket).cut.PaidMap MR.control.hostPacketCut decoder
  decoderRead : decoder =
    fieldPacketDecoder (D.transpose.rightCarryChartForControl (half := (ret).power.val) MR.control
      C.positive C.hadamard C.fine (C.coarse (ret).power)).carryChart (fieldClassInclusion chart emb)
      (((W).cut.tensor fieldPacket.cut).gauge / MR.control.hostPacketCut.gauge : ℂˣ)
  literal : paid.placed = placedFieldDecoder (W).cut.projector fieldPacket.cut.projector
  scaleRead : paid.scale = (W).cut.projectorScale * fieldPacket.cut.projectorScale

variable (F : OriginalLeftRootDecoder ML MR C divides twoPower x v)

def rootInput := (((originalLeftRootCup ML MR C divides twoPower x v).tensor
  (originalLeftMirrorFieldPayment ML MR C divides twoPower x v F.chart F.fieldPacket F.fieldChart
    F.fieldGauge)).removeEmptyInputRight).associateOutputRight

/-- Weld the genuine left cup to the literal original field point
and the matched decoder, leaving the original whole carried output. -/
def originalLeftSitePaidRoot :=
  D.unmirrorPayment ((rootInput ML MR C divides twoPower x v F).series ((PaidMap.identity (A)).tensor F.paid))

end SymPlGH.Record
