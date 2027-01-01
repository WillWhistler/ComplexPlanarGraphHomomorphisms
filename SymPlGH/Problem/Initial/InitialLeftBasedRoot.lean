module

public import SymPlGH.Problem.Initial.InitialLeftSitePaidRoot
public import SymPlGH.Problem.Native.NativeBasedCarryHostExchange

/-!
# Write the actual original left root on the common based fine cut

The whole old output and the original neutral physical host
stay in their established order. The old leg uses its actual
write at mirror minus one, with the original field receipt.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Envelope SymPlGH.CopyPartition
open SymPlGH.TwoSorted.NativePacketCut
open scoped Classical Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData L) (MR : NativeBankShoreData Q)
  (C : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (x : FieldedNonzeroConnectedInput D.residuePalette) (v : Fin x.val.val.val.val.graph.val.leftVertices)
  (F : OriginalLeftRootDecoder ML MR C divides twoPower x v)

local notation "graph" => x.val.val.val.val.graph
local notation "site" => (.inl v : PublicExteriorSite graph)
local notation "m" => (checkerboardArmWord (checkerboardPrintedSiteRow graph site)).length
local notation "base" => leftMirrorBase C.large divides
local notation "lead" => RightCarryLabel.endsAt divides twoPower (base) m
local notation "K" => D.presentation.field.K
local notation "KM" => D.transpose.presentation.field.K
local notation "write" => C.basedFineCarrierWrite ML MR (base) (lead)
local notation "host" => MR.control.hostPacketCut
local notation "old" => originalLeftSitePaidRoot ML MR C divides twoPower x v F

/-- The executed original mark and paid root are now on the
literal fine source cut consumed by the based old split chain. -/
def originalLeftBasedRoot :=
  (old).series (D.unmirrorPayment ((write).tensor (PaidMap.identity (host))))

end SymPlGH.Record
