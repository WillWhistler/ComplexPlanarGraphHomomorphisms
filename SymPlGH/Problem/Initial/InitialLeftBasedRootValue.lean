module

public import SymPlGH.Problem.Initial.InitialLeftBasedRoot
public import SymPlGH.Problem.Initial.InitialLeftRootCoordinates

/-!
# Read the paid original left inlet on the based work chart

The original mark and carry phase are supported on matching
old and host coordinates. The original write leaves that fine
coordinate in place and exchanges only the visible pin alphabet.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Envelope SymPlGH.CopyPartition
open SymPlGH.TwoSorted.NativePacketCut SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker BigOperators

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
local notation "ret" => leftMirrorReturnAt C.large divides twoPower m
local notation "K" => D.presentation.field.K
local notation "emb" => D.presentation.field.complexEmbedding
local notation "Colour" => Fin q ⊕ Fin q
local notation "f" => D.transpose.presentation.rightFields.get (initialLeftSiteMark D x v)
local notation "conj" => MR.control.conjugate
local notation "rows" => rightRequestedRows (P := D.transpose.presentation) (conj) f (ret).finish.val (ret).start.val
local notation "fine" => rightPowerConjugateRows (P := D.transpose.presentation) (conj) 2
local notation "Fine" => FieldReaderClass fine
local notation "X" => FieldReaderClass rows
local notation "A" => (C.basedFinePacketCut ML MR (base) (lead)).tensor MR.control.hostPacketCut
local notation "AC" => D.unmirrorCut (A)
local notation "old" => originalLeftBasedRoot ML MR C divides twoPower x v F

/-- The literal original left field and phase left by its named carry. -/
def originalLeftSiteCoefficient (i : Fin q) : ℂ :=
  emb (fieldReaderPhase (conj) fine q i) ^ (ret).power.val * emb (f i)

end SymPlGH.Record
