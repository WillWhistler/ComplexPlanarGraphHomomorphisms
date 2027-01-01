module

public import SymPlGH.Problem.Initial.InitialLeftSitePaidRoot
public import SymPlGH.Problem.NativeRight.NativeRightFieldInclusion

/-!
# The original left root lies on the matched occupied coordinates

The occupied field coefficients of the literal original mark enter
its actual chosen decoder. The reader widths cancel, leaving the
original mark and its exact mirror carry phase on the original class.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Envelope SymPlGH.Source SymPlGH.CopyPartition
open scoped Classical Matrix BigOperators Kronecker

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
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
local notation "ret" => leftMirrorReturnAt C.large divides twoPower m
local notation "emb" => D.presentation.field.complexEmbedding
local notation "f" => D.transpose.presentation.rightFields.get (initialLeftSiteMark D x v)
local notation "conj" => MR.control.conjugate
local notation "rows" => rightRequestedRows (P := D.transpose.presentation) (conj) f (ret).finish.val (ret).start.val
local notation "X" => FieldReaderClass rows
local notation "fine" => rightPowerConjugateRows (P := D.transpose.presentation) (conj) 2
local notation "Fine" => FieldReaderClass fine
local notation "W" => (C.packetAt ML.control ret).val

end SymPlGH.Record
