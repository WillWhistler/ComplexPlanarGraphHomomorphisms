module

public import SymPlGH.Problem.Initial.InitialLeftMixedPiece
public import SymPlGH.Problem.Initial.InitialLeftMirrorBodyColumns

/-!
# The paid original left table on its named arm and host pins

The original occupied fine class uses the chosen source-one
chart on each old arm. Both of its physical host slots keep
the same original left colour.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.CopyPartition SymPlGH.TwoSorted FieldReaderCycle RightCarryLabel SymPlGH.Envelope
open SymPlGH.TwoSorted.FramedProductData SymPlGH.TwoSorted.NativeOrderedRailPiece SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeSourceOneRoster
    SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
open scoped Classical Matrix BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {LM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {QM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData LM) (MR : NativeBankShoreData QM)
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (M : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (x : FieldedNonzeroConnectedInput D.residuePalette) (v : Fin x.val.val.val.val.graph.val.leftVertices)
  (F : OriginalLeftRootDecoder ML MR M divides twoPower x v)

local notation "graph" => x.val.val.val.val.graph
local notation "site" => (.inl v : PublicExteriorSite graph)
local notation "m" => (checkerboardArmWord (checkerboardPrintedSiteRow graph site)).length
local notation "base" => leftMirrorBase M.large divides
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "enc[" t "]" => (roster).encoding (.inl t)
local notation "tag[" j "]" => rightTailArmLabel divides twoPower (base) m j
local notation "B" => initialLeftMixedBody ML MR DL DR M C divides twoPower x v
local notation "render" => initialLeftMixedState ML MR DL DR M C divides twoPower x v F

local notation "Slot" => InitialLeftMixedPort ML MR DL DR M C divides twoPower x v
local notation "piece" => initialLeftMixedOrderedPiece ML MR DL DR M C divides twoPower x v F
local notation "position" => initialLeftMixedPortPosition ML MR DL DR M C divides twoPower x v
local notation "Colour" => Fin q ⊕ Fin q
local notation "embed" => D.presentation.field.complexEmbedding
local notation "K" => D.presentation.field.K
local notation "leaf[" t "]" => originalLeftGlobalArmLeaf ML MR DL DR M C divides t (base)
  (nativeSourceOne C.large) enc[t]
local notation
    "cls" => fieldReaderClass (rightPowerConjugateRows (P := D.transpose.presentation) MR.control.conjugate 2)

end SymPlGH.Record
