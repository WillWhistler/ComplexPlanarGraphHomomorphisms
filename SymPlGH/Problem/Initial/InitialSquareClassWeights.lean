module

public import SymPlGH.Problem.Initial.InitialCarryColumnWeights
public import SymPlGH.Problem.Initial.InitialSharedSignedSquare
public import SymPlGH.Problem.BlackFace.BlackFaceSquareCharts
/-!
# Read the original signed square at two selected exterior colours
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Envelope FramedProductData
open SymPlGH.TwoSorted.NativePacketCut SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.RightCarryLabel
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
  (divides : phasePeriod ∣ period) (a b : RightCarryLabel period phasePeriod)
  (powerLeft : a.power.val = 1) (powerRight : b.power.val = 1)

local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "original" => initialMixedOriginalSegment ML MR DL DR M C divides
local notation "left" => (roster).encoding (.inl a)
local notation "right" => (roster).encoding (.inr b)

local notation "leftRows" => rightPowerConjugateRows (P := D.transpose.presentation) MR.control.conjugate 2
local notation "rightRows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2
local notation "embed" => D.presentation.field.complexEmbedding
local notation "leftPhase" => (embed ∘ fieldReaderPhase MR.control.conjugate leftRows q)
local notation "rightPhase" => (embed ∘ fieldReaderPhase DR.control.conjugate rightRows q)
local notation "leftClass" => fieldReaderClass leftRows
local notation "rightClass" => fieldReaderClass rightRows
local notation "leftCut" => ((original) (.inl a)).packet.cut
local notation "rightCut" => ((original) (.inr b)).packet.cut

end SymPlGH.Record
