module

public import SymPlGH.Problem.Native.NativeLeftGlobalSegment
public import SymPlGH.Problem.Native.NativeBasedCarryRead
public import SymPlGH.Problem.Native.NativePaidNormalizedColumn

/-!
# Attach the common source-one write to the original left arm

Use the paid read of the emitted left arm on its original
occupied coordinate and the chosen original global write on
that same coordinate. Both receipts remain in the field unit.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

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
  (divides : phasePeriod ∣ period) (tag : RightCarryLabel period phasePeriod)
  (base one : NativeSourceUnit period phasePeriod)

local notation "old" => D.unmirrorCut (M.basedFinePacketCut ML MR base tag)
local notation "segment" => originalLeftGlobalSegment ML MR DL DR M C divides tag
local notation "read" => M.basedFineCarrierRead ML MR base tag
local notation "emb" => D.presentation.field.complexEmbedding
local notation "K" => D.presentation.field.K

/-- The exact placed bridge from the original paid left arm to
its slot in the common typed roster. -/
def originalLeftGlobalArmWrite (E : NativeSourceOneEncoding one (segment).packet) :
    (old).PaidMap E.encoded.cut E.inclusion := by
  let G := (D.unmirrorPayment (read)).series E.write
  exact ⟨G.placed,G.scale,G.read.trans (congrArg (fun f => (old).multiplier E.encoded.cut G.scale •
    (E.encoded.cut.chart * f * (old).chartᴴ)) (Matrix.mul_one E.inclusion))⟩

/-- The genuine common boundary column, with the same physical
old coordinate and both paid field receipts. -/
theorem originalLeftGlobalArmWrite_column (E : NativeSourceOneEncoding one (segment).packet)
    (j : (segment).Index) :
    let F := originalLeftGlobalArmWrite ML MR DL DR M C divides tag base one E
    F.placed.table.map emb *ᵥ (((old).gauge : ℂ) • (old).chart.col j) =
      emb (F.scale : K) • ((E.encoded.cut.gauge : ℂ) • E.ambientInclusion.col j) :=
  (originalLeftGlobalArmWrite ML MR DL DR M C divides tag base one E).normalized_column j

end SymPlGH.TwoSorted.FramedProductData
