module

public import SymPlGH.Problem.Native.NativeBasedCarryHostExchange

/-!
# Read the based visible carrier on the original occupied cut

The read uses the same paid original returns as its write. Its
coordinate is the unchanged fine class of the original carrier.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope
open scoped Classical Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (base : NativeSourceUnit period phasePeriod) (tag : RightCarryLabel period phasePeriod)

local notation "old" => (C.packetAt DL.control tag).val.cut
local notation "cut" => C.basedFinePacketCut DL DR base tag
local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)
local notation "emb" => D.presentation.field.complexEmbedding

abbrev NativeBasedCarryRead.enc : NativeSourceOneEncoding base (C.packetAt DL.control tag).val :=
  (C.carryRosterAt DL DR base).encoding tag
open NativeBasedCarryRead

/-- Read the actual old fine coordinate on the original cut,
using exactly the placed cap of the based encoding. -/
def basedFineCarrierRead : (cut).PaidMap (old) (1 : Matrix Fine Fine ℂ) where
  placed := (enc DL DR C base tag).read.placed
  scale := (enc DL DR C base tag).read.scale
  read := by
    let E := enc DL DR C base tag
    have known := E.read.read
    change E.read.placed.table.map emb =
      (E.encoded.cut.multiplier (old) E.read.scale) • ((old).chart * E.inclusionᴴ * E.encoded.cut.chartᴴ) at known
    change E.read.placed.table.map emb =
      (E.encoded.cut.multiplier (old) E.read.scale) • ((old).chart * 1 * E.ambientInclusionᴴ)
    rw [Matrix.mul_one,NativeSourceOneEncoding.ambientInclusion,Matrix.conjTranspose_mul,← Matrix.mul_assoc]
    exact known

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
