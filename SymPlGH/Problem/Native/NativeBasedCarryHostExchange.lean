module

public import SymPlGH.Problem.Native.NativeBasedCarrySuffix
public import SymPlGH.Problem.NativeRight.NativeRightFineHostPayments

/-!
# Move the actual host before a based original suffix

The directed suffix keeps its occupied chart at the chosen source.
Its genuine opposite own-shore passage exchanges the old suffix
and the original host, with the read and write payments included.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativePacketCut
open scoped Classical Matrix Kronecker

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (base : NativeSourceUnit period phasePeriod) (tag : RightCarryLabel period phasePeriod)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "host" => DR.control.hostPacketCut
local notation "A" => (C.packetAt DL.control tag).val
local notation "Colour" => Fin q ⊕ Fin q
local notation "rows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2
local notation "Fine" => FieldReaderClass rows
local notation "roster" => C.basedGeneratorRoster DL DR base
local notation "coupons" => C.numberedBasedGeneratorCoupons DL DR base

/-- The encoding of the carrier roster. -/
abbrev basedCarryCarrierEncoding : NativeSourceOneEncoding base (A) := (C.carryRosterAt DL DR base).encoding tag
local notation "enc" => basedCarryCarrierEncoding DL DR C base tag

/-- Read the actual fine carrier, with the original occupied
self-comparison on the same based signed word. -/
def basedFinePacketCut : NativePacketCut D.residuePalette emb (enc).word (enc).currents (Fine) where
  chart := (enc).ambientInclusion
  gauge := (enc).encoded.cut.gauge
  isometry := (enc).ambientInclusion_isometry
  projector := C.basedCarrySuffixComparison DL DR base tag
  projectorScale := ((roster).entranceCompletion (coupons) (.inr ⟨(.inl tag,.inl tag),rfl⟩)).firedPayment.scale
  projectorRead := C.basedCarrySuffixComparison_map DL DR base tag

local notation "cut" => C.basedFinePacketCut DL DR base tag
local notation "readPair" => ((enc).inclusionᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))
local notation "writePair" => ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (enc).inclusion)

/-- The actual write from the whole original old leg to its
based fine cut is the identity on the same original coordinate. -/
def basedFineCarrierWrite : (A).cut.PaidMap (cut) (1 : Matrix (Fine) (Fine) ℂ) where
  placed := (enc).write.placed
  scale := (enc).write.scale
  read := by
    change (enc).write.placed.table.map emb =
      (A).cut.multiplier (enc).encoded.cut (enc).write.scale •
        ((enc).ambientInclusion * 1 * (A).cut.chartᴴ)
    rw [Matrix.mul_one]
    exact (enc).write.read

/-- At this exact base, the original occupied read and write
realize the genuine opposite own-shore passage. -/
def basedSuffixHostExchange :
    ((enc).encoded.cut.tensor host).PaidMap ((host).tensor (enc).encoded.cut)
      (writePair * ((A).right.operatorᴴ * readPair)) :=
  (((enc).read.tensor (PaidMap.identity host)).series ((A).right.reversePaid DR.control)).series
    ((PaidMap.identity host).tensor (enc).write)

omit [Nonempty (Fin q)] in
theorem NativeBasedCarryHostExchange.chartChange {a b : ℕ} {X Y U V : Type} [Fintype X] [Fintype Y]
    (J : Matrix (Fin a → Colour) X ℂ) (H : Matrix (Fin b → Colour) Y ℂ)
    (J₀ : Matrix X U ℂ) (H₀ : Matrix Y V ℂ) :
    orderedProductChart J H * (J₀ ⊗ₖ H₀) = orderedProductChart (J * J₀) (H * H₀) := by
  unfold orderedProductChart
  rw [Matrix.mul_kronecker_mul]
  exact (Matrix.submatrix_mul (J ⊗ₖ H) (J₀ ⊗ₖ H₀) (Fin.appendEquiv a b).symm
    id id Function.bijective_id).symm
open NativeBasedCarryHostExchange

set_option maxHeartbeats 300000 in
/-- The same actual paid graph has the precise inverse own-shore
matrix on its two fine charts. -/
def basedFineHostExchange : ((cut).tensor host).PaidMap ((host).tensor (cut)) (A).right.operatorᴴ where
  placed := (C.basedSuffixHostExchange DL DR base tag).placed
  scale := (C.basedSuffixHostExchange DL DR base tag).scale
  read := by
    let actual := C.basedSuffixHostExchange DL DR base tag
    let h := (host).chart
    let encChart := (enc).encoded.cut.chart
    let I : Matrix (Fin q) (Fin q) ℂ := 1
    let H : Matrix (Fin (enc).arity → Colour) (Fine) ℂ := (enc).ambientInclusion
    let X : Matrix (Fine) (enc).Index ℂ := (enc).inclusionᴴ
    let Y : Matrix (enc).Index (Fine) ℂ := (enc).inclusion
    have output : orderedProductChart h encChart * (I ⊗ₖ Y) = orderedProductChart h H := by
      rw [chartChange,Matrix.mul_one]
      rfl
    have input : (X ⊗ₖ I) * (orderedProductChart encChart h)ᴴ = (orderedProductChart H h)ᴴ := by
      have source : orderedProductChart encChart h * (Y ⊗ₖ I) = orderedProductChart H h := by
        rw [chartChange,Matrix.mul_one]
        rfl
      have mirrored := congrArg Matrix.conjTranspose source
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,show Iᴴ = I from Matrix.conjTranspose_one] at mirrored
      exact mirrored
    rw [show actual.placed.table.map emb = _ from actual.read]
    change (_ : ℂ) • (orderedProductChart h encChart * ((I ⊗ₖ Y) * ((A).right.operatorᴴ * (X ⊗ₖ I))) *
        (orderedProductChart encChart h)ᴴ) = _ • (orderedProductChart h H * (A).right.operatorᴴ *
        (orderedProductChart H h)ᴴ)
    rw [← Matrix.mul_assoc (orderedProductChart h encChart),output,Matrix.mul_assoc,
      Matrix.mul_assoc (A).right.operatorᴴ,input,Matrix.mul_assoc]
    rfl

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
