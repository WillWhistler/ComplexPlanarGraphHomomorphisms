module

public import SymPlGH.Problem.NativeRight.NativeRightEntranceEncodedWords
public import SymPlGH.Problem.NativeSource.NativeSourceOneMenuProgram

/-!
# The finite original right split, merge and cup menu

The finite label of an old coupon selects its original directed
socket words and its literal field payment. Every original
single wire also retains its existing comparison slot.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle

/-- The directed split and merge of a join, or the projected
cup at one original carry. -/
abbrev Generator (period phasePeriod : ℕ) :=
  (RightCarryLabel.Adjacent period phasePeriod × Bool) ⊕ RightCarryLabel period phasePeriod

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {N : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

local notation "Label" => RightCarryLabel period phasePeriod
local notation "Gen" => Generator period phasePeriod
local notation "one" => nativeSourceOne C.large

/-- The original selected and re-encoded word at either
directed boundary of the fixed generator. -/
def generatorWord : Gen × Bool → Σ S : NativeOriginalSegment (C.source DL.control),
    NativeSourceOneEncoding one S.packet
  | (.inl (s,false),false) =>
    NativeSourceOneEncoding.asSocketWord ((C.sourceOneRoster DL DR).encoding (RightCarryLabel.joined s))
  | (.inl (s,false),true) => (C.pairEncoding DL DR s).asSocketWord
  | (.inl (s,true),false) => (C.pairEncoding DL DR s).asSocketWord
  | (.inl (s,true),true) =>
    NativeSourceOneEncoding.asSocketWord ((C.sourceOneRoster DL DR).encoding (RightCarryLabel.joined s))
  | (.inr _,false) => (C.emptyEncoding DL DR).asSocketWord
  | (.inr t,true) => (C.cupEncoding DL DR t).asSocketWord

/-- Add the static directed generator words without changing
the original individual carrier slots. -/
def generatorRoster :=
  (C.sourceOneRoster DL DR).withSocketWords (C.generatorWord DL DR)

/-- The fixed entry uses the actual original paid split, merge
or projected cup at the selected boundary words. -/
def generatorCoupon (tag : Gen) :
    NativeSourceOneRoster.FixedCoupon
      (Sum.elim (C.original DL.control) (fun i => (C.generatorWord DL DR i).1))
      (Sum.map id id : Label ⊕ (Gen × Bool) → Label ⊕ (Gen × Bool)) := by
  let W := C.generatorWord DL DR
  rcases tag with ⟨s, choice⟩ | j
  · cases choice
    · exact NativeSourceOneRoster.socketWordCoupon (original := C.original DL.control) (kind := id)
        W (.inl (s,false),false) (.inl (s,false),true) (C.splitAt DL.control s)
    · exact NativeSourceOneRoster.socketWordCoupon (original := C.original DL.control) (kind := id)
        W (.inl (s,true),false) (.inl (s,true),true) (C.mergeAt DL.control s)
  · exact NativeSourceOneRoster.socketWordCoupon (original := C.original DL.control) (kind := id)
      W (.inr j,false) (.inr j,true) (C.packetAt DL.control j).val.cut.projectedCup

/-- The fixed numerals of the original right coupon menu. -/
def generatorNumber : Gen ≃ Fin (Fintype.card Gen) := Fintype.equivFin _

/-- Read all chosen literal right coupons by the fixed printed
label, for the same entrance completion table. -/
def numberedGeneratorCoupons (i : Fin (Fintype.card Gen)) :
    NativeSourceOneRoster.FixedCoupon
      (Sum.elim (C.original DL.control) (fun j => (C.generatorWord DL DR j).1))
      (Sum.map id id : Label ⊕ (Gen × Bool) → Label ⊕ (Gen × Bool)) :=
  C.generatorCoupon DL DR ((generatorNumber (period := period) (phasePeriod := phasePeriod)).symm i)

/-- The printed numeral reopens the very same original coupon. -/
@[simp] theorem numberedGeneratorCoupons_read (tag : Gen) :
    C.numberedGeneratorCoupons DL DR (generatorNumber tag) = C.generatorCoupon DL DR tag := by
  simp only [numberedGeneratorCoupons,Equiv.symm_apply_apply]

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
