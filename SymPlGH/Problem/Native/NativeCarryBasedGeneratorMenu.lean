module

public import SymPlGH.Problem.NativeRight.NativeRightEntranceMenu
public import SymPlGH.Problem.Entrance.EntranceFiredRectangle

/-!
# Fixed old carry coupons at a chosen base source

The original directed labels and paid coupons are unchanged. Their
source encodings use the specified base, which can be minus one in
the mirrored palette representing the original source one.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Envelope
open SymPlGH.CopyPartition
open scoped Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (base : NativeSourceUnit period phasePeriod)

local notation "Label" => RightCarryLabel period phasePeriod
local notation "Gen" => Generator period phasePeriod
local notation "src" => C.source DL.control

/-- One physical encoding slot per actual original directed carry,
with the occupied auxiliary cuts based at the chosen source. -/
def carryRosterAt : NativeSourceOneRoster DL DR base (C.original DL.control) (id : Label → Label) :=
  placedSourceOneRoster DL DR base (C.original DL.control) id

local notation "read[" s "]" => (C.carryRosterAt DL DR base).encoding s

/-- The two original consecutive exits retain their exact
occupied product encoding at the shared chosen source. -/
def pairEncodingAt (s : RightCarryLabel.Adjacent period phasePeriod) :
    NativeSourceOneEncoding base (C.pairPacketAt DL.control s) :=
  (read[s.val.1]).tensor DL.control DR.control
    ((C.packetAt DL.control s.val.2).val.retypeStartEncoding s.property.symm (read[s.val.2]))

def cupAt (tag : Label) :=
  (read[tag]).tensor DL.control DR.control ((C.cupMateSegment DL DR tag).encode DL DR base)

/-- The fixed literal socket word at each directed old generator
keeps the complete paid input or output encoding. -/
def basedGeneratorWord : Gen × Bool → Σ S : NativeOriginalSegment (src), NativeSourceOneEncoding base S.packet
  | (.inl (s,false),false) => (read[RightCarryLabel.joined s]).asSocketWord
  | (.inl (s,false),true) => (C.pairEncodingAt DL DR base s).asSocketWord
  | (.inl (s,true),false) => (C.pairEncodingAt DL DR base s).asSocketWord
  | (.inl (s,true),true) => (read[RightCarryLabel.joined s]).asSocketWord
  | (.inr _,false) =>
    (NativeSourceOneEncoding.based (NativeMarkedSourcePacket.empty (source := src) (a := base)
      DL.control DR.control)).asSocketWord
  | (.inr j,true) => (C.cupAt DL DR base j).asSocketWord

/-- Add the fixed generator ports to the same source roster. -/
def basedGeneratorRoster :=
  (C.carryRosterAt DL DR base).withSocketWords (C.basedGeneratorWord DL DR base)

/-- Each fixed coupon continues to use the original paid
projected cup, split or merge at its literal directed ports. -/
def basedGeneratorCoupon (tag : Gen) :
    NativeSourceOneRoster.FixedCoupon
      (Sum.elim (C.original DL.control) (fun i => (C.basedGeneratorWord DL DR base i).1))
      (Sum.map id id : Label ⊕ (Gen × Bool) → Label ⊕ (Gen × Bool)) := by
  let words := C.basedGeneratorWord DL DR base
  rcases tag with ⟨s,b⟩ | t
  · cases b
    · exact NativeSourceOneRoster.socketWordCoupon (original := C.original DL.control) (kind := id)
        words (.inl (s,false),false) (.inl (s,false),true) (C.splitAt DL.control s)
    · exact NativeSourceOneRoster.socketWordCoupon (original := C.original DL.control) (kind := id)
        words (.inl (s,true),false) (.inl (s,true),true) (C.mergeAt DL.control s)
  · exact NativeSourceOneRoster.socketWordCoupon (original := C.original DL.control) (kind := id)
      words (.inr t,false) (.inr t,true) (C.packetAt DL.control t).val.cut.projectedCup

/-- The official generator numeral is unchanged by the base
source selected for its vacuum closures. -/
def numberedBasedGeneratorCoupons (i : Fin (Fintype.card Gen)) :
    NativeSourceOneRoster.FixedCoupon
      (Sum.elim (C.original DL.control) (fun j => (C.basedGeneratorWord DL DR base j).1))
      (Sum.map id id : Label ⊕ (Gen × Bool) → Label ⊕ (Gen × Bool)) :=
  C.basedGeneratorCoupon DL DR base (generatorNumber.symm i)

/-- The numbered generator coupons read the based generator coupon of each tag. -/
@[simp] theorem numberedBasedGeneratorCoupons_read (tag : Gen) :
    C.numberedBasedGeneratorCoupons DL DR base (generatorNumber tag) = C.basedGeneratorCoupon DL DR base tag := by
  simp only [numberedBasedGeneratorCoupons,Equiv.symm_apply_apply]

variable (s : RightCarryLabel.Adjacent period phasePeriod)

local notation "parent" => read[RightCarryLabel.joined s]
local notation "pair" => C.pairEncodingAt DL DR base s
local notation "roster" => C.basedGeneratorRoster DL DR base
local notation "coupons" => C.numberedBasedGeneratorCoupons DL DR base
local notation "tag" => (Sum.inl (s,false) : Gen)
local notation "embed" => D.presentation.field.complexEmbedding
local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

/-- Fire the actual original split on its exact numbered parent
and ordered two-arm exit at the chosen base. -/
def basedGeneratorSplit :
    MarkedRectangularOperator D.residuePalette (parent).word (pair).word
      (parent).currents (pair).currents :=
  (roster).completedFixedCouponRectangleAt (coupons) (generatorNumber (tag))
    (C.basedGeneratorCoupon DL DR base (tag)) (C.numberedBasedGeneratorCoupons_read DL DR base (tag))

/-- The emitted split has its original COPY table between the
literal occupied parent and product charts, with its field receipt. -/
theorem basedGeneratorSplit_map :
    let T := C.basedGeneratorCoupon DL DR base (tag)
    let receipt := (roster).completedFixedCouponReceipt (coupons) (generatorNumber (tag))
    let A := (roster).encoding T.input
    let B := (roster).encoding T.output
    let _ := A.finiteIndex
    let _ := B.finiteIndex
    (C.basedGeneratorSplit DL DR base s).table.map embed =
      (embed receipt.2 * (↑(B.encoded.cut.gauge / A.encoded.cut.gauge) : ℂ)) •
        (B.ambientInclusion * T.value * A.ambientInclusionᴴ) :=
  (roster).completedFixedCouponRectangleAt_map (coupons) (generatorNumber (tag))
    (C.basedGeneratorCoupon DL DR base (tag)) (C.numberedBasedGeneratorCoupons_read DL DR base (tag))

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
