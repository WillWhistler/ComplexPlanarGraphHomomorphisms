module

public import SymPlGH.Paper.Section14MovingNamesExpansion
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowReached
public import SymPlGH.Paper.Section14RecordPlusEntryLive
public import SymPlGH.Even.Direct.Route.RouteVisibleClasses
public import SymPlGH.Even.Direct.Route.RouteStepFacts
public import SymPlGH.Even.Direct.Route.RouteMirrorCoupons

/-! # Inputs to the support fold at the typed datum of the expansion -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the typed datum of the expansion. -/
local notation "𝐓𝐋" => routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a

set_option maxHeartbeats 1600000

/-- All line letters are total on both ends, with the dual letter at the shifted lift. -/
theorem plusDI_hL : (𝐓𝐋).TotalLines (plusML X R ex) dualAt :=
  routeTotalLines (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex) (plusML X R ex)
    (tablePerm_dual D DL DR C X.fixed X.finite)
    (plusML_col X R ex) (plusML_row X R ex) (plusML_isLine_dual X R ex) (plusLifted_dim_pos X R ex)

/-- Every change of the lift fixes the unit name. -/
theorem plusAct_unit (t : Equiv.Perm (ClassVariant D DL DR C)) : plusAct X R ex t 1 = 1 :=
  act_one_of_slotTwist (plusSlotTwist X R ex) t

/-- Output on the untyped signature at a lift of the expansion. -/
abbrev plusDI_couponOutL := plusCouponOutLS X R ex

/-- The output word before adjoining mirrors. -/
theorem plusDI_couponLetters : ∀ ρ k g (tu : TSel (𝐫𝐝)),
    tu.letters = (plusRD X R ex).signature.input k →
      (plusDI_couponOutL X R ex ρ k g tu).letters = (plusRD X R ex).signature.output k :=
  plusCouponOutLS_letters X R ex

/-- The selected output at a coupon, extended to the signature with mirrors. -/
abbrev plusDI_couponOutLM :=
  mirrorExtSel (plusRD X R ex) (plusRD_readerCount_pos X R ex) (plusDI_couponOutL X R ex)

/-- At old coupons the extended output is exactly the selected output of the original lift. -/
theorem plusDI_hco :
    ∀ ρ k g tu, plusDI_couponOutLM X R ex ρ ((plusRD X R ex).embedIdx k) g tu =
      plusDI_couponOutL X R ex ρ k g tu :=
  mirrorExtSel_embedIdx (plusRD X R ex) (plusRD_readerCount_pos X R ex) (plusDI_couponOutL X R ex)

/-- At every coupon, including a mirror, the output has its prescribed letters. -/
theorem plusDI_couponOutLM_letters :
    ∀ ρ (k : Fin (routeSignatureM (plusCore X R ex) 𝐟 𝐜).coupons) g (tu : TSel (𝐫𝐝)),
      tu.letters = (routeSignatureM (plusCore X R ex) 𝐟 𝐜).input k →
      (plusDI_couponOutLM X R ex ρ k g tu).letters = (routeSignatureM (plusCore X R ex) 𝐟 𝐜).output k :=
  mirrorExtSel_letters (plusRD X R ex) (plusRD_readerCount_pos X R ex) (plusDI_couponOutL X R ex)
    (plusCouponOutLS_letters X R ex)

end SymPlGH.Paper.Section14Record
