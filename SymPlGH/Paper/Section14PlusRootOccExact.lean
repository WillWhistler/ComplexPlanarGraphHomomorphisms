module

public import SymPlGH.Paper.Section14PlusRootOccSlot

/-! # An exact twist match for all copied root labels -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

section Plus

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)


/-- The codes of the labels of the expansion. -/
local notation "𝐂𝐨" => Fin (textLabelCount (plusTDatum X R ex))

local notation "𝐗" => plusX X R ex
local notation "𝐓𝐃" => plusTDatum X R ex
local notation "𝐔" => plusRD X R ex
local notation "𝐜𝐨𝐝𝐞" => textLabelCode 𝐓𝐃
variable {wsT wsD : WordProgram} {cT cD : CExpr (𝐔).signature}
  {ET ED : Expr (𝐔).signature [] []} {psT psD : List ℕ}
  (hT : CExpr.expandVars 𝐗 wsT cT = some (⟨[], [], ET⟩, psT))
  (hD : CExpr.expandVars 𝐗 wsD cD = some (⟨[], [], ED⟩, psD))
  {keysT keysD : List PlusVarKey}

local notation "𝐅𝐓" => Fin (Fintype.card ((𝐓𝐋𝐔).OccVar ET (CExpr.selectOf 𝐗 wsT hT)))
local notation "𝐅𝐃" => Fin (Fintype.card ((𝐓𝐋𝐔).OccVar ED (CExpr.selectOf 𝐗 wsD hD)))
local notation "𝐯𝐓" => (𝐓𝐋𝐔).occIdx ET (CExpr.selectOf 𝐗 wsT hT)
local notation "𝐯𝐃" => (𝐓𝐋𝐔).occIdx ED (CExpr.selectOf 𝐗 wsD hD)
local notation "𝐤𝐓" => occCoupon (𝐓𝐋𝐔) 𝐗 wsT (EvenProg.outPC (𝐓𝐋𝐔) 𝐗 wsT) hT
local notation "𝐤𝐃" => occCoupon (𝐓𝐋𝐔) 𝐗 wsD (EvenProg.outPC (𝐓𝐋𝐔) 𝐗 wsD) hD
local notation "𝐥𝐓" => occLift (𝐓𝐋𝐔) 𝐗 wsT (EvenProg.outPC (𝐓𝐋𝐔) 𝐗 wsT) hT
local notation "𝐥𝐃" => occLift (𝐓𝐋𝐔) 𝐗 wsD (EvenProg.outPC (𝐓𝐋𝐔) 𝐗 wsD) hD
local notation "𝐭𝐓" => plusOccTwist 𝐗 wsT hT
local notation "𝐭𝐃" => plusOccTwist 𝐗 wsD hD
local notation "𝐫" => keyRelabel (X := X) (R := R) (ex := ex) (psT := psT) (psD := psD) keysT keysD
    (fun _ _ => 𝐜𝐨𝐝𝐞 1)


set_option maxHeartbeats 2000000

/-- A disc coupon either always has label and twist one or it copies a text
coupon at the very same twist. -/
def RootOccExact (rel : (Fin psT.length → 𝐂𝐨) → Fin psD.length → 𝐂𝐨) : Prop :=
  ∀ fD : 𝐅𝐃,
    (𝐭𝐃 fD = 1 ∧ ∀ ℓ, rel ℓ (𝐯𝐃 fD) = 𝐜𝐨𝐝𝐞 1) ∨
    ∃ fT : 𝐅𝐓, 𝐭𝐃 fD = 𝐭𝐓 fT ∧ ∀ ℓ, rel ℓ (𝐯𝐃 fD) = ℓ (𝐯𝐓 fT)

theorem rootOccExact_keyRelabel
    (hcoupon : ∀ v v' k, keyVarMap (psT := psT) keysT keysD v = some v' →
      Expr.coordCoupon ED (psD.get v) = some k →
      Expr.coordCoupon ET (psT.get v') = some k ∧
        (coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get v) = coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get v') ∨
          ∀ ρ, nodeTwist (𝐓𝐋𝐔).σ ((𝐔).signature.input k) ((𝐔).signature.output k) ρ = 1))
    (hnone : ∀ fD : 𝐅𝐃, keyVarMap (psT := psT) keysT keysD (𝐯𝐃 fD) = none → 𝐭𝐃 fD = 1) :
    RootOccExact hT hD 𝐫 := by
  intro fD
  cases hv : keyVarMap (psT := psT) keysT keysD (𝐯𝐃 fD) with
  | none => exact .inl ⟨hnone fD hv, fun _ => keyRelabel_of_none hv⟩
  | some v' =>
      obtain ⟨hkD, hlD⟩ := rootOcc_coord hD fD
      obtain ⟨hk, hl⟩ := hcoupon _ _ _ hv hkD
      obtain ⟨fT, hf, hkT, hlT⟩ := rootOcc_of_coupon hT v' hk
      refine .inr ⟨fT, ?_, fun ℓ => by rw [hf, keyRelabel_of_some hv]⟩
      rcases hl with h | h
      · have he : 𝐥𝐃 fD = 𝐥𝐓 fT := hlD.symm.trans (h.trans hlT.symm)
        rw [rootOcc_conj hT hD fD fT hkT, he, inv_mul_cancel, one_mul, inv_one, mul_one]
      · unfold plusOccTwist occTwist
        rw [hkT]
        exact (h _).trans (h _).symm

local notation "𝐈" => plusInv (le_refl _) 𝐗 wsT hT words
local notation "𝐀" => plusTau X R ex
local notation "𝐠" z:max j:max => decMember 𝐜𝐨𝐝𝐞 (plusCodes wsT hT z j)
local notation "𝐠𝐃" z:max j:max => decMember 𝐜𝐨𝐝𝐞 (plusCodes wsD hD (pull z) j)

variable {words : List GroupWordNode}
  {op : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth}
  (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op)

variable {rel : (Fin psT.length → 𝐂𝐨) → Fin psD.length → 𝐂𝐨}
  {pull : plusTextTupleOf hT → plusTextTupleOf hD}
  (hrel : ∀ (z : plusTextTupleOf hT) (ℓ : Fin psT.length → 𝐂𝐨), (𝐈) z →
      plusLab wsT hT z = some ℓ → plusLab wsD hD (pull z) = some (rel ℓ))

theorem RootOccExact.toFrom (ho : RootOccExact hT hD rel) (words : List GroupWordNode) :
    RootOccFrom hT hD rel words := by
  intro fD
  exact (ho fD).imp_left fun h _ ℓ _ _ => h.2 ℓ

include hmal hop hrel in
/-- The root coupon condition for the pullback graph needs only the domain
of the original text. -/
theorem rootOccExact_slot_coupon (ho : RootOccExact hT hD rel)
    (j : Fin psD.length) (k : Fin (𝐔).signature.coupons) (r : Equiv.Perm (ClassVariant D DL DR C))
    (hj : (psD.get j, k, r) ∈ Expr.couponLifts (𝐓𝐋𝐔).σ 1 ED) :
    CommOn4 (SlotWord4 𝐓𝐃 op)
      (fun z => twSlotList 𝐀 (𝐠𝐃 z j)
        (nodeTwist (𝐓𝐋𝐔).σ ((𝐔).signature.input k) ((𝐔).signature.output k) r))
      (combineTuple op) 𝐈 := by
  intro z₁ z₂ z₃ h₁ h₂ h₃
  refine rootOcc_slot_coupon hT hD hmal hop hrel (ho.toFrom hT hD words) ?_ j k r hj z₁ z₂ z₃ h₁ h₂ h₃
  intro f hu _ hne
  obtain ⟨fT, ht, he⟩ := (ho f).resolve_left (fun h => hne h.1)
  obtain ⟨ℓ, hl⟩ := plusLab_isSome wsT hT words h₁
  obtain ⟨g, hg, hg'⟩ := plusLab_permitted wsT hT words h₁ hl fT
  have h := hu z₁ ℓ h₁ hl
  rw [he, hg'] at h
  have eg := (𝐜𝐨𝐝𝐞).injective h
  subst g
  dsimp only
  rw [ht]
  exact plusSlotWord4_tau_of_permitted hT hmal hop fT hg

end Plus


end SymPlGH.Paper.Section14Record
