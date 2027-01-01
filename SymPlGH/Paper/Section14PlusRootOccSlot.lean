module

public import SymPlGH.Paper.Section14PlusRootOccKey
public import SymPlGH.Paper.Section14PlusKeyOcc
public import SymPlGH.Paper.Section14PlusKeyTau
public import SymPlGH.Paper.Section14PlusKeyGraphRoot

/-! # Slot graphs at the seam disc coupons -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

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
local notation "𝐭𝐓" => plusOccTwist 𝐗 wsT hT
local notation "𝐭𝐃" => plusOccTwist 𝐗 wsD hD

local notation "𝐈" => plusInv (le_refl _) 𝐗 wsT hT words
local notation "𝐀" => plusTau X R ex
local notation "𝐠" z:max j:max => decMember 𝐜𝐨𝐝𝐞 (plusCodes wsT hT z j)
local notation "𝐠𝐃" z:max j:max => decMember 𝐜𝐨𝐝𝐞 (plusCodes wsD hD (pull z) j)

variable {words : List GroupWordNode}
  {op : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth}
  (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op)

include hmal hop in
/-- The slot graph at a fixed occurrence of the text, using its occurrence twist. -/
theorem rootOcc_slot (fT : 𝐅𝐓) :
    CommOn4 (SlotWord4 𝐓𝐃 op)
      (fun z => twSlotList 𝐀 (𝐠 z (𝐯𝐓 fT)) (𝐭𝐓 fT)) (combineTuple op) 𝐈 := by
  intro z₁ z₂ z₃ h₁ h₂ h₃
  have hs := plusSlotWord4_occ wsT hT words hmal hop h₁ h₂ h₃ _ _ _
    (occLifts_occIdx (𝐓𝐋𝐔) 𝐗 wsT (EvenProg.outPC (𝐓𝐋𝐔) 𝐗 wsT) hT fT)
  have ht := occTwist_eq (𝐓𝐋𝐔) 𝐗 wsT (EvenProg.outPC (𝐓𝐋𝐔) 𝐗 wsT)
    (fun g _ _ hg => outPC_expandVars (𝐓𝐋𝐔) 𝐗 wsT g hg) hT (plusML X R ex) fT
  rw [← ht] at hs
  simp only [List.getElem?_ofFn, (𝐯𝐓 fT).isLt, ↓reduceDIte, Fin.eta, Option.bind_some] at hs
  exact hs

variable {rel : (Fin psT.length → 𝐂𝐨) → Fin psD.length → 𝐂𝐨}
  {pull : plusTextTupleOf hT → plusTextTupleOf hD}
  (hrel : ∀ (z : plusTextTupleOf hT) (ℓ : Fin psT.length → 𝐂𝐨), (𝐈) z →
      plusLab wsT hT z = some ℓ → plusLab wsD hD (pull z) = some (rel ℓ))

/-- Only fixed unit labels can require a pure copy permutation. -/
def RootOccUnit (rel : (Fin psT.length → 𝐂𝐨) → Fin psD.length → 𝐂𝐨)
    (words : List GroupWordNode) (fD : 𝐅𝐃) : Prop :=
  ∀ (z : plusTextTupleOf hT) (ℓ : Fin psT.length → 𝐂𝐨), (𝐈) z →
    plusLab wsT hT z = some ℓ → rel ℓ (𝐯𝐃 fD) = 𝐜𝐨𝐝𝐞 1

/-- The copy equivariance still required after applying the reader laws to permitted labels. -/
def RootOccCopy (rel : (Fin psT.length → 𝐂𝐨) → Fin psD.length → 𝐂𝐨) (words : List GroupWordNode)
    (op : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth) : Prop :=
  ∀ fD : 𝐅𝐃, RootOccUnit hT hD rel words fD → 1 ∉ plusOccPermitted hD fD → 𝐭𝐃 fD ≠ 1 →
    let τ := 𝐀 (𝐭𝐃 fD)
    SlotWord4 𝐓𝐃 op τ τ τ τ

include hmal hop hrel in
/-- The slot graph at a disc occurrence follows from its fixed action or a
matching text occurrence. -/
theorem rootOcc_slot_transfer (ho : RootOccFrom hT hD rel words)
    (hu : ∀ fD : 𝐅𝐃, RootOccUnit hT hD rel words fD →
      let τ := 𝐀 (𝐭𝐃 fD)
      SlotWord4 𝐓𝐃 op τ τ τ τ)
    (fD : 𝐅𝐃) :
    CommOn4 (SlotWord4 𝐓𝐃 op)
      (fun z => twSlotList 𝐀 (𝐠𝐃 z (𝐯𝐃 fD)) (𝐭𝐃 fD)) (combineTuple op) 𝐈 := by
  intro z₁ z₂ z₃ h₁ h₂ h₃
  dsimp only
  have h₄ := plusInv_preserved (le_refl _) 𝐗 wsT hT hmal hop words z₁ z₂ z₃ h₁ h₂ h₃
  rcases ho fD with h | ⟨fT, ht, he⟩
  · have hunit : ∀ z, (𝐈) z → 𝐠𝐃 z (𝐯𝐃 fD) = 1 := by
      intro z hz
      obtain ⟨ℓ, hl⟩ := plusLab_isSome wsT hT words hz
      rw [plusCodes_of_lab (hrel z ℓ hz hl), h z ℓ hz hl, decMember_code]
    rw [hunit _ h₁, hunit _ h₂, hunit _ h₃, hunit _ h₄]
    simp only [twSlotList_one]
    exact hu fD h
  · have hcopy : ∀ z, (𝐈) z → 𝐠𝐃 z (𝐯𝐃 fD) = 𝐠 z (𝐯𝐓 fT) := by
      intro z hz
      obtain ⟨ℓ, hl⟩ := plusLab_isSome wsT hT words hz
      rw [plusCodes_of_lab (hrel z ℓ hz hl), he, plusCodes_of_lab hl]
    rw [ht, hcopy _ h₁, hcopy _ h₂, hcopy _ h₃, hcopy _ h₄]
    exact rootOcc_slot hT hmal hop fT z₁ z₂ z₃ h₁ h₂ h₃

include hmal hop hrel in
/-- The coupon premise of the graph induction on the disc of the root. -/
theorem rootOcc_slot_coupon (ho : RootOccFrom hT hD rel words)
    (hcopy : RootOccCopy hT hD rel words op)
    (j : Fin psD.length) (k : Fin (𝐔).signature.coupons) (r : Equiv.Perm (ClassVariant D DL DR C))
    (hj : (psD.get j, k, r) ∈ Expr.couponLifts (𝐓𝐋𝐔).σ 1 ED) :
    CommOn4 (SlotWord4 𝐓𝐃 op)
      (fun z => twSlotList 𝐀 (𝐠𝐃 z j)
        (nodeTwist (𝐓𝐋𝐔).σ ((𝐔).signature.input k) ((𝐔).signature.output k) r))
      (combineTuple op) 𝐈 := by
  obtain ⟨fD, hf, hk, hr⟩ := exists_occIdx_of_occLifts (𝐓𝐋𝐔) 𝐗 wsD (EvenProg.outPC (𝐓𝐋𝐔) 𝐗 wsD)
    hD (plusKey_occ_of_mem wsD hD j k r hj)
  have ht := occTwist_eq (𝐓𝐋𝐔) 𝐗 wsD (EvenProg.outPC (𝐓𝐋𝐔) 𝐗 wsD)
    (fun g _ _ hg => outPC_expandVars (𝐓𝐋𝐔) 𝐗 wsD g hg) hD (plusML X R ex) fD
  rw [← Fin.ext hf, ← hk, ← hr, ← ht]
  refine rootOcc_slot_transfer hT hD hmal hop hrel ho ?_ fD
  intro f hunit
  by_cases hperm : 1 ∈ plusOccPermitted hD f
  · exact plusSlotWord4_tau_of_permitted hD hmal hop f hperm
  by_cases he : 𝐭𝐃 f = 1
  · dsimp only
    rw [he, (plusSlotTwist X R ex).one]
    exact SlotWord4.one _ _
  exact hcopy f hunit hperm he

end Plus


end SymPlGH.Paper.Section14Record
