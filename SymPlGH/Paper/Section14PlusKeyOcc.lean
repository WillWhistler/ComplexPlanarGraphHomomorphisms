module

public import SymPlGH.Paper.Section14PlusKeyGraph
public import SymPlGH.Paper.Section14PlusKeyDecode

/-! # The action of a variable coupon on the four related slots of the root text -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen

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

attribute [local instance] Classical.propDecidable

local notation "𝐓" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
local notation "𝐗" => plusX X R ex
local notation "𝐃" => plusTDatum X R ex
local notation "𝐁" => CExpr.selectOf (𝐗) ws hE
local notation "𝐎" => EvenProg.outPC (𝐓) (𝐗) ws
local notation "𝐮" => (𝐓).textWidth (plusTD_laws X R ex) (le_refl _) E (𝐁)
local notation "𝒵" => Fin (∑ j, (𝐮) j) → Fin (𝐃).slotWidth
local notation "𝐈" => plusInv (le_refl _) (𝐗) ws hE words
local notation "𝐠" z:max j:max =>
  (((List.ofFn (plusCodes ws hE z))[j]?).bind (Expr.decodePerm (textLabelCode (𝐃)))).getD 1

variable (ws : WordProgram) {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} (hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)
  {op : Fin (𝐃).slotWidth → Fin (𝐃).slotWidth → Fin (𝐃).slotWidth → Fin (𝐃).slotWidth}

local notation "𝐚" k:max ρ:max z:max j:max =>
  twSlotList (plusTau X R ex) (𝐠 z j)
    (nodeTwist (𝐓).σ ((plusRD X R ex).signature.input k) ((plusRD X R ex).signature.output k) ρ)

theorem plusSlotWord4_occ (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op)
    {z₁ z₂ z₃ : 𝒵} (h₁ : (𝐈) z₁) (h₂ : (𝐈) z₂) (h₃ : (𝐈) z₃)
    (j : ℕ) (k : Fin (plusRD X R ex).signature.coupons) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (hj : (CExpr.occLifts (𝐎) 1 c)[j]? = some (some (k, ρ))) :
    SlotWord4 (𝐃) op (𝐚 k ρ z₁ j) (𝐚 k ρ z₂ j) (𝐚 k ρ z₃ j) (𝐚 k ρ (combineTuple op z₁ z₂ z₃) j) := by
  obtain ⟨f, hf, hk, hρ⟩ := exists_occIdx_of_occLifts (𝐓) (𝐗) ws (𝐎) hE hj
  subst j k ρ
  have htw := occTwist_eq (𝐓) (𝐗) ws (𝐎)
    (fun g _ _ hg => outPC_expandVars (𝐓) (𝐗) ws g hg) hE (plusML X R ex) f
  rw [← htw]
  have h : (𝐈) (combineTuple op z₁ z₂ z₃) :=
    plusInv_preserved (le_refl _) (𝐗) ws hE hmal hop words z₁ z₂ z₃ h₁ h₂ h₃
  obtain ⟨hp₁, hb₁⟩ := plusKey_decode ws hE words h₁ f
  obtain ⟨hp₂, hb₂⟩ := plusKey_decode ws hE words h₂ f
  obtain ⟨hp₃, hb₃⟩ := plusKey_decode ws hE words h₃ f
  obtain ⟨_, hb⟩ := plusKey_decode ws hE words h f
  intro s i₁ i₂ i₃ i hi
  exact plus_ML2 _ _ hop s hp₁ hp₂ hp₃ (g := 𝐠 (combineTuple op z₁ z₂ z₃) ((𝐓).occIdx E (𝐁) f : ℕ))
    (fun p => by rw [hb p, hb₁ p, hb₂ p, hb₃ p]; rfl) i₁ i₂ i₃ i hi

theorem plusSlotWord4_coupon (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op)
    (j : Fin ps.length) (k : Fin (plusRD X R ex).signature.coupons) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (hj : (ps.get j, k, ρ) ∈ Expr.couponLifts (𝐓).σ 1 E) :
    CommOn4 (SlotWord4 (𝐃) op) (fun z => 𝐚 k ρ z (j : ℕ)) (combineTuple op) (𝐈) :=
  fun _ _ _ h₁ h₂ h₃ => plusSlotWord4_occ ws hE words hmal hop h₁ h₂ h₃ j.val k ρ
    (plusKey_occ_of_mem ws hE j k ρ hj)


end SymPlGH.Paper.Section14Record
