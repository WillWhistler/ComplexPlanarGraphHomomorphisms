module

public import SymPlGH.Paper.Section14PlusKeyGraph
public import SymPlGH.Paper.Section14PlusTextDiscKeysInv

/-! # Copy permutations at unit-permitting coupons -/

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

local notation "𝐔" => plusRD X R ex
local notation "𝐓₀" => routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
local notation "𝐜" t:max => plusTau X R ex t
variable {op : Fin (𝐃).slotWidth → Fin (𝐃).slotWidth → Fin (𝐃).slotWidth → Fin (𝐃).slotWidth}

theorem plusSlotWord4_tau_of_coupon (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op)
    (k : Fin (𝐔).signature.coupons) (β : (𝐓₀).ExtClass (plusML X R ex)) (h1 : 1 ∈ plusPermitted k β) :
    let t := plusCouponTwist k β
    SlotWord4 (𝐃) op (𝐜 t) (𝐜 t) (𝐜 t) (𝐜 t) := by
  have h : SlotWord4 (𝐃) op (plusMove k β 1) (plusMove k β 1) (plusMove k β 1) (plusMove k β 1) :=
    fun s i₁ i₂ i₃ i hi => plus_ML2 k β hop s h1 h1 h1 (g := 1)
      (fun p => (hmal.1 _ _).symm) i₁ i₂ i₃ i hi
  unfold plusMove at h
  rw [twSlotList_one] at h
  exact h

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps))

local notation "𝐁" => CExpr.selectOf (𝐗) ws hE
local notation "𝐎" => EvenProg.outPC (𝐓) (𝐗) ws
local notation "𝐅" => Fin (Fintype.card ((𝐓).OccVar E (𝐁)))
local notation "𝐩" f:max => plusTau X R ex (plusOccTwist (𝐗) ws hE f)

theorem plusSlotWord4_tau_of_permitted (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op)
    (f : 𝐅) (h1 : 1 ∈ plusOccPermitted hE f) :
    SlotWord4 (𝐃) op (𝐩 f) (𝐩 f) (𝐩 f) (𝐩 f) :=
  plusSlotWord4_tau_of_coupon hmal hop (occCoupon (𝐓) (𝐗) ws (𝐎) hE f)
    ((𝐓).nodeClassAt (plusML X R ex) E ((𝐁) ((𝐓).occIdx E (𝐁) f) : ℕ)) h1


end SymPlGH.Paper.Section14Record
