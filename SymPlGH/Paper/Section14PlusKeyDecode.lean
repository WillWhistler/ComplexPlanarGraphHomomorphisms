module

public import SymPlGH.Paper.Section14DiscRoot
public import SymPlGH.Paper.Section14MovingNamesExpansion
public import SymPlGH.Even.Direct.Route.RouteKeyFibres

/-! # Decoding a variable coupon in the root text -/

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

theorem plusKey_decode {z : 𝒵} (hz : (𝐈) z) (f : Fin (Fintype.card ((𝐓).OccVar E (𝐁)))) :
    let j := (𝐓).occIdx E (𝐁) f
    (𝐠 z (j : ℕ)) ∈ plusPermitted (occCoupon (𝐓) (𝐗) ws (𝐎) hE f)
        ((𝐓).nodeClassAt (plusML X R ex) E ((𝐁) j : ℕ)) ∧
      ∀ i, (𝐃).slotBlock (le_refl _) (𝐠 z (j : ℕ)) i =
        SymPlGH.Evaluation.Summation.blocksOf (𝐮) z j
          (Fin.cast ((𝐓).textWidth_occ (plusTD_laws X R ex) (le_refl _) E (𝐁) f).symm i) := by
  have hκ : Expr.kindShape ((𝐓).liftKindAt 1 E ((𝐁) ((𝐓).occIdx E (𝐁) f))).kindIndex = .perm := by
    rw [(𝐓).kindShape_kindIndex_liftKindAt, (𝐓).liftKindAt_occIdx]
  obtain ⟨g, _, hc, hb⟩ :=
    LiftedLetters.kindBlocks_perm (plusTD_laws X R ex) (le_refl _) (textLabelCode (𝐃)) hκ
      (plusCodes_names hz ((𝐓).occIdx E (𝐁) f))
  have he : (𝐠 z ((𝐓).occIdx E (𝐁) f : ℕ)) = g := by
    rw [List.getElem?_ofFn]
    simp only [((𝐓).occIdx E (𝐁) f).isLt, ↓reduceDIte, Fin.eta, Option.bind_some]
    rw [hc, Expr.decodePerm_code]
    rfl
  dsimp only
  rw [he]
  obtain ⟨g', hmem, hb'⟩ := hz.2.1 f
  have hgg : g = g' := (𝐃).slotBlock_injective (le_refl _)
    (funext fun i => (hb i).symm.trans (congrFun hb' i))
  exact ⟨hgg.symm ▸ hmem, fun i => (hb i).symm⟩

include hE in
theorem plusKey_occ_of_mem (j : Fin ps.length) (k : Fin (plusRD X R ex).signature.coupons)
    (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (hj : (ps.get j, k, ρ) ∈ Expr.couponLifts (𝐓).σ 1 E) :
    (CExpr.occLifts (𝐎) 1 c)[j.val]? = some (some (k, ρ)) := by
  have hc := Expr.coordCoupon_of_mem_couponLifts (𝐓).σ 1 E _ hj
  have hk := (𝐓).liftKinds_getElem?_of_coordCoupon 1 E (ps.get j) k hc
  have hperm : (𝐓).liftKindAt 1 E ((𝐁) j) = .perm := by
    exact (List.getElem?_eq_some_iff.mp hk).2
  set f := Fintype.equivFin ((𝐓).OccVar E (𝐁)) ⟨j, hperm⟩ with hfdef
  have hf : (𝐓).occIdx E (𝐁) f = j := by
    unfold LiftedLetters.occIdx
    rw [hfdef, Equiv.symm_apply_apply]
  have hmem := mem_couponLifts_occIdx (𝐓) (𝐗) ws (𝐎)
    (fun g _ _ hg => outPC_expandVars (𝐓) (𝐗) ws g hg) hE f
  rw [hf, CExpr.selectOf_apply] at hmem
  have hu := Expr.couponLifts_unique (𝐓).σ 1 E _ hj _ hmem rfl
  simp only [Prod.mk.injEq, true_and] at hu
  rw [hu.1, hu.2, ← hf]
  exact occLifts_occIdx (𝐓) (𝐗) ws (𝐎) hE f


end SymPlGH.Paper.Section14Record
