module

public import SymPlGH.Paper.Section14PlusKeyGraphRoot
public import SymPlGH.Paper.Section14PlusKeyGraphWord
public import SymPlGH.Paper.Section14PlusKeyGraphLeaf
public import SymPlGH.Paper.Section14PlusHiddenCodes4

/-! # Decorations of a completed expression pulled to a different text -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Paper.Section14Composite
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

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth
/-- The completion of prescribed labels of the expansion. -/
local notation "𝐟𝐢𝐥𝐥" => SymPlGH.Evaluation.Odd.Record.fillL (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X R ex))
  (plusRD_readerCount_pos X R ex) (plusAct X R ex)

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
    Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}

variable {wsD : WordProgram} {cD : CExpr (plusRD X R ex).signature} {ED : Expr (plusRD X R ex).signature [] []}
  {psD : List ℕ} (hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD))
local notation "𝒵𝐃" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) ED
  (CExpr.selectOf (plusX X R ex) wsD hD) j) → Fin (plusTDatum X R ex).slotWidth
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

variable {op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
    Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth}

local notation "𝐃" => plusTDatum X R ex
local notation "𝐠" z => leafSlot (𝐓𝐋𝐔) (textLabelCode (𝐃)) (plusX X R ex) wsD cD (plusTau X R ex)
    (List.ofFn (plusCodes wsD hD (pull z)))

/-- All the free words of the second expression commute on the original domain. -/
theorem plusLeafWord_commOn4 (pull : 𝒵 → 𝒵𝐃)
    (hc : ∀ (j : Fin psD.length) (k : Fin (plusRD X R ex).signature.coupons) r,
      (psD.get j, k, r) ∈ Expr.couponLifts (𝐓𝐋𝐔).σ 1 ED →
      CommOn4 (SlotWord4 (plusTDatum X R ex) op)
        (fun z => twSlotList (plusTau X R ex)
          (decMember (textLabelCode (plusTDatum X R ex)) (plusCodes wsD hD (pull z) j))
          (nodeTwist (𝐓𝐋𝐔).σ ((plusRD X R ex).signature.input k) ((plusRD X R ex).signature.output k) r))
        (combineTuple op) (plusInv (le_refl _) (plusX X R ex) ws hE words))
    (W : FreeGroup ℕ) :
    CommOn4 (SlotWord4 (𝐃) op) (fun z => FreeGroup.lift (𝐠 z) W)
      (combineTuple op) (plusInv (le_refl _) (plusX X R ex) ws hE words) := by
  intro z₁ z₂ z₃ h₁ h₂ h₃
  refine SlotWord4.word (fun j => plusLeafSlot_commOn4 hD pull hc j _ _ _ h₁ h₂ h₃) ?_ W
  intro j
  obtain ⟨π,hπ⟩ := plusLeafSlot_sort X R ex wsD cD j
  exact ⟨π, hπ _, hπ _, hπ _, hπ _⟩

/-- It suffices to check the variable readers and coupons of the linked text. -/
theorem plusPresNum_commOn4 (pull : 𝒵 → 𝒵𝐃) (hmal : IsMalTsev op)
    (hc : ∀ (j : Fin psD.length) (k : Fin (plusRD X R ex).signature.coupons) r,
      (psD.get j, k, r) ∈ Expr.couponLifts (𝐓𝐋𝐔).σ 1 ED →
      CommOn4 (SlotWord4 (plusTDatum X R ex) op)
        (fun z => twSlotList (plusTau X R ex)
          (decMember (textLabelCode (plusTDatum X R ex)) (plusCodes wsD hD (pull z) j))
          (nodeTwist (𝐓𝐋𝐔).σ ((plusRD X R ex).signature.input k) ((plusRD X R ex).signature.output k) r))
        (combineTuple op) (plusInv (le_refl _) (plusX X R ex) ws hE words))
    (hv : ∀ (v : Fin psD.length) (a : Fin (plusTDatum X R ex).letters),
      (𝐓𝐋𝐔).kindAt 1 ED (psD.get v) = .reader a →
      CommOn4 (ReaderCodes4 (plusTDatum X R ex) op a) (fun z => (plusCodes wsD hD (pull z) v).val)
        (combineTuple op) (plusInv (le_refl _) (plusX X R ex) ws hE words))
    (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X R ex) wsD cD)
    (hleafU : ∀ c' : CExpr (plusRD X R ex).signature, SymPlGH.Evaluation.Odd.Record.IsLeafC c' → (∀ k, c' ≠ .occ k) →
      ∀ {E' : Σ u v, Expr (plusRD X R ex).signature u v} {ps' : List ℕ},
        CExpr.expandVars (plusX X R ex) wsD c' = some (E', ps') → wordPerm (𝐓𝐋𝐔).σ E'.1 = wordPerm (𝐓𝐋𝐔).σ E'.2.1) :
    ∀ j, j < Expr.arity ED → ∀ a l, (𝐓𝐋𝐔).kindAt 1 ED j = .reader ((𝐓𝐋𝐔).lo l a) →
      CommOn4 (ReaderCodes4 (plusTDatum X R ex) op ((𝐓𝐋𝐔).lo l a))
        (fun z => (plusPresNum wsD hD (plusHiddenName wsD hD (plusDiscTurns wsD hD)) (pull z) j a).val)
        (combineTuple op) (plusInv (le_refl _) (plusX X R ex) ws hE words) := by
  intro j hj a l hk z₁ z₂ z₃ h₁ h₂ h₃
  exact plusPresNum_readerCodes4 (fun i => hmal.1 i i)
    (fun v a ha => hv v a ha _ _ _ h₁ h₂ h₃)
    (fun W => plusLeafWord_commOn4 hD pull hc W _ _ _ h₁ h₂ h₃)
    hpass hleafU j hj a l hk

end SymPlGH.Paper.Section14Record
