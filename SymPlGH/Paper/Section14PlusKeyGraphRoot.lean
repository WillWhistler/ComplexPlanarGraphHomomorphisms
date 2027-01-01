module

public import SymPlGH.Paper.Section14PlusKeyGraphRestrict
public import SymPlGH.Paper.Section14PlusKeyGraphMul
public import SymPlGH.Paper.Section14PlusKeyFrontVars

/-! # Decorations of a completed expression pulled to a different text -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite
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

theorem plusRootLab_decOp_pull
    (hid : 𝒵𝐃 → ℕ → Fin (textLabelCount (plusTDatum X R ex))) (pull : 𝒵 → 𝒵𝐃)
    (hc : ∀ (j : Fin psD.length) (k : Fin (plusRD X R ex).signature.coupons) r,
      (psD.get j, k, r) ∈ Expr.couponLifts (𝐓𝐋𝐔).σ 1 ED →
      CommOn4 (SlotWord4 (plusTDatum X R ex) op)
        (fun z => twSlotList (plusTau X R ex)
          (decMember (textLabelCode (plusTDatum X R ex)) (plusCodes wsD hD (pull z) j))
          (nodeTwist (𝐓𝐋𝐔).σ ((plusRD X R ex).signature.input k) ((plusRD X R ex).signature.output k) r))
        (combineTuple op) (plusInv (le_refl _) (plusX X R ex) ws hE words))
    (hr : ∀ j, j < Expr.arity ED → ∀ a l, (𝐓𝐋𝐔).kindAt 1 ED j = .reader ((𝐓𝐋𝐔).lo l a) →
      CommOn4 (ReaderCodes4 (plusTDatum X R ex) op ((𝐓𝐋𝐔).lo l a))
        (fun z => (plusPresNum wsD hD hid (pull z) j a).val)
        (combineTuple op) (plusInv (le_refl _) (plusX X R ex) ws hE words)) :
    PlusDecOp ws hE words op 1 ED (fun z => plusRootLab wsD hD hid (pull z)) := by
  refine plusDecOp_fillL 1 ED (fun z => plusRootPres wsD hD hid (pull z))
    (fun k lab' _ _ o r' h => ?_) (fun a lab' _ _ o r' h => ?_)
  · have hl := h.fillL (fun z => plusRootPres wsD hD hid (pull z)) rfl
    have hk : (𝐓𝐋𝐔).kindAt 1 ED (0 + o) = .perm := DiscAt.kindAt (𝐓𝐋𝐔) h 0 (by simp [Expr.arity])
    rw [Nat.zero_add] at hk
    by_cases ho : o ∈ psD
    · obtain ⟨j, hj⟩ := List.mem_iff_get.mp ho
      subst hl
      change CommOn4 _ (fun z => twSlotList (plusTau X R ex) (((plusRootPres wsD hD hid (pull z) (0 + o)).map
        (decMember (textLabelCode (plusTDatum X R ex)))).getD 1) _) _ _
      simp only [Nat.zero_add, ← hj, plusRootPres_sel, Option.map_some, Option.getD_some]
      exact hc j k r' (by rw [hj]; exact h.mem_couponLifts)
    · subst hl
      have ht := untwisted_coupon_nodeTwist (h.untwisted_of_forcedOff _ (plusX_forcedOff wsD cD hD) ho) r'
      have he : ∀ z : 𝒵, (((plusRootPres wsD hD hid (pull z) (0 + o)).map
          (decMember (textLabelCode (plusTDatum X R ex)))).getD 1) = 1 := by
        intro z
        rw [Nat.zero_add, plusRootPres_perm hid (pull z) (by rwa [exists_get_iff_mem]) hk]
        rfl
      change CommOn4 _ (fun z => twSlotList (plusTau X R ex) (((plusRootPres wsD hD hid (pull z) (0 + o)).map
        (decMember (textLabelCode (plusTDatum X R ex)))).getD 1) _) _ _
      simp only [he, ht, twSlotList_one, (plusSlotTwist X R ex).one]
      exact fun _ _ _ _ _ _ => SlotWord4.one _ _
  · have hl := h.fillL (fun z => plusRootPres wsD hD hid (pull z)) rfl
    have hk : (𝐓𝐋𝐔).kindAt 1 ED (1 + o) = .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] r') a) :=
      DiscAt.kindAt (𝐓𝐋𝐔) h 1 (by simp [Expr.arity])
    have hb := DiscAt.arity_le h
    simp only [Expr.arity] at hb
    have hs := hr (1 + o) (by omega) a _ hk
    subst hl
    exact ⟨fun z _ => rfl, hs⟩

end SymPlGH.Paper.Section14Record
