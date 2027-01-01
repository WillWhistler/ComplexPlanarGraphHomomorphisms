module

public import SymPlGH.Paper.Section14PlusKeyGraphMul

/-! # Graph preservation at the leaves of the compressed expression -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs SymPlGH.Paper.StepsRing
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
  {op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
      Fin (plusTDatum X R ex).slotWidth}

variable {wsD : WordProgram} {cD : CExpr (plusRD X R ex).signature} {ED : Expr (plusRD X R ex).signature [] []}
  {psD : List ℕ} (hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD))
local notation "𝒵𝐃" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) ED
  (CExpr.selectOf (plusX X R ex) wsD hD) j) → Fin (plusTDatum X R ex).slotWidth

local notation "𝐓𝐃" => plusTDatum X R ex
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (𝐓𝐃)

variable (X R ex wsD cD) in
/-- The sort action of a leaf is determined by its occurrence twist, independently of the tuple. -/
theorem plusLeafSlot_sort (j : ℕ) :
    ∃ π : Equiv.Perm (𝐓𝐃).sorts, ∀ y x,
      (leafSlot (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusX X R ex) wsD cD (plusTau X R ex) y j x).1 = π x.1 := by
  obtain ⟨π, hπ⟩ := (plusSlotTwist X R ex).sort
    (liftLeafTwist (𝐓𝐋𝐔) (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) wsD) cD j)
  refine ⟨π, fun y x => ?_⟩
  rw [leafSlot, liftLeaf_snd]
  exact hπ x

/-- Graph preservation for the coupon labels suffices at every variable.
A non-occurrence leaf acts by the identity on all four tuples. -/
theorem plusLeafSlot_commOn4 (pull : 𝒵 → 𝒵𝐃)
    (hc : ∀ (j : Fin psD.length) (k : Fin (plusRD X R ex).signature.coupons) r,
      (psD.get j, k, r) ∈ Expr.couponLifts (𝐓𝐋𝐔).σ 1 ED →
      CommOn4 (SlotWord4 (𝐓𝐃) op)
        (fun z => twSlotList (plusTau X R ex) (decMember (𝐜𝐨𝐝𝐞) (plusCodes wsD hD (pull z) j))
          (nodeTwist (𝐓𝐋𝐔).σ ((plusRD X R ex).signature.input k) ((plusRD X R ex).signature.output k) r))
        (combineTuple op) (plusInv (le_refl _) (plusX X R ex) ws hE words))
    (j : ℕ) :
    CommOn4 (SlotWord4 (𝐓𝐃) op)
      (fun z => leafSlot (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusX X R ex) wsD cD (plusTau X R ex)
        (List.ofFn (plusCodes wsD hD (pull z))) j)
      (combineTuple op) (plusInv (le_refl _) (plusX X R ex) ws hE words) := by
  rcases ho : (CExpr.occLifts (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) wsD) 1 cD)[j]? with _ | (_ | ⟨k, r⟩)
  · simp only [leafSlot, liftLeaf, ho, twSlotList_one, (plusSlotTwist X R ex).one]
    exact fun _ _ _ _ _ _ => SlotWord4.one _ _
  · simp only [leafSlot, liftLeaf, ho, twSlotList_one, (plusSlotTwist X R ex).one]
    exact fun _ _ _ _ _ _ => SlotWord4.one _ _
  obtain ⟨p, hp, hm⟩ := occLifts_couponLifts (𝐓𝐋𝐔).σ (plusX X R ex) wsD
    (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) wsD)
    (fun g _ _ hg => outPC_expandVars (𝐓𝐋𝐔) (plusX X R ex) wsD g hg) cD hD 1 j k r ho
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  simp only [leafSlot, liftLeaf, ho, List.getElem?_ofFn, dite_eq_left hj, Option.bind_some]
  exact hc ⟨j, hj⟩ k r hm

end SymPlGH.Paper.Section14Record
