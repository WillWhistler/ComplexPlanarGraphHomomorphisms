module

public import SymPlGH.Paper.Section14PlusReaderCodes4
public import SymPlGH.Paper.Section14PlusKeyFrontVars

/-! # Slot graphs for a completed expression over a different text -/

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

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs SymPlGH.Paper.StepsRing

section
variable {L' : ExactFieldPresentation} (RT : RecordDatum L')
  (op : Fin RT.slotWidth → Fin RT.slotWidth → Fin RT.slotWidth → Fin RT.slotWidth)

/-- Four actions take the graph of the operation in a common sort to the graph of the operation. -/
def SlotWord4 (g₁ g₂ g₃ g : Equiv.Perm (Σ s, Fin (RT.slots s))) : Prop :=
  ∀ s (i₁ i₂ i₃ i : Fin (RT.slots s)),
    RT.globalSlot ⟨s,i⟩ = op (RT.globalSlot ⟨s,i₁⟩) (RT.globalSlot ⟨s,i₂⟩) (RT.globalSlot ⟨s,i₃⟩) →
      RT.globalSlot (g ⟨s,i⟩) = op (RT.globalSlot (g₁ ⟨s,i₁⟩)) (RT.globalSlot (g₂ ⟨s,i₂⟩))
        (RT.globalSlot (g₃ ⟨s,i₃⟩))

/-- Pointwise commutation on a domain. The fourth argument is the combined one. -/
def CommOn4 {A B : Type} (rel : B → B → B → B → Prop) (G : A → B) (comb : A → A → A → A)
    (dom : A → Prop) : Prop :=
  ∀ z₁ z₂ z₃, dom z₁ → dom z₂ → dom z₃ → rel (G z₁) (G z₂) (G z₃) (G (comb z₁ z₂ z₃))

end
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

variable (ws : WordProgram) {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)
  (op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
      Fin (plusTDatum X R ex).slotWidth)

/-- The completion laws with graph preservation at the leaves. -/
def PlusDecOp {S : CouponSignature (plusRD X R ex).letters} :
    Equiv.Perm (ClassVariant D DL DR C) → ∀ {u v : List (Fin (plusRD X R ex).letters)} (e : Expr S u v),
      ((Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
        Fin (plusTDatum X R ex).slotWidth) → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e) → Prop
  | r, _, _, .coupon k, lab => CommOn4 (SlotWord4 (plusTDatum X R ex) op)
      (fun z => twSlotList (plusTau X R ex) (lab z) (nodeTwist (𝐓𝐋𝐔).σ (S.input k) (S.output k) r))
      (combineTuple op) (plusInv (le_refl _) (plusX X R ex) ws hE words)
  | _, _, _, .id _, lab => ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z → lab z = 1
  | r, _, _, .read a, lab => (∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z → (lab z).1 = 1) ∧
      CommOn4 (ReaderCodes4 (plusTDatum X R ex) op ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] r) a))
        (fun z => (lab z).2.val) (combineTuple op) (plusInv (le_refl _) (plusX X R ex) ws hE words)
  | r, _, _, .comp (v := v) (w := w) f g, lab =>
      PlusDecOp r f (fun z => (lab z).2.1) ∧ PlusDecOp r g (fun z => (lab z).2.2) ∧
        ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
          (lab z).1 = Expr.top g (lab z).2.2 * plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ v w r) (Expr.top f (lab z).2.1)
  | r, _, _, .tensor (u := u) (v := v) (v' := v') f g, lab =>
      PlusDecOp (leftLift (𝐓𝐋𝐔).σ v' r) f (fun z => (lab z).2.1) ∧ PlusDecOp r g (fun z => (lab z).2.2) ∧
        ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
          (lab z).1 = Expr.top f (lab z).2.1 *
            plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ u v (leftLift (𝐓𝐋𝐔).σ v' r)) (Expr.top g (lab z).2.2)

end SymPlGH.Paper.Section14Record
