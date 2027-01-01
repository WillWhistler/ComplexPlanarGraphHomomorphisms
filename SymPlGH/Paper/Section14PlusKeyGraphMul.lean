module

public import SymPlGH.Paper.Section14PlusKeyGraph

/-!
# The graph law of slot words under products (Lemma 14.54, proof of Lemma 14.36)

The pointwise graph law `SlotWord4` of four slot words holds for the unit and passes to products and to twisted
products (`SlotWord4.one`, `SlotWord4.mul`, `SlotWord4.tw_mul`), and to slots whose sorts agree propositionally
(`SlotWord4.apply_slots`).
-/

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
variable {L' : ExactFieldPresentation} {RT : RecordDatum L'}
  {op : Fin RT.slotWidth → Fin RT.slotWidth → Fin RT.slotWidth → Fin RT.slotWidth}
local notation "S" => Σ s, Fin (RT.slots s)
variable {g₁ g₂ g₃ g f₁ f₂ f₃ f : Equiv.Perm (S)}

/-- The pointwise graph law also holds for slots whose sorts agree propositionally. -/
theorem SlotWord4.apply_slots (hg : SlotWord4 RT op g₁ g₂ g₃ g)
    {x₁ x₂ x₃ x : S} (h₁ : x₁.1 = x.1) (h₂ : x₂.1 = x.1) (h₃ : x₃.1 = x.1)
    (hx : RT.globalSlot x = op (RT.globalSlot x₁) (RT.globalSlot x₂) (RT.globalSlot x₃)) :
    RT.globalSlot (g x) = op (RT.globalSlot (g₁ x₁)) (RT.globalSlot (g₂ x₂)) (RT.globalSlot (g₃ x₃)) := by
  rcases x₁ with ⟨s₁, i₁⟩
  rcases x₂ with ⟨s₂, i₂⟩
  rcases x₃ with ⟨s₃, i₃⟩
  rcases x with ⟨s, i⟩
  change s₁ = s at h₁
  change s₂ = s at h₂
  change s₃ = s at h₃
  subst s₁ s₂ s₃
  exact hg _ _ _ _ _ hx

theorem SlotWord4.one (RT : RecordDatum L')
    (op : Fin RT.slotWidth → Fin RT.slotWidth → Fin RT.slotWidth → Fin RT.slotWidth) :
    SlotWord4 RT op 1 1 1 1 := fun _ _ _ _ _ h => h

theorem SlotWord4.mul (hg : SlotWord4 RT op g₁ g₂ g₃ g)
    (hf : SlotWord4 RT op f₁ f₂ f₃ f)
    (π : Equiv.Perm RT.sorts)
    (h₁ : ∀ x, (f₁ x).1 = π x.1) (h₂ : ∀ x, (f₂ x).1 = π x.1)
    (h₃ : ∀ x, (f₃ x).1 = π x.1) (h : ∀ x, (f x).1 = π x.1) :
    SlotWord4 RT op (g₁ * f₁) (g₂ * f₂) (g₃ * f₃) (g * f) := by
  intro s i₁ i₂ i₃ i hi
  exact hg.apply_slots ((h₁ ⟨s, i₁⟩).trans (h ⟨s, i⟩).symm) ((h₂ ⟨s, i₂⟩).trans (h ⟨s, i⟩).symm)
    ((h₃ ⟨s, i₃⟩).trans (h ⟨s, i⟩).symm) (hf _ _ _ _ _ hi)
end

variable {op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
      Fin (plusTDatum X R ex).slotWidth}

theorem SlotWord4.tw_mul {t t' : Equiv.Perm (ClassVariant D DL DR C)}
    {g₁ g₂ g₃ g f₁ f₂ f₃ f : (plusTDatum X R ex).Perms}
    (hg : SlotWord4 (plusTDatum X R ex) op (twSlotList (plusTau X R ex) g₁ t)
        (twSlotList (plusTau X R ex) g₂ t)
        (twSlotList (plusTau X R ex) g₃ t)
        (twSlotList (plusTau X R ex) g t))
    (hf : SlotWord4 (plusTDatum X R ex) op (twSlotList (plusTau X R ex) f₁ t')
        (twSlotList (plusTau X R ex) f₂ t')
        (twSlotList (plusTau X R ex) f₃ t')
        (twSlotList (plusTau X R ex) f t')) :
    SlotWord4 (plusTDatum X R ex) op
      (twSlotList (plusTau X R ex) (g₁ * plusAct X R ex t f₁) (t * t'))
      (twSlotList (plusTau X R ex) (g₂ * plusAct X R ex t f₂) (t * t'))
      (twSlotList (plusTau X R ex) (g₃ * plusAct X R ex t f₃) (t * t'))
      (twSlotList (plusTau X R ex) (g * plusAct X R ex t f) (t * t')) := by
  simp only [twSlotList_mul (plusTau X R ex) (plusAct X R ex) (plusSlotTwist X R ex).act (plusSlotTwist X R ex).mul]
  obtain ⟨π, hπ⟩ := (plusSlotTwist X R ex).sort t'
  exact hg.mul hf π (fun x => hπ x) (fun x => hπ x) (fun x => hπ x) (fun x => hπ x)

end SymPlGH.Paper.Section14Record
