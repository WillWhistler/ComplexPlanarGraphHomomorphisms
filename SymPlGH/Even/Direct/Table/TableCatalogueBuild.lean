module

public import SymPlGH.Even.Direct.Table.TableCurrentCups

/-!
# The old-label catalogue of the replay table of an even datum exists

See Lemmas 14.13 and 14.20 and Section 14. The vacua, the current products and their
adjoints of both banks (TableProducts, TableProductsR), the current cups (TableCurrentCups) and the completed coupons of
the catalogue give the old-label catalogue of the table (`EvenTableLetters.OldCatalogue`).

* `EvenTableLetters.oldCatalogue`, `oldCatalogue_entry`, `exists_oldCatalogue`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C) {St : Bool → Type} {Cat : Type}

/-- The product current of two currents of a bank (for Lemma 14.13). -/
def tableProd : ∀ s, TableBank DL DR s → TableBank DL DR s → TableBank DL DR s
  | false, M₁, M₂ => (E.bankProductL M₁ M₂).output
  | true, M₁, M₂ => (E.bankProductR M₁ M₂).output

/-- The entries of the old labels: the flagged vacua, the product and adjoint product states, the completed
coupons, the current cups. -/
def oldEntry (Cpl : E.CompletedCoupons Cat) : TableLabel (TableBank DL DR) St Cat → List ℕ → E.K.K
  | .vacuum false M => E.vacStateL M
  | .vacuum true M => E.vacStateR M
  | .product false M₁ M₂ => E.productStateL M₁ M₂
  | .product true M₁ M₂ => E.productStateR M₁ M₂
  | .productAdjoint false M₁ M₂ => E.productAdjStateL M₁ M₂
  | .productAdjoint true M₁ M₂ => E.productAdjStateR M₁ M₂
  | .completed c => Cpl.entry c
  | .currentCup s M => E.cupState s M
  | _ => fun _ => 0

/-- **The old-label catalogue of the table** (Lemmas 14.13 and 14.21), given the completed coupons of the
catalogue (Lemma 14.20 read on the entrance catalogue): its entries are `oldEntry`. -/
def oldCatalogue (Cpl : E.CompletedCoupons Cat) : E.OldCatalogue St Cat := by
  have pvL := fun M₁ M₂ => E.productVacuumL M₁ M₂
  have pvR := fun M₁ M₂ => E.productVacuumR M₁ M₂
  have paL := fun M₁ M₂ => E.productAdjointVacuumL M₁ M₂
  have paR := fun M₁ M₂ => E.productAdjointVacuumR M₁ M₂
  choose σL hσL using pvL
  choose σR hσR using pvR
  choose τL hτL using paL
  choose τR hτR using paR
  refine {
    prod := E.tableProd
    word := Cpl.word
    entry := E.oldEntry Cpl
    letters := ?letters
    actual := ?actual
    natural := ?natural
    vacuumNatural := ?vac
    productScale := fun s => match s with | false => σL | true => σR
    productVacuum := ?pv
    productAdjointScale := fun s => match s with | false => τL | true => τR
    productAdjointVacuum := ?pa }
  case letters =>
    intro x hx a ha
    rcases x with ⟨s, M⟩ | ⟨s, M₁, M₂⟩ | ⟨s, M₁, M₂⟩ | c | ⟨s, n⟩ | ⟨s, M⟩ | s | ⟨s, M⟩ | ⟨s, M⟩ | ⟨s, M⟩
    all_goals try (simp [TableLabel.IsOld] at hx; done)
    · simp only [oldWord, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl; exact E.bankKey_mem s M
    · simp only [oldWord, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact E.bankKey_mem s _
    · simp only [oldWord, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact E.bankKey_mem s _
    · exact Cpl.letters c a ha
    · simp only [oldWord, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact E.bankKey_mem s M
  case actual =>
    intro x hx
    rcases x with ⟨s, M⟩ | ⟨s, M₁, M₂⟩ | ⟨s, M₁, M₂⟩ | c | ⟨s, n⟩ | ⟨s, M⟩ | s | ⟨s, M⟩ | ⟨s, M⟩ | ⟨s, M⟩
    all_goals try (simp [TableLabel.IsOld] at hx; done)
    · cases s
      · exact E.vacStateL_actual M
      · exact E.vacStateR_actual M
    · cases s
      · exact E.productStateL_actual M₁ M₂
      · exact E.productStateR_actual M₁ M₂
    · cases s
      · exact E.productAdjStateL_actual M₁ M₂
      · exact E.productAdjStateR_actual M₁ M₂
    · exact Cpl.actual c
    · exact E.cupState_actual s M
  case natural =>
    intro x hx hv s'
    rcases x with ⟨s, M⟩ | ⟨s, M₁, M₂⟩ | ⟨s, M₁, M₂⟩ | c | ⟨s, n⟩ | ⟨s, M⟩ | s | ⟨s, M⟩ | ⟨s, M⟩ | ⟨s, M⟩
    all_goals try (simp [TableLabel.IsOld] at hx; done)
    · have := hv s
      simp [TableLabel.isVacuum] at this
    · cases s
      · exact E.productStateL_natural s' M₁ M₂
      · exact E.productStateR_natural s' M₁ M₂
    · cases s
      · exact E.productAdjStateL_natural s' M₁ M₂
      · exact E.productAdjStateR_natural s' M₁ M₂
    · exact Cpl.natural c s'
    · exact E.cupState_natural s' s M
  case vac =>
    intro s M
    cases s
    · exact E.vacStateL_natural M
    · exact E.vacStateR_natural M
  case pv =>
    intro s M₁ M₂ n hn
    cases s
    · exact hσL M₁ M₂ n hn
    · exact hσR M₁ M₂ n hn
  case pa =>
    intro s M₁ M₂ a b ha hb
    cases s
    · exact hτL M₁ M₂ a b ha hb
    · exact hτR M₁ M₂ a b ha hb

end EvenTableLetters

end SymPlGH.Record.Direct
