module

public import SymPlGH.Tensor.Category.TensorPow
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Retracts of single tensor powers

See Section 13.

In a monoidal category, the objects that are retracts of a single tensor power of a fixed object `V₀`
(`IsPowRetract V₀`) contain the unit and `V₀`, are closed under tensor products (the powers add,
`powAddIso`) and under retracts, and contain every zero object. A factor `X a` of a tensor product of
objects `X b` with split units `𝟙 → X b → 𝟙` is a retract of the product (`exists_retract_listObj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Limits

section PowRetract

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The tensor product of a list of objects, nested to the right. -/
def listObj {β : Type*} (X : β → C) : List β → C
  | [] => 𝟙_ C
  | b :: l => X b ⊗ listObj X l

variable {β : Type*} (X : β → C) (v : ∀ b, 𝟙_ C ⟶ X b) (w : ∀ b, X b ⟶ 𝟙_ C)

/-- The unit splits off a product of objects with split units. -/
theorem exists_unit_listObj : ∀ (l : List β), (∀ b ∈ l, v b ≫ w b = 𝟙 _) →
    ∃ (u : 𝟙_ C ⟶ listObj X l) (u' : listObj X l ⟶ 𝟙_ C), u ≫ u' = 𝟙 _
  | [], _ => ⟨𝟙 _, 𝟙 _, Category.id_comp _⟩
  | b :: l, h => by
    obtain ⟨u, u', hu⟩ := exists_unit_listObj l fun c hc => h c (List.mem_cons_of_mem _ hc)
    have e : ((λ_ _).inv ≫ (v b ⊗ₘ u) : 𝟙_ C ⟶ X b ⊗ listObj X l) ≫ ((w b ⊗ₘ u') ≫ (λ_ _).hom) = 𝟙 _ := by
      rw [Category.assoc, ← Category.assoc (v b ⊗ₘ u), MonoidalCategory.tensorHom_comp_tensorHom,
        h b List.mem_cons_self, hu, MonoidalCategory.id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]
    exact ⟨_, _, e⟩

/-- **A factor with split units is a retract of the product.** -/
theorem exists_retract_listObj : ∀ (l : List β), (∀ b ∈ l, v b ≫ w b = 𝟙 _) → ∀ {a : β}, a ∈ l →
    ∃ (i : X a ⟶ listObj X l) (p : listObj X l ⟶ X a), i ≫ p = 𝟙 _
  | [], _, _, ha => absurd ha List.not_mem_nil
  | b :: l, h, a, ha => by
    classical
    have hl : ∀ c ∈ l, v c ≫ w c = 𝟙 _ := fun c hc => h c (List.mem_cons_of_mem _ hc)
    by_cases hab : a = b
    · subst hab
      obtain ⟨u, u', hu⟩ := exists_unit_listObj X v w l hl
      have e : ((ρ_ _).inv ≫ (X a ◁ u) : X a ⟶ X a ⊗ listObj X l) ≫ ((X a ◁ u') ≫ (ρ_ _).hom) = 𝟙 _ := by
        rw [Category.assoc, ← Category.assoc (X a ◁ u), ← MonoidalCategory.whiskerLeft_comp, hu,
          MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
      exact ⟨_, _, e⟩
    · have ha' : a ∈ l := by
        rcases List.mem_cons.1 ha with h1 | h1
        · exact absurd h1 hab
        · exact h1
      obtain ⟨i, p, hp⟩ := exists_retract_listObj l hl ha'
      have e : ((λ_ _).inv ≫ (v b ⊗ₘ i) : X a ⟶ X b ⊗ listObj X l) ≫ ((w b ⊗ₘ p) ≫ (λ_ _).hom) = 𝟙 _ := by
        rw [Category.assoc, ← Category.assoc (v b ⊗ₘ i), MonoidalCategory.tensorHom_comp_tensorHom,
          h b List.mem_cons_self, hp, MonoidalCategory.id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]
      exact ⟨_, _, e⟩

end PowRetract

end SymPlGH.Evaluation.Odd.Record
