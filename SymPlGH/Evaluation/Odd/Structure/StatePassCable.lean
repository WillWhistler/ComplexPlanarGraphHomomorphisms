module

public import SymPlGH.Evaluation.Odd.Structure.BlockUnits
/-!
# A state passing two letters passes their cable Lemmas 13.19 and 15.16

Lemma 15.16 (the copies pass the letters of the wire; the passage through a word is the cable
of the passages through its letters), Lemma 13.19.

In a monoidal category, a state `x : 𝟙 → Z` *passes* `a : Z ⊗ U → U ⊗ Z` when `(x ⊗ 1) a = 1 ⊗ x` up to the
unitors (`StatePassesThrough`). A state passing `a` and `b` passes their cable
`α⁻¹ (a ⊗ 1) α (1 ⊗ b) α⁻¹ : Z ⊗ (U ⊗ W) → (U ⊗ W) ⊗ Z` (`StatePassesThrough.cable`), and the adjoint form follows for
unitary passages (`StatePassesThrough.back`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A state passes a passage** `a : Z ⊗ U → U ⊗ Z`: `(x ⊗ 1) a = 1 ⊗ x` up to the unitors. -/
def StatePassesThrough {Z U : C} (x : 𝟙_ C ⟶ Z) (a : Z ⊗ U ⟶ U ⊗ Z) : Prop :=
  (λ_ U).inv ≫ (x ▷ U) ≫ a = (ρ_ U).inv ≫ (U ◁ x)

/-- The cable of two passages: `Z` passes `U`, then `W`. -/
def statePassCable {Z U W : C} (a : Z ⊗ U ⟶ U ⊗ Z) (b : Z ⊗ W ⟶ W ⊗ Z) : Z ⊗ (U ⊗ W) ⟶ (U ⊗ W) ⊗ Z :=
  (α_ Z U W).inv ≫ (a ▷ W) ≫ (α_ U Z W).hom ≫ (U ◁ b) ≫ (α_ U W Z).inv

/-- **A state passing two passages passes their cable.** -/
theorem StatePassesThrough.cable {Z U W : C} {x : 𝟙_ C ⟶ Z} {a : Z ⊗ U ⟶ U ⊗ Z} {b : Z ⊗ W ⟶ W ⊗ Z}
    (ha : StatePassesThrough x a) (hb : StatePassesThrough x b) : StatePassesThrough x (statePassCable a b) := by
  unfold StatePassesThrough at *
  unfold statePassCable
  have ha' : ((λ_ U).inv ▷ W) ≫ ((x ▷ U) ▷ W) ≫ (a ▷ W) = ((ρ_ U).inv ▷ W) ≫ ((U ◁ x) ▷ W) := by
    simp only [← MonoidalCategory.comp_whiskerRight, ha]
  have hb' : (U ◁ (λ_ W).inv) ≫ (U ◁ (x ▷ W)) ≫ (U ◁ b) = (U ◁ (ρ_ W).inv) ≫ (U ◁ (W ◁ x)) := by
    simp only [← MonoidalCategory.whiskerLeft_comp, hb]
  have e1 : (λ_ (U ⊗ W)).inv ≫ (x ▷ (U ⊗ W)) ≫ (α_ Z U W).inv = ((λ_ U).inv ▷ W) ≫ ((x ▷ U) ▷ W) := by
    monoidal
  have e2 : ((ρ_ U).inv ▷ W) ≫ ((U ◁ x) ▷ W) ≫ (α_ U Z W).hom = (U ◁ (λ_ W).inv) ≫ (U ◁ (x ▷ W)) := by
    monoidal
  have e3 : (U ◁ (ρ_ W).inv) ≫ (U ◁ (W ◁ x)) ≫ (α_ U W Z).inv = (ρ_ (U ⊗ W)).inv ≫ ((U ⊗ W) ◁ x) := by
    monoidal
  rw [reassoc_of% e1, reassoc_of% ha', reassoc_of% e2, reassoc_of% hb', e3]

/-- **A state passing an invertible passage passes its inverse backwards**: `(1 ⊗ x) a⁻¹ = x ⊗ 1`. -/
theorem StatePassesThrough.back {Z U : C} {x : 𝟙_ C ⟶ Z} {a : Z ⊗ U ⟶ U ⊗ Z} {a' : U ⊗ Z ⟶ Z ⊗ U}
    (ha : StatePassesThrough x a) (hinv : a ≫ a' = 𝟙 _) : (ρ_ U).inv ≫ (U ◁ x) ≫ a' = (λ_ U).inv ≫ (x ▷ U) := by
  unfold StatePassesThrough at ha
  rw [← Category.assoc, ← ha]
  simp only [Category.assoc, hinv, Category.comp_id]

end SymPlGH.Evaluation.Odd.Structure
