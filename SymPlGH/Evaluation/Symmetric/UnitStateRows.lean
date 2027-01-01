module

public import SymPlGH.Literature.CompactOpeningRegularRepresentation

/-!
# Row states from a faithful state on the scalars

Lemma 17.16 (positivity on a unit component). In a monoidal dagger category with
right duals, a linear functional on the scalars that is real on the dagger, nonnegative on the
squares `g ≫ g†` of arrows out of the unit and zero there only for `g = 0`, gives at every object a
faithful positive row state: the functional of the closure `η ≫ (a ▷ Xᘁ) ≫ η†` (`rowOfUnitState`).
Positivity: the closure of `f ≫ f†` is the square of `η ≫ (f ▷ Xᘁ)`; faithfulness: `f` is recovered
from `η ≫ (f ▷ Xᘁ)` by the snake.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.ComplexDagger

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C] (d : MonoidalDagger C)

/-- **A faithful state on the scalars**: real on the dagger, nonnegative and faithful on the
squares of arrows out of the unit. -/
structure UnitState where
  toLinear : (𝟙_ C ⟶ 𝟙_ C) →ₗ[ℂ] ℂ
  hermitian : ∀ a, toLinear (d.adjoint a) = star (toLinear a)
  positive : ∀ {Z : C} (g : 𝟙_ C ⟶ Z), 0 ≤ (toLinear (g ≫ d.adjoint g)).re
  faithful : ∀ {Z : C} (g : 𝟙_ C ⟶ Z), toLinear (g ≫ d.adjoint g) = 0 → g = 0

variable {d}

/-- The closure of an endomorphism against its right dual. -/
def closure (X : C) : (X ⟶ X) →ₗ[ℂ] (𝟙_ C ⟶ 𝟙_ C) where
  toFun a := η_ X (Xᘁ) ≫ (a ▷ Xᘁ) ≫ d.adjoint (η_ X (Xᘁ))
  map_add' a b := by
    simp only [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c a := by
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      RingHom.id_apply]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The snake recovers an arrow from its bend by the right dual. -/
theorem eq_of_bend {X Y : C} (f : X ⟶ Y) :
    f = (λ_ X).inv ≫ ((η_ X (Xᘁ) ≫ (f ▷ Xᘁ)) ▷ X) ≫ (α_ Y (Xᘁ) X).hom ≫ (Y ◁ ε_ X (Xᘁ)) ≫
      (ρ_ Y).hom := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    ExactPairing.evaluation_coevaluation_assoc]
  simp

/-- **The row state at an object** from a faithful state on the scalars. -/
def rowOfUnitState (τ : UnitState d) (X : C) : d.toComplexDagger.RowState X where
  functional := τ.toLinear.comp (closure (d := d) X)
  hermitian a := by
    change τ.toLinear (η_ X (Xᘁ) ≫ (d.adjoint a ▷ Xᘁ) ≫ d.adjoint (η_ X (Xᘁ))) =
      star (τ.toLinear (η_ X (Xᘁ) ≫ (a ▷ Xᘁ) ≫ d.adjoint (η_ X (Xᘁ))))
    rw [← τ.hermitian, d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, d.adjoint_whiskerRight,
      Category.assoc]
  positive Y f := by
    have h : closure (d := d) X (f ≫ d.adjoint f) =
        (η_ X (Xᘁ) ≫ (f ▷ Xᘁ)) ≫ d.adjoint (η_ X (Xᘁ) ≫ (f ▷ Xᘁ)) := by
      change η_ X (Xᘁ) ≫ ((f ≫ d.adjoint f) ▷ Xᘁ) ≫ d.adjoint (η_ X (Xᘁ)) = _
      rw [d.adjoint_comp, d.adjoint_whiskerRight, comp_whiskerRight]
      simp only [Category.assoc]
    change 0 ≤ (τ.toLinear (closure (d := d) X (f ≫ d.adjoint f))).re
    rw [h]
    exact τ.positive _
  faithful Y f hf := by
    have h : closure (d := d) X (f ≫ d.adjoint f) =
        (η_ X (Xᘁ) ≫ (f ▷ Xᘁ)) ≫ d.adjoint (η_ X (Xᘁ) ≫ (f ▷ Xᘁ)) := by
      change η_ X (Xᘁ) ≫ ((f ≫ d.adjoint f) ▷ Xᘁ) ≫ d.adjoint (η_ X (Xᘁ)) = _
      rw [d.adjoint_comp, d.adjoint_whiskerRight, comp_whiskerRight]
      simp only [Category.assoc]
    change τ.toLinear (closure (d := d) X (f ≫ d.adjoint f)) = 0 at hf
    rw [h] at hf
    have g0 := τ.faithful _ hf
    rw [eq_of_bend f, g0]
    simp

end SymPlGH.ComplexDagger
