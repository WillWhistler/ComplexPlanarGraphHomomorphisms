module

public import SymPlGH.Core.MonoidalCategoryQuotient
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braiding through a category congruence

The original braiding descends to the monoidal quotient. Every quotient
arrow is represented by an original arrow, so naturality descends too.
-/

@[expose] public section

namespace CategoryTheory.Quotient

open MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable (r : HomRel C) [stable : WhiskerStable r]

local notation "q" => functor r

/-- The monoidal structure on the quotient by a monoidal congruence. -/
local instance monoidalQuotientForBraiding : MonoidalCategory (Quotient r) := monoidalOfWhiskerStable r stable

/-- The quotient by a whisker-stable relation inherits the braiding. -/
@[instance_reducible]
def braidedOfWhiskerStable : BraidedCategory (Quotient r) where
  braiding X Y := (q).mapIso (β_ X.as Y.as)
  braiding_naturality_left := by
    intro X Y f Z
    obtain ⟨g, rfl⟩ : ∃ g : X.as ⟶ Y.as, (q).map g = f := (q).map_surjective f
    change ((q).map g ▷ (q).obj Z.as) ≫ (q).map (β_ Y.as Z.as).hom =
      (q).map (β_ X.as Z.as).hom ≫ ((q).obj Z.as ◁ (q).map g)
    simp only [quotient_map_whiskerRight, quotient_whiskerLeft_map, ← Functor.map_comp,
      BraidedCategory.braiding_naturality_left]
  braiding_naturality_right := by
    intro Z X Y f
    obtain ⟨g, rfl⟩ : ∃ g : X.as ⟶ Y.as, (q).map g = f := (q).map_surjective f
    change ((q).obj Z.as ◁ (q).map g) ≫ (q).map (β_ Z.as Y.as).hom =
      (q).map (β_ Z.as X.as).hom ≫ ((q).map g ▷ (q).obj Z.as)
    simp only [quotient_map_whiskerRight, quotient_whiskerLeft_map, ← Functor.map_comp,
      BraidedCategory.braiding_naturality_right]
  hexagon_forward X Y Z := by
    let x := X.as
    let y := Y.as
    let z := Z.as
    change (q).map (α_ x y z).hom ≫ (q).map (β_ x (y ⊗ z)).hom ≫ (q).map (α_ y z x).hom =
      ((q).map (β_ x y).hom ▷ (q).obj z) ≫ (q).map (α_ y x z).hom ≫ ((q).obj y ◁ (q).map (β_ x z).hom)
    simp only [quotient_map_whiskerRight, quotient_whiskerLeft_map, ← Functor.map_comp,
      BraidedCategory.hexagon_forward]
  hexagon_reverse X Y Z := by
    let x := X.as
    let y := Y.as
    let z := Z.as
    change (q).map (α_ x y z).inv ≫ (q).map (β_ (x ⊗ y) z).hom ≫ (q).map (α_ z x y).inv =
      ((q).obj x ◁ (q).map (β_ y z).hom) ≫ (q).map (α_ x z y).inv ≫ ((q).map (β_ x z).hom ▷ (q).obj y)
    simp only [quotient_map_whiskerRight, quotient_whiskerLeft_map, ← Functor.map_comp,
      BraidedCategory.hexagon_reverse]

/-- The quotient projection preserves the descended braiding. -/
@[instance_reducible]
def functorBraidedOfWhiskerStable :
    letI := braidedOfWhiskerStable r
    (q).Braided :=
  letI := braidedOfWhiskerStable r
  { __ := functorMonoidalOfWhiskerStable r
    braided := fun X Y => by
      change 𝟙 ((q).obj (X ⊗ Y)) ≫ (q).map (β_ X Y).hom =
        (q).map (β_ X Y).hom ≫ 𝟙 ((q).obj (Y ⊗ X))
      simp only [Category.id_comp, Category.comp_id] }

end CategoryTheory.Quotient
