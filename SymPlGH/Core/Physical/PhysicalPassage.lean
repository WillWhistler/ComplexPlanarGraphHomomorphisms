module

public import SymPlGH.Core.FixedReferenceRead

/-!
# Whole-map squares for the two physical strands

A passage records the two ordered moves actually used at a physical cut.
The squares compose on old words and hold for the coherence maps.
-/

@[expose] public section

namespace SymPlGH.PhysicalPassage

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A choice of passage across each physical carrier. -/
abbrev Passages (host : Bool → C) (X : C) :=
  ∀ side, X ⊗ host side ⟶ host side ⊗ X

variable {host : Bool → C}

/-- Whole-boundary naturality for the two chosen passages. -/
def Natural {X Y : C} (p : Passages host X) (q : Passages host Y) (f : X ⟶ Y) : Prop :=
  ∀ side, (f ▷ host side) ≫ q side = p side ≫ host side ◁ f

/-- Passage across an ordered pair, moving the right factor first. -/
def pair {X Y : C} (p : Passages host X) (q : Passages host Y) : Passages host (X ⊗ Y) :=
  fun side => FixedReference.crossPair (p side) (q side)

/-- The ordered unit move. -/
def unit (host : Bool → C) : Passages host (𝟙_ C) :=
  fun side => (λ_ (host side)).hom ≫ (ρ_ (host side)).inv

/-- The identity is natural for a passage and itself. -/
theorem natural_id {X : C} (p : Passages host X) : Natural p p (𝟙 X) := by
  intro side
  simp

/-- Composites of natural maps are natural. -/
theorem natural_comp {X Y Z : C} {p : Passages host X} {q : Passages host Y}
    {r : Passages host Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Natural p q f) (hg : Natural q r g) : Natural p r (f ≫ g) := by
  intro side
  rw [comp_whiskerRight_assoc, hg side, reassoc_of% (hf side), whiskerLeft_comp]

/-- The inverse of a natural isomorphism is natural for the reversed passages. -/
theorem natural_inverse {X Y : C} {p : Passages host X} {q : Passages host Y}
    (f : X ≅ Y) (hf : Natural p q f.hom) : Natural q p f.inv := by
  intro side
  calc
    _ = (f.inv ▷ host side) ≫ (p side ≫ host side ◁ f.hom) ≫ host side ◁ f.inv := by
      simp only [Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
        whiskerLeft_id, Category.comp_id]
    _ = _ := by
      rw [← hf side]
      simp only [Category.assoc, ← comp_whiskerRight_assoc,
        Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- Tensor products of natural maps are natural for the paired passages. -/
theorem natural_tensor {X Y U V : C} {p : Passages host X} {q : Passages host Y}
    {r : Passages host U} {s : Passages host V} {f : X ⟶ Y} {g : U ⟶ V}
    (hf : Natural p q f) (hg : Natural r s g) :
    Natural (pair p r) (pair q s) (f ⊗ₘ g) := by
  intro side
  let H := host side
  change ((f ⊗ₘ g) ▷ H) ≫ FixedReference.crossPair (q side) (s side) =
    FixedReference.crossPair (p side) (r side) ≫ H ◁ (f ⊗ₘ g)
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ (g ▷ H)) ⊗≫ ((f ▷ (V ⊗ H)) ≫ Y ◁ s side) ⊗≫
        (q side ▷ V) ⊗≫ 𝟙 _ := by
      unfold FixedReference.crossPair
      rw [MonoidalCategory.tensorHom_def']
      monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ ((g ▷ H) ≫ s side)) ⊗≫ (((f ▷ H) ≫ q side) ▷ V) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange f (s side)]
      monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ r side) ⊗≫ (((X ⊗ H) ◁ g) ≫ p side ▷ V) ⊗≫
        ((H ◁ f) ▷ V) ⊗≫ 𝟙 _ := by
      rw [hg side, hf side]
      monoidal
    _ = _ := by
      rw [whisker_exchange (p side) g]
      unfold FixedReference.crossPair
      rw [MonoidalCategory.tensorHom_def']
      monoidal

/-- The associator is natural for the paired passages. -/
theorem natural_associator {X Y Z : C}
    (p : Passages host X) (q : Passages host Y) (r : Passages host Z) :
    Natural (pair (pair p q) r) (pair p (pair q r)) (α_ X Y Z).hom := by
  intro side
  unfold pair FixedReference.crossPair
  monoidal

/-- The left unitor is natural for the passage paired with the unit. -/
theorem natural_leftUnitor {X : C} (p : Passages host X) :
    Natural (pair (unit host) p) p (λ_ X).hom := by
  intro side
  unfold pair unit FixedReference.crossPair
  monoidal

/-- The right unitor is natural for the passage paired with the unit. -/
theorem natural_rightUnitor {X : C} (p : Passages host X) :
    Natural (pair p (unit host)) p (ρ_ X).hom := by
  intro side
  unfold pair unit FixedReference.crossPair
  monoidal

end SymPlGH.PhysicalPassage
