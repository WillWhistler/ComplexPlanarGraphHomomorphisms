module

public import SymPlGH.Literature.CompactOpeningDaggerStructure
public import SymPlGH.Literature.CompactOpeningNeutralSubcategories

/-!
# The central comparison for the full even subcategory

The ordinary braiding lifts the full inclusion to the center.
Forgetting the half-braiding keeps the literal inclusion, identity
monoidal comparisons and restricted dagger.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The full monoidal inclusion, equipped with the ambient braiding
as its passage past an arbitrary object. -/
abbrev fullSubcategoryCenter (P : ObjectProperty C) [P.IsMonoidal] : P.FullSubcategory ⥤ Center C :=
  P.ι ⋙ Center.ofBraided C

variable (P : ObjectProperty C) [P.IsMonoidal]

/-- The unit of the full subcategory centre is the identity. -/
@[simp]
theorem fullSubcategoryCenter_ε :
    ε (centralImage (fullSubcategoryCenter P)) = 𝟙 (𝟙_ C) := by
  simp [centralImage, fullSubcategoryCenter, Functor.LaxMonoidal.comp_ε]
  change (𝟙 (𝟙_ C)) ≫ 𝟙 (𝟙_ C) = _
  exact Category.id_comp _

/-- The counit of the full subcategory centre is the identity. -/
@[simp]
theorem fullSubcategoryCenter_η :
    η (centralImage (fullSubcategoryCenter P)) = 𝟙 (𝟙_ C) := by
  simp [centralImage, fullSubcategoryCenter, Functor.OplaxMonoidal.comp_η]
  first
    | (change ((𝟙 (𝟙_ C)) ≫ 𝟙 (𝟙_ C)) ≫ 𝟙 (𝟙_ C) = _; rw [Category.id_comp, Category.id_comp])
    | exact Category.id_comp _

/-- The tensorator of the full subcategory centre is the identity. -/
@[simp]
theorem fullSubcategoryCenter_μ (X Y : P.FullSubcategory) :
    μ (centralImage (fullSubcategoryCenter P)) X Y = 𝟙 (X.obj ⊗ Y.obj) := by
  simp [centralImage, fullSubcategoryCenter, Functor.LaxMonoidal.comp_μ]
  change (𝟙 (X.obj ⊗ Y.obj)) ≫ 𝟙 (X.obj ⊗ Y.obj) = _
  exact Category.id_comp _

/-- The cotensorator of the full subcategory centre is the identity. -/
@[simp]
theorem fullSubcategoryCenter_δ (X Y : P.FullSubcategory) :
    δ (centralImage (fullSubcategoryCenter P)) X Y = 𝟙 (X.obj ⊗ Y.obj) := by
  simp [centralImage, fullSubcategoryCenter, Functor.OplaxMonoidal.comp_δ]
  change (𝟙 (X.obj ⊗ Y.obj)) ≫ 𝟙 (X.obj ⊗ Y.obj) = _
  exact Category.id_comp _

variable [Preadditive C] [Linear ℂ C] (d : MonoidalDagger C)

/-- The centre of a full subcategory preserves adjoints. -/
theorem fullSubcategoryCenter_preservesAdjoint {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    d.adjoint ((centralImage (fullSubcategoryCenter P)).map f) =
      (centralImage (fullSubcategoryCenter P)).map ((d.fullSubcategory P).adjoint f) := rfl

/-- The unit comparison of the centre of a full subcategory is unitary. -/
theorem fullSubcategoryCenter_unitUnitary :
    d.adjoint (ε (centralImage (fullSubcategoryCenter P))) = η (centralImage (fullSubcategoryCenter P)) := by
  rw [fullSubcategoryCenter_ε, fullSubcategoryCenter_η]
  change d.adjoint (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C)
  exact d.adjoint_id _

/-- The tensor comparison of the centre of a full subcategory is unitary. -/
theorem fullSubcategoryCenter_tensorUnitary (X Y : P.FullSubcategory) :
    d.adjoint (δ (centralImage (fullSubcategoryCenter P)) X Y) =
      μ (centralImage (fullSubcategoryCenter P)) X Y := by
  rw [fullSubcategoryCenter_δ, fullSubcategoryCenter_μ]
  change d.adjoint (𝟙 (X.obj ⊗ Y.obj)) = 𝟙 (X.obj ⊗ Y.obj)
  exact d.adjoint_id _

/-- When the braidings are unitary, the central passage of the full subcategory is unitary. -/
theorem fullSubcategoryCenter_passageUnitary
    (unitary : ∀ (X : P.FullSubcategory) (Y : C), d.adjoint (β_ X.obj Y).hom = (β_ X.obj Y).inv)
    (X : P.FullSubcategory) (Y : C) :
    d.adjoint (centralPassage (fullSubcategoryCenter P) X Y).hom =
      (centralPassage (fullSubcategoryCenter P) X Y).inv :=
  unitary X Y

end SymPlGH.CompactOpening
