module

public import SymPlGH.Literature.CompactOpeningGradeProjectors
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Grade projectors and twists on a full monoidal subcategory

See Section 17. Natural endomorphisms of the identity restrict to a full monoidal subcategory
(`fullNaturalEnd`), natural grade projectors restrict with all their laws (`GradeProjectors.full`),
homogeneity is read in the ambient category (`full_homogeneous_iff`), and the balancing of a twist
and the monodromy sum restrict (`full_twist_tensor`, `full_monodromySum`). This is how the
grading and the twist of the idempotent completion of a unit component pass to its projection
completion.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe u v w

variable {C : Type u} [Category.{v} C] (P : ObjectProperty C)

/-- Restriction of a natural endomorphism of the identity to a full subcategory. -/
def fullNaturalEnd (t : 𝟭 C ⟶ 𝟭 C) : 𝟭 P.FullSubcategory ⟶ 𝟭 P.FullSubcategory where
  app X := ObjectProperty.homMk (t.app X.obj)
  naturality _ _ f := ObjectProperty.hom_ext _ (t.naturality f.hom)

/-- The full natural endomorphism at an object of the full subcategory is the original component. -/
@[simp]
theorem fullNaturalEnd_app_hom (t : 𝟭 C ⟶ 𝟭 C) (X : P.FullSubcategory) :
    ((fullNaturalEnd P t).app X).hom = t.app X.obj := rfl

variable [MonoidalCategory C] [Preadditive C] [P.IsMonoidal] {Γ : Type w} [Group Γ] [Fintype Γ]

/-- **Grade projectors on a full monoidal subcategory.** -/
def GradeProjectors.full (D : GradeProjectors C Γ) : GradeProjectors P.FullSubcategory Γ where
  projection g := fullNaturalEnd P (D.projection g)
  idempotent X g := ObjectProperty.hom_ext _ (D.idempotent X.obj g)
  orthogonal X _ _ ne := ObjectProperty.hom_ext _ (D.orthogonal X.obj ne)
  total X := P.ι.map_injective (by
    rw [P.ι.map_sum]
    exact D.total X.obj)
  unit := ObjectProperty.hom_ext _ D.unit
  tensor X Y g h := ObjectProperty.hom_ext _ (D.tensor X.obj Y.obj g h)

/-- The grade projector on the full subcategory at an object is the original grade projector. -/
@[simp]
theorem GradeProjectors.full_projection_app_hom (D : GradeProjectors C Γ) (g : Γ)
    (X : P.FullSubcategory) : (((D.full P).projection g).app X).hom = (D.projection g).app X.obj :=
  rfl

/-- Homogeneity in the subcategory is homogeneity in the ambient category. -/
theorem GradeProjectors.full_homogeneous_iff (D : GradeProjectors C Γ) {X : P.FullSubcategory}
    {g : Γ} : (D.full P).Homogeneous X g ↔ D.Homogeneous X.obj g :=
  ⟨fun h => congrArg (fun f => P.ι.map f) h, fun h => ObjectProperty.hom_ext _ h⟩

variable [BraidedCategory C]

omit [Preadditive C] in
/-- The balancing of a twist restricts. -/
theorem full_twist_tensor (t : 𝟭 C ⟶ 𝟭 C)
    (balanced : ∀ X Y : C, t.app (X ⊗ Y) = ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (t.app X ⊗ₘ t.app Y))
    (X Y : P.FullSubcategory) :
    (fullNaturalEnd P t).app (X ⊗ Y) = ((β_ X Y).hom ≫ (β_ Y X).hom) ≫
      ((fullNaturalEnd P t).app X ⊗ₘ (fullNaturalEnd P t).app Y) :=
  ObjectProperty.hom_ext _ (balanced X.obj Y.obj)

omit [Preadditive C] [BraidedCategory C] in
/-- The unit value of a twist restricts. -/
theorem full_twist_unit (t : 𝟭 C ⟶ 𝟭 C) (unit : t.app (𝟙_ C) = 𝟙 _) :
    (fullNaturalEnd P t).app (𝟙_ P.FullSubcategory) = 𝟙 _ :=
  ObjectProperty.hom_ext _ unit

variable [Linear ℂ C]

/-- The monodromy sum restricts. -/
theorem full_monodromySum (D : GradeProjectors C Γ) (phase : Γ → Γ → ℂ)
    (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
      ∑ a, ∑ b, phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y))
    (X Y : P.FullSubcategory) :
    (β_ X Y).hom ≫ (β_ Y X).hom =
      ∑ a, ∑ b, phase a b • (((D.full P).projection a).app X ⊗ₘ ((D.full P).projection b).app Y) :=
  P.ι.map_injective (by
    simp only [Functor.map_sum, Functor.map_smul]
    exact monodromy X.obj Y.obj)

end SymPlGH.CompactOpening
