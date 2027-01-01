module

public import SymPlGH.Core.IdempotentCompletionInclusionMonoidal
public import SymPlGH.Core.IdempotentCompletionSymmetric
public import Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-!
# Structural maps on the image of an idempotent

The ordinary monoidal maps commute with the image projectors. Their
restrictions to those corners give the structural isomorphisms of the
functor on split idempotents.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IdempotentCompletion

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.MonoidalCategory
open CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]
variable (F : C ⥤ D)

/-- The original functor applied to both the carrier and its idempotent. -/
abbrev liftFunctor : Karoubi C ⥤ Karoubi D := (functorExtension₂ C D).obj F

/-- The lift of `F` to Karoubi envelopes acts on underlying objects by `F.obj`. -/
@[simp]
theorem liftFunctor_obj_X (X : Karoubi C) : ((liftFunctor F).obj X).X = F.obj X.X := rfl

/-- The idempotent of a lifted object is the image of the idempotent. -/
@[simp]
theorem liftFunctor_obj_p (X : Karoubi C) : ((liftFunctor F).obj X).p = F.map X.p := rfl

/-- The lift of `F` to Karoubi envelopes acts on underlying morphisms by `F.map`. -/
@[simp]
theorem liftFunctor_map_f {X Y : Karoubi C} (f : X ⟶ Y) :
    ((liftFunctor F).map f).f = F.map f.f := rfl

/-- The lift of `F` to Karoubi envelopes sends the corner morphism of a balanced `f` to the corner
    morphism of `F.map f`. -/
theorem liftFunctor_map_cornerHom {X Y : Karoubi C} (f : X.X ⟶ Y.X)
    (balance : X.p ≫ f = f ≫ Y.p) :
    (liftFunctor F).map (cornerHom f balance) = cornerHom (F.map f) (by
      change F.map X.p ≫ F.map f = F.map f ≫ F.map Y.p
      rw [← F.map_comp, balance, F.map_comp]) := by
  apply Karoubi.hom_ext
  exact F.map_comp _ _

variable [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal]

/-- The restriction of the structural unit isomorphism. -/
def liftFunctorUnitIso : tensorUnit ≅ (liftFunctor F).obj tensorUnit :=
  cornerIso (Monoidal.εIso F) (by
    change 𝟙 (𝟙_ D) ≫ LaxMonoidal.ε F = LaxMonoidal.ε F ≫ F.map (𝟙 (𝟙_ C))
    rw [F.map_id, Category.id_comp, Category.comp_id])

/-- The restriction of the tensorator to the two given projectors. -/
def liftFunctorTensorIso (X Y : Karoubi C) :
    tensorObj ((liftFunctor F).obj X) ((liftFunctor F).obj Y) ≅
      (liftFunctor F).obj (tensorObj X Y) :=
  cornerIso (Monoidal.μIso F X.X Y.X) (LaxMonoidal.μ_natural F X.p Y.p)

set_option backward.isDefEq.respectTransparency false in
/-- The tensor isomorphism of the lifted functor is natural. -/
theorem liftFunctorTensorIso_natural {X Y Z W : Karoubi C} (f : X ⟶ Y) (g : Z ⟶ W) :
    tensorHom ((liftFunctor F).map f) ((liftFunctor F).map g) ≫
        (liftFunctorTensorIso F Y W).hom =
      (liftFunctorTensorIso F X Z).hom ≫ (liftFunctor F).map (tensorHom f g) := by
  apply Karoubi.hom_ext
  simp only [liftFunctorTensorIso, cornerIso, comp_cornerHom_f, cornerHom_comp_f,
    tensorHom_f, liftFunctor_map_f, Monoidal.μIso_hom]
  exact LaxMonoidal.μ_natural F f.f g.f

end SymPlGH.IdempotentCompletion
