module

public import SymPlGH.Core.IdempotentCompletionFunctorMonoidal

/-!
# Braiding on the image of an idempotent

The restricted tensorator and the restricted braiding give the original
braiding square on the projectors. The inclusion of identity
projectors also preserves this braiding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IdempotentCompletion

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.MonoidalCategory
open CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [SymmetricCategory C] [SymmetricCategory D]

set_option backward.isDefEq.respectTransparency false in
/-- The image functor preserves the corresponding braiding on corners. -/
@[instance_reducible]
def liftFunctorBraided (F : C ⥤ D) [F.Braided] :
    letI := monoidal (C := C)
    letI := monoidal (C := D)
    letI := symmetric (C := C)
    letI := symmetric (C := D)
    (liftFunctor F).Braided := by
  letI := monoidal (C := C)
  letI := monoidal (C := D)
  letI := symmetric (C := C)
  letI := symmetric (C := D)
  letI : (liftFunctor F).Monoidal := liftFunctorMonoidal F
  refine { braided := fun X Y => ?_ }
  change (liftFunctorTensorIso F X Y).hom ≫ (liftFunctor F).map (crossingIso X Y).hom =
    (crossingIso ((liftFunctor F).obj X) ((liftFunctor F).obj Y)).hom ≫
      (liftFunctorTensorIso F Y X).hom
  simp only [liftFunctorTensorIso, crossingIso, cornerIso, liftFunctor_map_cornerHom, cornerHom_comp]
  apply Karoubi.hom_ext
  simp only [cornerHom_f, Monoidal.μIso_hom, liftFunctor_obj_X]
  exact congrArg (_ ≫ ·) (LaxBraided.braided (F := F) X.X Y.X)

/-- The inclusion as identity projectors is braided. -/
@[instance_reducible]
def includeBraided :
    letI := monoidal (C := C)
    letI := symmetric (C := C)
    (toKaroubi C).Braided := by
  letI := monoidal (C := C)
  letI := symmetric (C := C)
  letI : (toKaroubi C).Monoidal := includeMonoidal
  refine { braided := fun X Y => ?_ }
  apply Karoubi.hom_ext
  change (includeTensorIso X Y).hom.f ≫ (β_ X Y).hom =
    (crossingIso ((toKaroubi C).obj X) ((toKaroubi C).obj Y)).hom.f ≫ (includeTensorIso Y X).hom.f
  simp only [includeTensorIso_hom_f, crossingIso, cornerIso_hom_f, tensorObj,
    toKaroubi_obj_X, toKaroubi_obj_p, id_tensorHom_id, Category.id_comp, Category.comp_id]

end SymPlGH.IdempotentCompletion
