module

public import SymPlGH.Core.IdempotentCompletionFunctorTensor

/-!
# Monoidal functors on idempotent completions

Naturality descends on every pair of morphisms. Each coherence
equation is the corresponding equation of the original functor,
restricted to the tensor's chosen projector.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IdempotentCompletion

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.MonoidalCategory
open CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]

theorem tensor_corner_id {A B : Karoubi D} (X : Karoubi D) {f : A.X ⟶ B.X}
    (balance : A.p ≫ f = f ≫ B.p) :
    tensorHom (cornerHom f balance) (𝟙 X) =
      cornerHom (X := tensorObj A X) (Y := tensorObj B X) (f ▷ X.X) (by
        change (A.p ⊗ₘ X.p) ≫ f ▷ X.X = f ▷ X.X ≫ (B.p ⊗ₘ X.p)
        simp only [← tensorHom_id, tensorHom_comp_tensorHom, balance,
          Category.comp_id, Category.id_comp]) := by
  have idBalance : X.p ≫ 𝟙 X.X = 𝟙 X.X ≫ X.p := by simp
  simpa only [cornerHom_id, tensorHom_id] using tensorHom_cornerHom balance idBalance

theorem tensor_id_corner {A B : Karoubi D} (X : Karoubi D) {f : A.X ⟶ B.X}
    (balance : A.p ≫ f = f ≫ B.p) :
    tensorHom (𝟙 X) (cornerHom f balance) =
      cornerHom (X := tensorObj X A) (Y := tensorObj X B) (X.X ◁ f) (by
        change (X.p ⊗ₘ A.p) ≫ X.X ◁ f = X.X ◁ f ≫ (X.p ⊗ₘ B.p)
        simp only [← id_tensorHom, tensorHom_comp_tensorHom, balance,
          Category.comp_id, Category.id_comp]) := by
  have idBalance : X.p ≫ 𝟙 X.X = 𝟙 X.X ≫ X.p := by simp
  simpa only [cornerHom_id, id_tensorHom] using tensorHom_cornerHom idBalance balance

variable (F : C ⥤ D) [F.Monoidal]

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the structural maps of a strong monoidal functor to the
prescribed tensor projectors. -/
def liftFunctorCoreMonoidal :
    letI := monoidal (C := C)
    letI := monoidal (C := D)
    (liftFunctor F).CoreMonoidal :=
  letI := monoidal (C := C)
  letI := monoidal (C := D)
  { εIso := liftFunctorUnitIso F
    μIso := liftFunctorTensorIso F
    μIso_hom_natural_left := fun f X => by
      have same := liftFunctorTensorIso_natural F f (𝟙 X)
      rw [(liftFunctor F).map_id] at same
      exact same
    μIso_hom_natural_right := fun X f => by
      have same := liftFunctorTensorIso_natural F (𝟙 X) f
      rw [(liftFunctor F).map_id] at same
      exact same
    associativity := fun X Y Z => by
      change tensorHom (liftFunctorTensorIso F X Y).hom (𝟙 ((liftFunctor F).obj Z)) ≫
          (liftFunctorTensorIso F (tensorObj X Y) Z).hom ≫ (liftFunctor F).map (associator X Y Z).hom =
        (associator ((liftFunctor F).obj X) ((liftFunctor F).obj Y) ((liftFunctor F).obj Z)).hom ≫
          tensorHom (𝟙 ((liftFunctor F).obj X)) (liftFunctorTensorIso F Y Z).hom ≫
          (liftFunctorTensorIso F X (tensorObj Y Z)).hom
      simp only [liftFunctorTensorIso, associator, cornerIso, liftFunctor_map_cornerHom,
        tensor_corner_id, tensor_id_corner, cornerHom_comp]
      apply Karoubi.hom_ext
      simp only [cornerHom_f, Monoidal.μIso_hom, liftFunctor_obj_X]
      exact congrArg (_ ≫ ·) (LaxMonoidal.associativity F X.X Y.X Z.X)
    left_unitality := fun X => by
      change (leftUnitor ((liftFunctor F).obj X)).hom =
        tensorHom (liftFunctorUnitIso F).hom (𝟙 ((liftFunctor F).obj X)) ≫
          (liftFunctorTensorIso F tensorUnit X).hom ≫ (liftFunctor F).map (leftUnitor X).hom
      simp only [liftFunctorTensorIso, liftFunctorUnitIso, leftUnitor, cornerIso,
        liftFunctor_map_cornerHom, tensor_corner_id, cornerHom_comp]
      apply Karoubi.hom_ext
      simp only [cornerHom_f, Monoidal.εIso_hom, Monoidal.μIso_hom, liftFunctor_obj_X]
      exact congrArg (_ ≫ ·) (LaxMonoidal.left_unitality F X.X)
    right_unitality := fun X => by
      change (rightUnitor ((liftFunctor F).obj X)).hom =
        tensorHom (𝟙 ((liftFunctor F).obj X)) (liftFunctorUnitIso F).hom ≫
          (liftFunctorTensorIso F X tensorUnit).hom ≫ (liftFunctor F).map (rightUnitor X).hom
      simp only [liftFunctorTensorIso, liftFunctorUnitIso, rightUnitor, cornerIso,
        liftFunctor_map_cornerHom, tensor_id_corner, cornerHom_comp]
      apply Karoubi.hom_ext
      simp only [cornerHom_f, Monoidal.εIso_hom, Monoidal.μIso_hom, liftFunctor_obj_X]
      exact congrArg (_ ≫ ·) (LaxMonoidal.right_unitality F X.X) }

/-- The monoidal structure on the exact functor that applies the
original functor to both the carrier and its idempotent. -/
@[instance_reducible]
def liftFunctorMonoidal :
    letI := monoidal (C := C)
    letI := monoidal (C := D)
    (liftFunctor F).Monoidal :=
  letI := monoidal (C := C)
  letI := monoidal (C := D)
  (liftFunctorCoreMonoidal F).toMonoidal

end SymPlGH.IdempotentCompletion
