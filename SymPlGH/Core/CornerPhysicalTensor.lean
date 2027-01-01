module

public import SymPlGH.Core.CornerPhysicalRealization
public import SymPlGH.Core.IdempotentCompletionMonoidal

/-!
# Tensor products of idempotent ranges

The tensor comparison on the original spaces restricts to the
ranges. Its inverse projects the two tensor factors after undoing
the original tensor comparison.
-/

@[expose] public section

namespace SymPlGH

open CategoryTheory CategoryTheory.Category CategoryTheory.Idempotents MonoidalCategory
open Functor.LaxMonoidal
open scoped TensorProduct

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (H : C ⥤ ModuleCat.{0} ℂ) [H.Monoidal]

def cornerPairInclusion (P Q : Karoubi C) :
    (physicalCornerRange H P ⊗[ℂ] physicalCornerRange H Q) →ₗ[ℂ] (H.obj (P.X ⊗ Q.X)) :=
  (μ H P.X Q.X).hom.comp
    (TensorProduct.map (physicalCornerRange H P).subtype (physicalCornerRange H Q).subtype)

theorem cornerPairInclusion_fixed (P Q : Karoubi C) :
    (H.map (P.p ⊗ₘ Q.p)).hom.comp (cornerPairInclusion H P Q) = cornerPairInclusion H P Q := by
  apply TensorProduct.ext'
  intro x y
  have comparison := congrArg
    (fun f : H.obj P.X ⊗ H.obj Q.X ⟶ H.obj (P.X ⊗ Q.X) =>
      f ((x : H.obj P.X) ⊗ₜ[ℂ] (y : H.obj Q.X))) (Functor.LaxMonoidal.μ_natural H P.p Q.p)
  change H.map (P.p ⊗ₘ Q.p) ((μ H P.X Q.X) ((x : H.obj P.X) ⊗ₜ[ℂ] (y : H.obj Q.X))) = _
  change (μ H P.X Q.X) (H.map P.p (x : H.obj P.X) ⊗ₜ[ℂ] H.map Q.p (y : H.obj Q.X)) =
    H.map (P.p ⊗ₘ Q.p) ((μ H P.X Q.X) ((x : H.obj P.X) ⊗ₜ[ℂ] (y : H.obj Q.X))) at comparison
  rw [physicalCornerRange_fixed, physicalCornerRange_fixed] at comparison
  exact comparison.symm

/-- The tensorator on the original spaces maps the tensor product
of the two ranges into the range of the tensor idempotent. -/
def physicalCornerTensorForward (P Q : Karoubi C) :
    (physicalCornerRange H P ⊗[ℂ] physicalCornerRange H Q) →ₗ[ℂ]
      physicalCornerRange H (IdempotentCompletion.tensorObj P Q) :=
  (cornerPairInclusion H P Q).codRestrict _ fun x => by
    refine ⟨cornerPairInclusion H P Q x, ?_⟩
    exact LinearMap.congr_fun (cornerPairInclusion_fixed H P Q) x

def physicalCornerTensorBackward (P Q : Karoubi C) :
    physicalCornerRange H (IdempotentCompletion.tensorObj P Q) →ₗ[ℂ]
      (physicalCornerRange H P ⊗[ℂ] physicalCornerRange H Q) :=
  (TensorProduct.map (physicalCornerProjection H P) (physicalCornerProjection H Q)).comp
    ((Functor.Monoidal.μIso H P.X Q.X).toLinearEquiv.symm.toLinearMap.comp
      (physicalCornerRange H (IdempotentCompletion.tensorObj P Q)).subtype)

theorem physicalCornerTensor_leftInverse (P Q : Karoubi C) :
    (physicalCornerTensorBackward H P Q).comp (physicalCornerTensorForward H P Q) = LinearMap.id := by
  apply TensorProduct.ext'
  intro x y
  let e := (Functor.Monoidal.μIso H P.X Q.X).toLinearEquiv
  change TensorProduct.map (physicalCornerProjection H P) (physicalCornerProjection H Q)
    (e.symm (e ((x : H.obj P.X) ⊗ₜ[ℂ] (y : H.obj Q.X)))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
  have xFixed : physicalCornerProjection H P (x : H.obj P.X) = x :=
    Subtype.ext (physicalCornerRange_fixed H P x)
  have yFixed : physicalCornerProjection H Q (y : H.obj Q.X) = y :=
    Subtype.ext (physicalCornerRange_fixed H Q y)
  rw [xFixed, yFixed]
  rfl

theorem physicalCornerTensor_rightInverse (P Q : Karoubi C)
    (z : physicalCornerRange H (IdempotentCompletion.tensorObj P Q)) :
    physicalCornerTensorForward H P Q (physicalCornerTensorBackward H P Q z) = z := by
  apply Subtype.ext
  let e := (Functor.Monoidal.μIso H P.X Q.X).toLinearEquiv
  let w := e.symm z.val
  change e (TensorProduct.map (physicalCornerRange H P).subtype (physicalCornerRange H Q).subtype
    (TensorProduct.map (physicalCornerProjection H P) (physicalCornerProjection H Q) w)) = z.val
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  change e (TensorProduct.map (H.map P.p).hom (H.map Q.p).hom w) = z.val
  have natural := congrArg
    (fun f : H.obj P.X ⊗ H.obj Q.X ⟶ H.obj (P.X ⊗ Q.X) => f w)
    (Functor.LaxMonoidal.μ_natural H P.p Q.p)
  change e (TensorProduct.map (H.map P.p).hom (H.map Q.p).hom w) =
    H.map (P.p ⊗ₘ Q.p) (e w) at natural
  rw [natural]
  have undo : e w = z.val := e.apply_symm_apply z.val
  rw [undo]
  exact physicalCornerRange_fixed H (IdempotentCompletion.tensorObj P Q) z

/-- The original tensor comparison is an isomorphism on the
tensor products of the two idempotent ranges. -/
def physicalCornerTensorIso (P Q : Karoubi C) :
    (physicalCornerRange H P ⊗[ℂ] physicalCornerRange H Q) ≃ₗ[ℂ]
      physicalCornerRange H (IdempotentCompletion.tensorObj P Q) :=
  LinearEquiv.ofLinearMap (physicalCornerTensorForward H P Q) (physicalCornerTensorBackward H P Q)
    (by
      apply LinearMap.ext
      intro z
      exact physicalCornerTensor_rightInverse H P Q z)
    (physicalCornerTensor_leftInverse H P Q)

/-- The restricted comparison is natural for maps between corners. -/
theorem physicalCornerTensorIso_natural {P Q U V : Karoubi C} (f : P ⟶ U) (g : Q ⟶ V) :
    ((physicalCornerRealization H).map f ⊗ₘ (physicalCornerRealization H).map g) ≫
        (physicalCornerTensorIso H U V).toModuleIso.hom =
      (physicalCornerTensorIso H P Q).toModuleIso.hom ≫
        (physicalCornerRealization H).map (IdempotentCompletion.tensorHom f g) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  apply Subtype.ext
  let a : H.obj P.X := Subtype.val (x : physicalCornerRange H P)
  let b : H.obj Q.X := Subtype.val (y : physicalCornerRange H Q)
  change (μ H U.X V.X) (H.map f.f a ⊗ₜ[ℂ] H.map g.f b) =
    H.map (f.f ⊗ₘ g.f) ((μ H P.X Q.X) (a ⊗ₜ[ℂ] b))
  exact congrArg (fun k : H.obj P.X ⊗ H.obj Q.X ⟶ H.obj (U.X ⊗ V.X) => k (a ⊗ₜ[ℂ] b))
    (Functor.LaxMonoidal.μ_natural H f.f g.f)

/-- The range of an included identity idempotent is the whole
original realized space. -/
def physicalUnsplitRangeIso (X : C) :
    H.obj X ≃ₗ[ℂ] physicalCornerRange H ((toKaroubi C).obj X) :=
  LinearEquiv.ofLinearMap (physicalCornerProjection H ((toKaroubi C).obj X))
    (physicalCornerRange H ((toKaroubi C).obj X)).subtype
    (by
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      exact physicalCornerRange_fixed H ((toKaroubi C).obj X) z)
    (by
      apply LinearMap.ext
      intro z
      change H.map (𝟙 X) z = z
      rw [CategoryTheory.Functor.map_id, ModuleCat.id_apply])

/-- The comparison for the unsplit tensor unit. -/
def physicalCornerUnitIso :
    ℂ ≃ₗ[ℂ] physicalCornerRange H (IdempotentCompletion.tensorUnit (C := C)) :=
  (Functor.Monoidal.εIso H).toLinearEquiv.trans (physicalUnsplitRangeIso H (𝟙_ C))

/-- The physical corner tensor isomorphism sends `x ⊗ y` to the tensorator applied to the
    underlying vectors. -/
theorem physicalCornerTensorIso_apply_val (P Q : Karoubi C)
    (x : physicalCornerRange H P) (y : physicalCornerRange H Q) :
    (physicalCornerTensorIso H P Q (x ⊗ₜ[ℂ] y)).val =
      (μ H P.X Q.X) (x.val ⊗ₜ[ℂ] y.val) :=
  rfl

/-- The unit isomorphism of the corner realisation sends `r` to its image under the unit map. -/
theorem physicalCornerUnitIso_apply_val (r : ℂ) :
    (physicalCornerUnitIso H r).val = (ε H) r := by
  change H.map (𝟙 (𝟙_ C)) ((ε H) r) = (ε H) r
  rw [CategoryTheory.Functor.map_id, ModuleCat.id_apply]

omit [MonoidalCategory C] [H.Monoidal] in
/-- The physical realization of the corner morphism of a balanced `f` acts on the underlying vector
    of `x` as `H.map f`. -/
theorem physicalCornerRealization_cornerHom_val {P Q : Karoubi C}
    (f : P.X ⟶ Q.X) (balance : P.p ≫ f = f ≫ Q.p) (x : physicalCornerRange H P) :
    ((physicalCornerRealization H).map (IdempotentCompletion.cornerHom f balance) x :
      physicalCornerRange H Q).val = H.map f x.val := by
  change H.map (P.p ≫ f) x.val = H.map f x.val
  rw [CategoryTheory.Functor.map_comp, ModuleCat.comp_apply, physicalCornerRange_fixed H P x]

local instance : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal

theorem physicalCornerTensor_associativity (P Q R : Karoubi C) :
    let F := physicalCornerRealization H
    (physicalCornerTensorIso H P Q).toModuleIso.hom ▷ F.obj R ≫
        (physicalCornerTensorIso H (P ⊗ Q) R).toModuleIso.hom ≫ F.map (α_ P Q R).hom =
      (α_ (F.obj P) (F.obj Q) (F.obj R)).hom ≫ F.obj P ◁
        (physicalCornerTensorIso H Q R).toModuleIso.hom ≫
        (physicalCornerTensorIso H P (Q ⊗ R)).toModuleIso.hom := by
  let F := physicalCornerRealization H
  apply ModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro x y z
  change physicalCornerRange H P at x
  change physicalCornerRange H Q at y
  change physicalCornerRange H R at z
  apply Subtype.ext
  let xy := physicalCornerTensorIso H P Q (x ⊗ₜ[ℂ] y)
  let yz := physicalCornerTensorIso H Q R (y ⊗ₜ[ℂ] z)
  change ((F.map (IdempotentCompletion.associator P Q R).hom
      (physicalCornerTensorIso H (IdempotentCompletion.tensorObj P Q) R (xy ⊗ₜ[ℂ] z))) :
      physicalCornerRange H (IdempotentCompletion.tensorObj P (IdempotentCompletion.tensorObj Q R))).val =
    (physicalCornerTensorIso H P (IdempotentCompletion.tensorObj Q R) (x ⊗ₜ[ℂ] yz)).val
  rw [IdempotentCompletion.associator, IdempotentCompletion.cornerIso,
    physicalCornerRealization_cornerHom_val, physicalCornerTensorIso_apply_val,
    physicalCornerTensorIso_apply_val]
  dsimp only [xy, yz]
  rw [physicalCornerTensorIso_apply_val, physicalCornerTensorIso_apply_val]
  exact congrArg
    (fun f : (H.obj P.X ⊗ H.obj Q.X) ⊗ H.obj R.X ⟶ H.obj (P.X ⊗ (Q.X ⊗ R.X)) =>
      f ((x.val ⊗ₜ[ℂ] y.val) ⊗ₜ[ℂ] z.val)) (Functor.LaxMonoidal.associativity H P.X Q.X R.X)

theorem physicalCornerTensor_leftUnit (P : Karoubi C) :
    let F := physicalCornerRealization H
    (λ_ (F.obj P)).hom = (physicalCornerUnitIso H).toModuleIso.hom ▷ F.obj P ≫
      (physicalCornerTensorIso H (𝟙_ (Karoubi C)) P).toModuleIso.hom ≫ F.map (λ_ P).hom := by
  let F := physicalCornerRealization H
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro r x
  change ℂ at r
  change physicalCornerRange H P at x
  apply Subtype.ext
  change r • x.val = ((F.map (IdempotentCompletion.leftUnitor P).hom
    (physicalCornerTensorIso H IdempotentCompletion.tensorUnit P (physicalCornerUnitIso H r ⊗ₜ[ℂ] x))) :
    physicalCornerRange H P).val
  rw [IdempotentCompletion.leftUnitor, IdempotentCompletion.cornerIso,
    physicalCornerRealization_cornerHom_val, physicalCornerTensorIso_apply_val,
    physicalCornerUnitIso_apply_val]
  exact congrArg (fun f : 𝟙_ (ModuleCat.{0} ℂ) ⊗ H.obj P.X ⟶ H.obj P.X =>
    f (r ⊗ₜ[ℂ] x.val)) (Functor.LaxMonoidal.left_unitality H P.X)

theorem physicalCornerTensor_rightUnit (P : Karoubi C) :
    let F := physicalCornerRealization H
    (ρ_ (F.obj P)).hom = F.obj P ◁ (physicalCornerUnitIso H).toModuleIso.hom ≫
      (physicalCornerTensorIso H P (𝟙_ (Karoubi C))).toModuleIso.hom ≫ F.map (ρ_ P).hom := by
  let F := physicalCornerRealization H
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x r
  change physicalCornerRange H P at x
  change ℂ at r
  apply Subtype.ext
  change r • x.val = ((F.map (IdempotentCompletion.rightUnitor P).hom
    (physicalCornerTensorIso H P IdempotentCompletion.tensorUnit (x ⊗ₜ[ℂ] physicalCornerUnitIso H r))) :
    physicalCornerRange H P).val
  rw [IdempotentCompletion.rightUnitor, IdempotentCompletion.cornerIso,
    physicalCornerRealization_cornerHom_val, physicalCornerTensorIso_apply_val,
    physicalCornerUnitIso_apply_val]
  exact congrArg (fun f : H.obj P.X ⊗ 𝟙_ (ModuleCat.{0} ℂ) ⟶ H.obj P.X =>
    f (x.val ⊗ₜ[ℂ] r)) (Functor.LaxMonoidal.right_unitality H P.X)

/-- The restricted tensor and unit comparisons satisfy the monoidal functor laws. -/
def physicalCornerCoreMonoidal : (physicalCornerRealization H).CoreMonoidal where
  εIso := (physicalCornerUnitIso H).toModuleIso
  μIso P Q := (physicalCornerTensorIso H P Q).toModuleIso
  μIso_hom_natural_left := by
    intro X Y f Z
    change _ = (physicalCornerTensorIso H X Z).toModuleIso.hom ≫
      (physicalCornerRealization H).map (IdempotentCompletion.tensorHom f (𝟙 Z))
    have natural := physicalCornerTensorIso_natural H f (𝟙 Z)
    simp only [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id] at natural
    exact natural
  μIso_hom_natural_right := by
    intro X Y Z f
    change _ = (physicalCornerTensorIso H Z X).toModuleIso.hom ≫
      (physicalCornerRealization H).map (IdempotentCompletion.tensorHom (𝟙 Z) f)
    have natural := physicalCornerTensorIso_natural H (𝟙 Z) f
    simp only [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom] at natural
    exact natural
  associativity := physicalCornerTensor_associativity H
  left_unitality := physicalCornerTensor_leftUnit H
  right_unitality := physicalCornerTensor_rightUnit H

/-- Realization by idempotent ranges is strong monoidal. -/
@[instance_reducible]
def physicalCornerRealizationMonoidal : (physicalCornerRealization H).Monoidal :=
  Functor.CoreMonoidal.toMonoidal (physicalCornerCoreMonoidal H)

end

end SymPlGH
