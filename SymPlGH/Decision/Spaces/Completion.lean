module

public import SymPlGH.Decision.Spaces.Rigid
public import SymPlGH.Decision.Spaces.Fibre
public import SymPlGH.Core.CornerPhysicalTensor
public import SymPlGH.Core.IdempotentCompletionSymmetric
public import SymPlGH.Core.IdempotentCompletionRigid
public import SymPlGH.Core.Matrix.MatrixEnvelopeLinear
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Sums and ranges of an ordinary reading

Section 43 (sums and ranges, the completion is rigid) and Lemma 43.1
(the category of generated maps closed under ranges). The objects of
`Comp n G t` are the words with a generated self-adjoint idempotent; the
morphisms are the generated maps between the ranges. It is a symmetric,
right rigid, monoidal dagger category, and the coordinate reading restricted
to the ranges (`fibre`) is a faithful, linear, braided monoidal functor.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory Idempotents ComplexDagger
open scoped Matrix Kronecker TensorProduct
open Word

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- A monoidal full subcategory closed under the chosen right duals is right rigid. -/
@[instance_reducible]
def fullRightRigid (P : ObjectProperty C) [P.IsMonoidal] (dual : ∀ X, P X → P (Xᘁ)) :
    RightRigidCategory P.FullSubcategory where
  rightDual X :=
    { rightDual := ⟨X.objᘁ, dual X.obj X.property⟩
      exact :=
        { coevaluation' := ObjectProperty.homMk (η_ X.obj (X.objᘁ))
          evaluation' := ObjectProperty.homMk (ε_ X.obj (X.objᘁ))
          coevaluation_evaluation' :=
            ObjectProperty.hom_ext _ (ExactPairing.coevaluation_evaluation X.obj (X.objᘁ))
          evaluation_coevaluation' :=
            ObjectProperty.hom_ext _ (ExactPairing.evaluation_coevaluation X.obj (X.objᘁ)) } }

end Generic

section Realization

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  (H : C ⥤ ModuleCat.{0} ℂ) [H.Braided]

/-- The realization on idempotent ranges is braided. -/
@[instance_reducible]
def physicalCornerRealizationBraided :
    letI := IdempotentCompletion.monoidal (C := C)
    letI := IdempotentCompletion.braided (C := C)
    letI := physicalCornerRealizationMonoidal H
    (physicalCornerRealization H).Braided := by
  letI := IdempotentCompletion.monoidal (C := C)
  letI := IdempotentCompletion.braided (C := C)
  letI := physicalCornerRealizationMonoidal H
  refine { braided := fun X Y => ?_ }
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  apply Subtype.ext
  change ((physicalCornerRealization H).map (IdempotentCompletion.crossingIso X Y).hom
    ((physicalCornerTensorIso H X Y) (x ⊗ₜ[ℂ] y))).val = (physicalCornerTensorIso H Y X (y ⊗ₜ[ℂ] x)).val
  rw [IdempotentCompletion.crossingIso, IdempotentCompletion.cornerIso,
    physicalCornerRealization_cornerHom_val]
  exact congrArg (fun k : H.obj X.X ⊗ H.obj Y.X ⟶ H.obj (Y.X ⊗ X.X) => k (x.val ⊗ₜ[ℂ] y.val))
    (Functor.LaxBraided.braided (F := H) X.X Y.X)

end Realization

variable {n : ℕ} {G : Word Bool → Word Bool → Type}
  {t : ∀ {X Y : Word Bool}, G X Y → Mat (fun _ => n) X Y}

local notation "S" => ordinary n G t
local notation "B0" => Obj (ordinary n G t)

instance : SymmetricCategory B0 := Obj.symmetric ordinary_flips

instance : Linear ℂ (Karoubi B0) := karoubiLinear ℂ

instance : MonoidalCategory (Karoubi B0) := IdempotentCompletion.monoidal

instance : SymmetricCategory (Karoubi B0) := IdempotentCompletion.symmetric

instance : RightRigidCategory (Karoubi B0) := IdempotentCompletion.rightRigid

instance : MonoidalPreadditive (Karoubi B0) := CompactOpening.karoubi_monoidal_preadditive

instance : MonoidalLinear ℂ (Karoubi B0) := CompactOpening.karoubi_monoidal_linear

/-- The property `projectionProperty (Obj.complexDagger S)` contains the unit and is closed under
    the tensor product. -/
instance projectionMonoidal : (projectionProperty (Obj.complexDagger S)).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Obj.monoidalDagger S)

variable (n G t) in
/-- **Ranges of the generated maps** (Lemma 43.1): words with a generated
self-adjoint idempotent. -/
abbrev Comp := DaggerKaroubi (Obj.complexDagger (ordinary n G t))

local notation "C" => Comp n G t

/-- The dual of an object with the projection property has the projection property. -/
theorem projection_dual (X : Karoubi B0) (h : projectionProperty (Obj.complexDagger S) X) :
    projectionProperty (Obj.complexDagger S) (Xᘁ) := by
  change Obj.adjoint ((X.p)ᘁ) = (X.p)ᘁ
  rw [Obj.adjoint_rightAdjointMate]
  exact congrArg (fun q : X.X ⟶ X.X => rightAdjointMate q) h

instance : RightRigidCategory C := fullRightRigid _ projection_dual

/-- The monoidal dagger of the ranges. -/
abbrev compDagger : MonoidalDagger C := DaggerKaroubi.monoidalDagger (Obj.monoidalDagger S)

instance : (Obj.coordinateFibre S).Braided := Obj.coordinateBraided ordinary_flips

instance : (physicalCornerRealization (Obj.coordinateFibre S)).Monoidal :=
  physicalCornerRealizationMonoidal _

instance : (physicalCornerRealization (Obj.coordinateFibre S)).Braided :=
  physicalCornerRealizationBraided _

instance : (physicalCornerRealization (Obj.coordinateFibre S)).Linear ℂ :=
  physicalCornerRealization_linear _

variable (n G t) in
/-- **The coordinate fibre on ranges.** -/
abbrev fibre : C ⥤ ModuleCat.{0} ℂ :=
  (projectionProperty (Obj.complexDagger S)).ι ⋙ physicalCornerRealization (Obj.coordinateFibre S)

example : (fibre n G t).Braided := inferInstance
example : (fibre n G t).Faithful := inferInstance
example : (fibre n G t).Additive := inferInstance
example : (fibre n G t).Linear ℂ := inferInstance
example : SymmetricCategory C := inferInstance
example : MonoidalLinear ℂ C := inferInstance

end SymPlGH.Decision.Spaces
