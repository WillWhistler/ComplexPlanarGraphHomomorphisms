module

public import SymPlGH.Literature.CompactOpeningDaggerKaroubi
public import SymPlGH.Literature.CompactOpeningCompletedEnd
public import SymPlGH.Core.IdempotentCompletionInclusionMonoidal

/-!
# Norm and tensor on projections in the completed opening

A corner in a completed Hom space is the closed image of cutting by
its two idempotents. Its norm is the original completed norm, so no
additional arrows appear when the corner Hilbert-norm data is completed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ComplexDagger

open CategoryTheory MonoidalCategory Idempotents

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  {d : ComplexDagger C} (N : CStarNorm d)

namespace CStarNorm

/-- The Hom norms already on the completed category. -/
def completedNorm : CStarNorm N.dagger where
  homNorm X Y :=
    { toFun := fun f : X ⟶ Y => ‖f‖
      map_zero' := norm_zero
      add_le' := norm_add_le
      neg' := norm_neg
      eq_zero_of_map_eq_zero' := fun _ => norm_eq_zero.mp }
  smul_le z f := norm_smul_le z f
  comp_le := N.norm_completedComp_le
  adjoint_isometry := N.norm_completedAdjoint
  cstar := N.completed_cstar

/-- A Hom space that is already complete is unchanged by completion. -/
theorem toCompleted_map_surjective_of_complete (X Y : C) [CompleteSpace (N.AlgebraicHom X Y)] :
    Function.Surjective (fun f : X ⟶ Y => N.toCompleted.map f) := by
  let coeMap : N.AlgebraicHom X Y → UniformSpace.Completion (N.AlgebraicHom X Y) := (↑)
  have dense : DenseRange coeMap := UniformSpace.Completion.denseRange_coe
  have closed : IsClosed (Set.range coeMap) :=
    (UniformSpace.Completion.isUniformInducing_coe _).isComplete_range.isClosed
  intro f
  change f ∈ Set.range coeMap
  rw [← closed.closure_eq, dense.closure_range]
  exact Set.mem_univ _

section Tensor

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [T : N.TensorContractive]
/-- The monoidal structure on `N.Completed`. -/
local instance cornersCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T

/-- The completed Hom norms still satisfy the tensor bounds. -/
theorem completedNorm_tensorContractive : N.completedNorm.TensorContractive where
  left W {_ _} f := N.norm_completedLeft_le T W f
  right W {_ _} f := N.norm_completedRight_le T W f

end Tensor
end CStarNorm

namespace DaggerKaroubi

/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance completedCornersLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ

local notation "P" => DaggerKaroubi N.dagger
local notation "M" => norm N.dagger N.completedNorm

private theorem range_underlying (X Y : P) :
    Set.range (underlying N.dagger (X := X) (Y := Y)) =
      {f : X.obj.X ⟶ Y.obj.X | X.obj.p ≫ f ≫ Y.obj.p = f} := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact g.hom.comm
  · intro hf
    exact ⟨ObjectProperty.homMk (⟨f, hf⟩ : X.obj ⟶ Y.obj), rfl⟩

/-- Projection corners are complete for their inherited norm. -/
theorem completeSpace_algebraicHom (X Y : P) : CompleteSpace ((M).AlgebraicHom X Y) := by
  let read : (M).AlgebraicHom X Y → (X.obj.X ⟶ Y.obj.X) := underlying N.dagger
  have isometry : Isometry read := Isometry.of_dist_eq fun f g => by
    rw [dist_eq_norm_neg_add, dist_eq_norm_neg_add]
    rfl
  apply isometry.isUniformInducing.completeSpace
  change IsComplete (Set.range (underlying N.dagger (X := X) (Y := Y)))
  rw [range_underlying]
  simpa only [Function.comp_apply, id_eq, Category.assoc] using
    (isClosed_eq ((N.continuous_postcomp Y.obj.p).comp (N.continuous_precomp X.obj.p))
      continuous_id).isComplete

/-- Completing the projection Hom spaces adds no morphisms. -/
theorem completedNorm_map_surjective (X Y : P) :
    Function.Surjective (fun f : X ⟶ Y => (M).toCompleted.map f) := by
  let : CompleteSpace ((M).AlgebraicHom X Y) := completeSpace_algebraicHom N X Y
  exact (M).toCompleted_map_surjective_of_complete X Y

end DaggerKaroubi
end SymPlGH.ComplexDagger
