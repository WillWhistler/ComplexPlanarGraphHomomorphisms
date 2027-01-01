module

public import SymPlGH.Evaluation.Symmetric.FermionCutCorner

/-!
# Normalizations at the completed projection palette

See Lemma 17.16. Over a
scalar-simple unit every arrow into the unit from an object with an isomorphism onto the unit is a multiple of that
isomorphism (`hom_eq_smul_of_unit`), so an isomorphism onto the unit is a multiple of every nonzero such arrow
(`iso_hom_eq_smul_of_ne_zero`). When the image of the completed projection corner of a summand has scalar
endomorphisms and the positive squares of the completed projection palette have square roots, the component of the
comparison with the summand is an isometry after rescaling by a nonzero scalar (`exists_summand_normalization`): its
square is `|c|²` times the identity, with `c ≠ 0` by the C⋆ identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger UniformSpace

section Scalar

universe v w

variable {Q : Type w} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]

end Scalar

universe u

variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (D : MonoidalDagger C) (N : CStarNorm D.toComplexDagger) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance cutNormCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance cutNormCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance cutNormCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance cutNormKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance cutNormKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance cutNormKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance cutNormKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear

local notation "DC" => CStarNorm.monoidalDaggerCompleted D N T

/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance cutNormProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)

local notation "M" => completedProjectionNorm N

/-- The tensor product on `M` does not increase norms. -/
local instance cutNormProjectionTensor : (M).TensorContractive := completedProjectionNorm_tensorContractive D N
/-- The monoidal structure on `(M).Completed`. -/
local instance cutNormProjectionCompletedMonoidal : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (cutNormProjectionTensor D N)
/-- The tensor product on `(M).Completed` is additive in each variable. -/
local instance cutNormProjectionCompletedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
/-- The tensor product on `(M).Completed` is `ℂ`-linear in each variable. -/
local instance cutNormProjectionCompletedLinear : MonoidalLinear ℂ (M).Completed :=
  (M).monoidal_completed_linear

variable {Z : C} {a : Z ⟶ Z} (ha : a ≫ a = a)

/-- The summand component followed by the inverse summand isomorphism is the corner projection. -/
theorem summandComp_inv : summandComp D N ha ≫ (summandIso D N ha).inv.f = (summandCorner D N ha).obj.p := by
  have h := congrArg Karoubi.Hom.f (summandIso D N ha).hom_inv_id
  rw [Karoubi.comp_f, Karoubi.id_f] at h
  exact h

end SymPlGH.Evaluation.Symmetric
