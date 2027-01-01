module

public import SymPlGH.Evaluation.Symmetric.FermionCutSquare

/-!
# The square of the image of a central summand at the pointed cut category

See Lemma 17.16. The square of a summand `⟨Z, a⟩` of a monoidal C⋆ category, carried to the completed
projection palette, passes to the trivial projection corner of the image of the summand in the pointed cut category
(`cutSummandSquare`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger UniformSpace

universe u


variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (D : MonoidalDagger C) (N : CStarNorm D.toComplexDagger) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance cutBraidCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance cutBraidCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance cutBraidCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance cutBraidKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance cutBraidKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance cutBraidKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance cutBraidKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear

local notation "DC" => CStarNorm.monoidalDaggerCompleted D N T

/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance cutBraidProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)

local notation "M" => completedProjectionNorm N
local notation "DK" => DaggerKaroubi.monoidalDagger (DC)

/-- The tensor product on `M` does not increase norms. -/
local instance cutBraidProjectionTensor : (M).TensorContractive := completedProjectionNorm_tensorContractive D N
/-- The monoidal structure on `(M).Completed`. -/
local instance cutBraidProjectionCompletedMonoidal : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (cutBraidProjectionTensor D N)
/-- The tensor product on `(M).Completed` is additive in each variable. -/
local instance cutBraidProjectionCompletedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
/-- The tensor product on `(M).Completed` is `ℂ`-linear in each variable. -/
local instance cutBraidProjectionCompletedLinear : MonoidalLinear ℂ (M).Completed :=
  (M).monoidal_completed_linear

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

/-- The identity of every object of the completion of `M` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance cutBraidResolves : HasFiniteLabelResolutions (M) S.labels.obj := S.resolves

local notation "J" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- `closedOrbitRel (J)` is a congruence on morphisms. -/
local instance cutBraidCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The relation `closedOrbitRel (J)` is stable under whiskering. -/
local instance cutBraidStable : CategoryTheory.Quotient.WhiskerStable (closedOrbitRel (J)) :=
  completed_orbit_whisker_stable (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point S.resolves
/-- The monoidal structure on `O`. -/
local instance cutBraidMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is additive in each variable. -/
local instance cutBraidPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance cutBraidLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (O)`. -/
local instance cutBraidOKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance cutBraidOKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance cutBraidOKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance cutBraidOKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance cutBraidCutProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

/-- `Karoubi C` is a `ℂ`-linear category. -/
local instance cutBraidSourceLinear : Linear ℂ (Karoubi C) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi C`. -/
local instance cutBraidSourceMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal

/-- `completedProjectionFunctor D N` is a monoidal functor. -/
local instance cutBraidFMonoidal : (completedProjectionFunctor D N).Monoidal := completedProjectionFunctorMonoidal D N

variable {Z : C} {a : Z ⟶ Z} (ha : a ≫ a = a)
  {b : HalfBraiding Z} (hbu : ∀ U, D.adjoint (b.β U).hom = (b.β U).inv)
  (hac : ∀ U, (a ▷ U) ≫ (b.β U).hom = (b.β U).hom ≫ (U ◁ a))

end SymPlGH.Evaluation.Symmetric
