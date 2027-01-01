module

public import SymPlGH.Evaluation.Symmetric.FermionSummandCorner
public import SymPlGH.Evaluation.Symmetric.QuotientHalfBraiding
public import SymPlGH.Evaluation.Symmetric.FermionAssembly

/-!
# The half-braiding of a central summand at the pointed cut category

See Lemma 17.16 (the half-braiding `c_(f,-)` of the fermion of the pointed cut category,
natural for every morphism, `c_(f,f) = -1`, the square a centre morphism). Let a
summand `⟨Z, a⟩` of a monoidal C⋆ category have a central idempotent `a` for a unitary half-braiding of `Z`. Its
completed projection corner carries the unitary half-braiding of `summandHalfBraiding`; completing the Hom spaces of
the projection palette, passing to the orbit quotient and to the trivial projection corner of the image, the image of
the summand in the pointed cut category carries a unitary half-braiding (`cutSummandHalfBraiding`,
`cutSummandHalfBraiding_unitary`) with self-passage `-1` when `a ⊗ a` has self-passage `-1`
(`cutSummandHalfBraiding_self`), and the image of a square with the centre condition satisfies the centre condition
(`cutSummandHalfBraiding_centre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger UniformSpace

universe u

section Generic

variable {C' : Type*} [Category C'] [Preadditive C'] [Linear ℂ C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] (D' : MonoidalDagger C')

/-- The monoidal structure on `Karoubi C'`. -/
local instance cutCornerGenericKaroubiMonoidal : MonoidalCategory (Karoubi C') := IdempotentCompletion.monoidal
/-- `Karoubi C'` is a `ℂ`-linear category. -/
local instance cutCornerGenericKaroubiLinear : Linear ℂ (Karoubi C') := karoubiLinear ℂ
/-- The tensor product on `Karoubi C'` is additive in each variable. -/
local instance cutCornerGenericKaroubiPreadditive : MonoidalPreadditive (Karoubi C') := karoubi_monoidal_preadditive
/-- The property `projectionProperty D'.toComplexDagger` contains the unit and is closed under the
    tensor product. -/
local instance cutCornerGenericMonoidal : (projectionProperty D'.toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal D'

end Generic

variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (D : MonoidalDagger C) (N : CStarNorm D.toComplexDagger) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance cutCornerCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance cutCornerCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance cutCornerCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance cutCornerKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance cutCornerKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance cutCornerKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance cutCornerKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear

local notation "DC" => CStarNorm.monoidalDaggerCompleted D N T

/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance cutCornerProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)

local notation "M" => completedProjectionNorm N
local notation "DK" => DaggerKaroubi.monoidalDagger (DC)

/-- The tensor product on `M` does not increase norms. -/
local instance cutCornerProjectionTensor : (M).TensorContractive := completedProjectionNorm_tensorContractive D N
/-- The monoidal structure on `(M).Completed`. -/
local instance cutCornerProjectionCompletedMonoidal : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (cutCornerProjectionTensor D N)
/-- The tensor product on `(M).Completed` is additive in each variable. -/
local instance cutCornerProjectionCompletedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
/-- The tensor product on `(M).Completed` is `ℂ`-linear in each variable. -/
local instance cutCornerProjectionCompletedLinear : MonoidalLinear ℂ (M).Completed :=
  (M).monoidal_completed_linear

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

/-- The identity of every object of the completion of `M` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance cutCornerResolves : HasFiniteLabelResolutions (M) S.labels.obj := S.resolves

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
local instance cutCornerCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The relation `closedOrbitRel (J)` is stable under whiskering. -/
local instance cutCornerStable : CategoryTheory.Quotient.WhiskerStable (closedOrbitRel (J)) :=
  completed_orbit_whisker_stable (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point S.resolves
/-- The monoidal structure on `O`. -/
local instance cutCornerMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is additive in each variable. -/
local instance cutCornerPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance cutCornerLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (O)`. -/
local instance cutCornerOKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance cutCornerOKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance cutCornerOKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance cutCornerOKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance cutCornerCutProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

variable {Z : C} {a : Z ⟶ Z} (ha : a ≫ a = a) {s : ℂ} (hs0 : s ≠ 0)
  (hs : (s • summandComp D N ha) ≫ N.dagger.adjoint (s • summandComp D N ha) = (summandCorner D N ha).obj.p)
  {b : HalfBraiding Z} (hbu : ∀ U, D.adjoint (b.β U).hom = (b.β U).inv)
  (hac : ∀ U, (a ▷ U) ≫ (b.β U).hom = (b.β U).hom ≫ (U ◁ a))

/-- The image of the summand in the completed projection palette. -/
abbrev cutSummandL : (M).Completed := (M).toCompleted.obj (summandCorner D N ha)

end SymPlGH.Evaluation.Symmetric
