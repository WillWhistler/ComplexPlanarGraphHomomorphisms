module

public import SymPlGH.Evaluation.Symmetric.ReadingOrbitCut
public import SymPlGH.Evaluation.Symmetric.ReadingCompPass
public import SymPlGH.Evaluation.Symmetric.CompletedHalfBraiding
public import SymPlGH.Evaluation.Symmetric.QuotientHalfBraiding
public import SymPlGH.Evaluation.Symmetric.ProjectionHalfBraiding
public import SymPlGH.Evaluation.Symmetric.OpenedHalfBraiding
public import SymPlGH.Evaluation.Symmetric.ImageBraidingSteps

/-!
# The carried half-braiding at the pointed cut category is the image of the half-braiding

Lemma 17.16. A transparent half-braiding of an object of the palette is
carried to the pointed cut category through the opening, the completion in `N`, the trivial projection corner, the
completion in `M`, the orbit quotient and its trivial projection corner. At the image of every object of the palette
the carried half-braiding is the image of the half-braiding (`paletteOrbitCut_imageBraiding`): every step is strict on
the tensor of images, up to the trivial corners.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u v uS vS w

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P] {paletteDagger : MonoidalDagger P}
variable {E : Type uS} [Category.{vS} E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E]
  [RightRigidCategory E] {dE : MonoidalDagger E}
  {J' : E ⥤ Center P} [J'.Braided] {F : E ⥤ ModuleCat.{0} ℂ} [F.LaxBraided]
  (K : DaggerFibre dE paletteDagger (centralImage J') F)
  (passageUnitary : ∀ (X : E) (Y : P), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

/-- The monoidal structure on `Opened (centralImage J') F`. -/
local instance orbitImageOpenedMonoidal : MonoidalCategory (Opened (centralImage J') F) := monoidalOpened J' F
/-- The tensor product on `Opened (centralImage J') F` is additive in each variable. -/
local instance orbitImageOpenedPreadditive : MonoidalPreadditive (Opened (centralImage J') F) :=
  monoidal_opened_preadditive J' F
/-- The tensor product on `Opened (centralImage J') F` is `ℂ`-linear in each variable. -/
local instance orbitImageOpenedLinear : MonoidalLinear ℂ (Opened (centralImage J') F) :=
  monoidal_opened_linear J' F
/-- `inclusion (centralImage J') F` is a monoidal functor. -/
local instance orbitImageInclusion : (inclusion (centralImage J') F).Monoidal := inclusionMonoidal J' F

local notation "DO" => daggerMonoidalOpened K passageUnitary


variable (N : CStarNorm (daggerMonoidalOpened K passageUnitary).toComplexDagger) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance orbitImageCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance orbitImageCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance orbitImageCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `N.toCompleted` is a monoidal functor. -/
local instance orbitImageToCompleted : N.toCompleted.Monoidal := N.monoidalToCompleted T

/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance orbitImageNKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance orbitImageNKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance orbitImageNKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance orbitImageNKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear

local notation "DC" => CStarNorm.monoidalDaggerCompleted (DO) N T

/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance orbitImageProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)
/-- `projectionIncl (DC)` is a monoidal functor. -/
local instance orbitImageProjectionIncl : (projectionIncl (DC)).Monoidal := projectionInclMonoidal (DC)
/-- The property `projectionProperty (DC).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance orbitImageDCProjectionMonoidal : (projectionProperty (DC).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)

local notation "M" => completedProjectionNorm N

/-- The tensor product on `M` does not increase norms. -/
local instance orbitImageProjectionContractive : (M).TensorContractive :=
  completedProjectionNorm_tensorContractive (DO) N
/-- The monoidal structure on `(M).Completed`. -/
local instance orbitImageProjectionCompleted : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (orbitImageProjectionContractive K passageUnitary N)
/-- The tensor product on `(M).Completed` is additive in each variable. -/
local instance orbitImageProjectionCompletedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
/-- The tensor product on `(M).Completed` is `ℂ`-linear in each variable. -/
local instance orbitImageProjectionCompletedLinear : MonoidalLinear ℂ (M).Completed :=
  (M).monoidal_completed_linear
/-- `(M).toCompleted` is a monoidal functor. -/
local instance orbitImageProjectionToCompleted : (M).toCompleted.Monoidal :=
  (M).monoidalToCompleted (orbitImageProjectionContractive K passageUnitary N)

variable {Ab : Type w} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)
variable {L : Type} {A : Alphabet L}

/-- The identity of every object of the completion of `M` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance orbitImageResolves : HasFiniteLabelResolutions (M) S.labels.obj := S.resolves

local notation "J" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (J))

/-- `closedOrbitRel (J)` is a congruence on morphisms. -/
local instance orbitImageCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `CategoryTheory.Quotient (closedOrbitRel (J))`. -/
local instance orbitImageQuotientMonoidal : MonoidalCategory (CategoryTheory.Quotient (closedOrbitRel (J))) :=
  completedOrbitMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- `q` is a monoidal functor. -/
local instance orbitImageQuotientProjection : (q).Monoidal :=
  completedOrbitProjectionMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point

local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

/-- The tensor product on `CategoryTheory.Quotient (closedOrbitRel (J))` is additive in each
    variable. -/
local instance orbitImageQuotientPreadditive : MonoidalPreadditive (CategoryTheory.Quotient (closedOrbitRel (J))) :=
  completed_orbit_monoidal_preadditive (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `CategoryTheory.Quotient (closedOrbitRel (J))` is `ℂ`-linear in each
    variable. -/
local instance orbitImageQuotientLinear : MonoidalLinear ℂ (CategoryTheory.Quotient (closedOrbitRel (J))) :=
  completed_orbit_monoidal_linear (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (CategoryTheory.Quotient (closedOrbitRel (J)))`. -/
local instance orbitImageKaroubiMonoidal : MonoidalCategory (Karoubi (CategoryTheory.Quotient (closedOrbitRel (J)))) :=
  IdempotentCompletion.monoidal
/-- `Karoubi (CategoryTheory.Quotient (closedOrbitRel (J)))` is a `ℂ`-linear category. -/
local instance orbitImageKaroubiLinear : Linear ℂ (Karoubi (CategoryTheory.Quotient (closedOrbitRel (J)))) :=
  karoubiLinear ℂ
/-- The tensor product on `Karoubi (CategoryTheory.Quotient (closedOrbitRel (J)))` is additive in
    each variable. -/
local instance orbitImageKaroubiPreadditive : MonoidalPreadditive
    (Karoubi (CategoryTheory.Quotient (closedOrbitRel (J)))) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (CategoryTheory.Quotient (closedOrbitRel (J)))` is `ℂ`-linear in
    each variable. -/
local instance orbitImageKaroubiMonoidalLinear : MonoidalLinear ℂ
    (Karoubi (CategoryTheory.Quotient (closedOrbitRel (J)))) :=
  karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance orbitImageCutProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

/-- `projectionIncl (Dq)` is a monoidal functor. -/
local instance orbitImageCutIncl : (projectionIncl (Dq)).Monoidal := projectionInclMonoidal (Dq)


/-- The relation `closedOrbitRel (J)` is stable under whiskering. -/
local instance orbitImageStable : CategoryTheory.Quotient.WhiskerStable (closedOrbitRel (J)) :=
  completed_orbit_whisker_stable (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point S.resolves

attribute [local instance] paletteOrbitCutMonoidal


end SymPlGH.Evaluation.Symmetric
