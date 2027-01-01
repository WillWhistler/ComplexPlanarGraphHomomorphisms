module

public import SymPlGH.Evaluation.Symmetric.OrbitCutImageBraiding
public import SymPlGH.Evaluation.Symmetric.OpenedCenterSource
public import SymPlGH.Evaluation.Symmetric.HalfBraidingCentralHom

/-!
# Central images of palette maps at the pointed cut category

See Lemmas 17.19 and 17.16 and Section 17. A
transparent half-braiding of a palette object is carried to its image at the pointed cut category
(`paletteCutHalfBraiding`, the carried half-braiding of `paletteOrbitCut_imageBraiding`); it is unitary for a unitary
half-braiding (`paletteCutHalfBraiding_unitary`), and the image of a map commuting with two such half-braidings commutes
with the carried ones (`paletteOrbitCut_central`): each step of the functor carries morphisms of the centre to
morphisms of the centre.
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

local notation "DO" => daggerMonoidalOpened K passageUnitary

attribute [local instance] orbitImageOpenedMonoidal orbitImageOpenedPreadditive orbitImageOpenedLinear
  orbitImageInclusion
variable (N : CStarNorm (daggerMonoidalOpened K passageUnitary).toComplexDagger) [T : N.TensorContractive]

local notation "DC" => CStarNorm.monoidalDaggerCompleted (DO) N T

local notation "M" => completedProjectionNorm N

attribute [local instance] orbitImageCompletedMonoidal orbitImageCompletedPreadditive orbitImageCompletedLinear
  orbitImageToCompleted orbitImageNKaroubiLinear orbitImageNKaroubiMonoidal orbitImageNKaroubiPreadditive
  orbitImageNKaroubiMonoidalLinear orbitImageProjectionMonoidal orbitImageProjectionIncl
  orbitImageDCProjectionMonoidal orbitImageProjectionContractive orbitImageProjectionCompleted
  orbitImageProjectionCompletedPreadditive orbitImageProjectionCompletedLinear orbitImageProjectionToCompleted
variable {Ab : Type w} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)
variable {L : Type} {A : Alphabet L}

local notation "J" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (J))

local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

attribute [local instance] orbitImageResolves orbitImageCongruence orbitImageQuotientMonoidal
  orbitImageQuotientProjection orbitImageQuotientPreadditive orbitImageQuotientLinear orbitImageKaroubiMonoidal
  orbitImageKaroubiLinear orbitImageKaroubiPreadditive orbitImageKaroubiMonoidalLinear orbitImageCutProjectionMonoidal
  orbitImageCutIncl orbitImageStable

attribute [local instance] paletteOrbitCutMonoidal

variable {Z : P} (b : HalfBraiding Z) (t : ∀ A, (centralPassage J' A Z).inv = (b.β ((centralImage J').obj A)).hom)

variable {Z' : P} (b' : HalfBraiding Z') (t' : ∀ A, (centralPassage J' A Z').inv = (b'.β ((centralImage J').obj A)).hom)

end SymPlGH.Evaluation.Symmetric
