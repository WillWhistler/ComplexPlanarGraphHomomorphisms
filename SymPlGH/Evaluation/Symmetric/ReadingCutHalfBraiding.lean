module

public import SymPlGH.Evaluation.Symmetric.OrbitCutTensorCentral

/-!
# Carried half-braidings at the pointed cut category with the monoidal structure of the reading at the cut

See Lemmas 17.16 and 17.19 and Section 17.
A transparent half-braiding of a palette object is carried step by step (opening, norm completion, projections,
completion in the projection norm, orbit quotient, projections) to a half-braiding of its image at the pointed cut
category (`readingCutHB`), with the monoidal structure of the reading at the cut. At the image of every palette object
it is the image of the half-braiding (`readingCutHB_image`); it is unitary for a unitary half-braiding
(`readingCutHB_unitary`); images of central palette maps are central (`readingCutHB_central`), and so are the tensor and
unit comparisons of the functor to the cut (`readingCutHB_μ_central`, `readingCutHB_ε_central`), hence the images of
central products and units (`readingCutHB_mul_central`, `readingCutHB_unit_central`).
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

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened K passageUnitary).toComplexDagger) [T : N.TensorContractive]

local notation "DC" => CStarNorm.monoidalDaggerCompleted (DO) N T
local notation "M" => completedProjectionNorm N

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

variable {Ab : Type w} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

local notation "J" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal

/-- The relation `closedOrbitRel (J)` is stable under whiskering. -/
local instance readingCutHBStable : CategoryTheory.Quotient.WhiskerStable (closedOrbitRel (J)) :=
  completed_orbit_whisker_stable (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point S.resolves

variable {Z : P} (b : HalfBraiding Z) (t : ∀ A, (centralPassage J' A Z).inv = (b.β ((centralImage J').obj A)).hom)

/-- **The carried half-braiding of the image of a transparent half-braided palette object** at the pointed cut
category, with the monoidal structure of the reading at the cut. -/
def readingCutHB : HalfBraiding ((paletteOrbitCut K passageUnitary N S).obj Z) :=
  cornerHalfBraiding (Dq) (CategoryTheory.Quotient.quotientHalfBraiding (closedOrbitRel (J))
    (CStarNorm.completedHalfBraiding (D := DaggerKaroubi.monoidalDagger (DC)) (M)
      (T := readingCutProjectionContractive K passageUnitary N)
      (cornerHalfBraiding (DC) (N.completedHalfBraiding (openedHalfBraiding J' F b t)))))

/-- **At the image of every palette object the carried half-braiding is the image of the half-braiding.** -/
theorem readingCutHB_image (U : P) :
    ImageBraidingAt (paletteOrbitCut K passageUnitary N S) b (readingCutHB K passageUnitary N S b t) U := by
  refine @ImageBraidingAt.comp _ _ _ _ _ _ _ _ _ _ (inclusionMonoidal J' F) _
    (monoidalCompOf _ _ (N.monoidalToCompleted T) (monoidalCompOf _ _ (projectionInclMonoidal (DC))
      (monoidalCompOf _ _ ((M).monoidalToCompleted (readingCutProjectionContractive K passageUnitary N))
        (monoidalCompOf _ _ (completedOrbitProjectionMonoidal (M) S.dagger S.dagger_eq S.labels.obj
          S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point) (projectionInclMonoidal (Dq))))))
    _ _ (openedHalfBraiding J' F b t) _ _ ?_ ?_
  rotate_left
  refine @ImageBraidingAt.comp _ _ _ _ _ _ _ _ _ _ (N.monoidalToCompleted T) _
    (monoidalCompOf _ _ (projectionInclMonoidal (DC))
      (monoidalCompOf _ _ ((M).monoidalToCompleted (readingCutProjectionContractive K passageUnitary N))
        (monoidalCompOf _ _ (completedOrbitProjectionMonoidal (M) S.dagger S.dagger_eq S.labels.obj
          S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point) (projectionInclMonoidal (Dq)))))
    _ _ (N.completedHalfBraiding (openedHalfBraiding J' F b t)) _ _ ?_ ?_
  rotate_left
  refine @ImageBraidingAt.comp _ _ _ _ _ _ _ _ _ _ (projectionInclMonoidal (DC)) _
    (monoidalCompOf _ _ ((M).monoidalToCompleted (readingCutProjectionContractive K passageUnitary N))
      (monoidalCompOf _ _ (completedOrbitProjectionMonoidal (M) S.dagger S.dagger_eq S.labels.obj
        S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point) (projectionInclMonoidal (Dq))))
    _ _ (cornerHalfBraiding (DC) (N.completedHalfBraiding (openedHalfBraiding J' F b t))) _ _ ?_ ?_
  rotate_left
  refine @ImageBraidingAt.comp _ _ _ _ _ _ _ _ _ _
    ((M).monoidalToCompleted (readingCutProjectionContractive K passageUnitary N)) _
    (monoidalCompOf _ _ (completedOrbitProjectionMonoidal (M) S.dagger S.dagger_eq S.labels.obj
      S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point) (projectionInclMonoidal (Dq)))
    _ _ (CStarNorm.completedHalfBraiding (D := DaggerKaroubi.monoidalDagger (DC)) (M)
      (T := readingCutProjectionContractive K passageUnitary N) (cornerHalfBraiding (DC) (N.completedHalfBraiding
        (openedHalfBraiding J' F b t)))) _ _ ?_ ?_
  rotate_left
  refine @ImageBraidingAt.comp _ _ _ _ _ _ _ _ _ _
    (completedOrbitProjectionMonoidal (M) S.dagger S.dagger_eq S.labels.obj
      S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point) _ (projectionInclMonoidal (Dq))
    _ _ (CategoryTheory.Quotient.quotientHalfBraiding (closedOrbitRel (J)) (CStarNorm.completedHalfBraiding
      (D := DaggerKaroubi.monoidalDagger (DC)) (M)
      (T := readingCutProjectionContractive K passageUnitary N) (cornerHalfBraiding (DC) (N.completedHalfBraiding
        (openedHalfBraiding J' F b t))))) _ _ ?_ ?_
  · exact quotientHalfBraiding_image (closedOrbitRel (J)) _ _
  · exact cornerHalfBraiding_image (Dq) _ _
  · exact openedHalfBraiding_image b t U
  · exact completedHalfBraiding_image N _ _
  · exact cornerHalfBraiding_image (DC) _ _
  · exact completedHalfBraiding_image (D := DaggerKaroubi.monoidalDagger (DC)) (M)
      (T := readingCutProjectionContractive K passageUnitary N) _ _

set_option maxHeartbeats 400000 in
/-- **The carried half-braiding is unitary** for a unitary half-braiding. -/
theorem readingCutHB_unitary (hbu : ∀ U, paletteDagger.adjoint (b.β U).hom = (b.β U).inv) (U : OC) :
    (orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso S.labels.tensorIso
        S.point).adjoint ((readingCutHB K passageUnitary N S b t).β U).hom =
      ((readingCutHB K passageUnitary N S b t).β U).inv := by
  have h₁ := openedHalfBraiding_unitary K passageUnitary b t hbu
  have h₂ := CStarNorm.completedHalfBraiding_unitary N (openedHalfBraiding J' F b t) h₁
  have h₃ := cornerHalfBraiding_unitary (DC) (N.completedHalfBraiding (openedHalfBraiding J' F b t)) h₂
  have h₄ := fun U => CStarNorm.completedHalfBraiding_unitary (D := DaggerKaroubi.monoidalDagger (DC)) (M)
    (T := readingCutProjectionContractive K passageUnitary N)
    (cornerHalfBraiding (DC) (N.completedHalfBraiding (openedHalfBraiding J' F b t))) h₃ U
  have e : ∀ {X Y : (M).Completed} (k : X ⟶ Y), S.dagger.adjoint k = (M).dagger.adjoint k := fun k => by
    rw [S.dagger_eq]
  have h₅ := @CategoryTheory.Quotient.quotientHalfBraiding_unitary_of _ _ _ (closedOrbitRel (J)) _ _
    (fun {_ _} g => (Dq).adjoint g) (fun {_ _} g => S.dagger.adjoint g)
    (fun g => completedOrbitAdjoint_map (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point g)
    _ (fun U => (e _).trans (h₄ U))
  exact cornerHalfBraiding_unitary (Dq) _ h₅ U

variable {Z' : P} (b' : HalfBraiding Z') (t' : ∀ A, (centralPassage J' A Z').inv = (b'.β ((centralImage J').obj A)).hom)

set_option maxHeartbeats 650000 in
/-- **The image of a central palette map is central** for the carried half-braidings. -/
theorem readingCutHB_central {g : Z ⟶ Z'} (hg : CentralHom b b' g) :
    CentralHom (readingCutHB K passageUnitary N S b t) (readingCutHB K passageUnitary N S b' t')
      ((paletteOrbitCut K passageUnitary N S).map g) := by
  have h₁ := (openedCenterHom J' F t t' ⟨g, hg⟩).comm
  have h₂ := CStarNorm.completed_central N h₁
  have h₃ := cornerHalfBraiding_central (DC) _ h₂
  have h₄ := CStarNorm.completed_central (D := DaggerKaroubi.monoidalDagger (DC)) (M)
    (T := readingCutProjectionContractive K passageUnitary N) h₃
  have h₅ := CategoryTheory.Quotient.quotient_central (closedOrbitRel (J)) h₄
  exact cornerHalfBraiding_central (Dq) _ h₅

/-- **The tensor comparison of the functor to the pointed cut category is central** for the tensor of the carried
half-braidings and the carried half-braiding of the tensor. -/
theorem readingCutHB_μ_central :
    CentralHom (tensorHB (readingCutHB K passageUnitary N S b t) (readingCutHB K passageUnitary N S b' t'))
      (readingCutHB K passageUnitary N S (tensorHB b b') (tensorHB_transparent J' t t'))
      (Functor.LaxMonoidal.μ (paletteOrbitCut K passageUnitary N S) Z Z') := by
  intro U
  have r := paletteOrbitCutRetract K passageUnitary N S U
  have h₁ := readingCutHB_image K passageUnitary N S b t (U.obj.X.as.obj.X)
  have h₂ := readingCutHB_image K passageUnitary N S b' t' (U.obj.X.as.obj.X)
  have h₃ := readingCutHB_image K passageUnitary N S (tensorHB b b') (tensorHB_transparent J' t t')
    (U.obj.X.as.obj.X)
  have hW := imageBraiding_tensor_comm (paletteOrbitCut K passageUnitary N S) b b' _ h₁ h₂ h₃
  exact halfBraiding_comm_of_retract r hW

/-- **The unit comparison of the functor to the pointed cut category is central** for the half-braiding of the unit
and the carried half-braiding of the half-braiding of the unit. -/
theorem readingCutHB_ε_central :
    CentralHom unitHB (readingCutHB K passageUnitary N S unitHB (unitHB_transparent J'))
      (Functor.LaxMonoidal.ε (paletteOrbitCut K passageUnitary N S)) := by
  intro U
  have r := paletteOrbitCutRetract K passageUnitary N S U
  have h := readingCutHB_image K passageUnitary N S unitHB (unitHB_transparent J') (U.obj.X.as.obj.X)
  have hW := imageBraiding_unit_comm (paletteOrbitCut K passageUnitary N S) (unitHB_β_hom (Q := P))
    (unitHB_β_hom (Q := OC)) _ h
  exact halfBraiding_comm_of_retract r hW

/-- **A product commuting with a transparent half-braiding is carried to a central product** at the pointed cut
category, through the tensor comparison of the functor to the cut. -/
theorem readingCutHB_mul_central {g : Z ⊗ Z ⟶ Z} (hg : CentralHom (tensorHB b b) b g) :
    CentralHom (tensorHB (readingCutHB K passageUnitary N S b t) (readingCutHB K passageUnitary N S b t))
      (readingCutHB K passageUnitary N S b t)
      (Functor.LaxMonoidal.μ (paletteOrbitCut K passageUnitary N S) Z Z ≫
        (paletteOrbitCut K passageUnitary N S).map g) :=
  have h₁ := readingCutHB_central K passageUnitary N S (tensorHB b b) (tensorHB_transparent J' t t) b t hg
  have h₂ := readingCutHB_μ_central K passageUnitary N S b t b t
  h₂.comp h₁

/-- **A unit commuting with a transparent half-braiding is carried to a central unit** at the pointed cut category,
through the unit comparison of the functor to the cut. -/
theorem readingCutHB_unit_central {g : 𝟙_ P ⟶ Z} (hg : CentralHom unitHB b g) :
    CentralHom unitHB (readingCutHB K passageUnitary N S b t)
      (Functor.LaxMonoidal.ε (paletteOrbitCut K passageUnitary N S) ≫ (paletteOrbitCut K passageUnitary N S).map g) :=
  have h₁ := readingCutHB_central K passageUnitary N S unitHB (unitHB_transparent J') b t hg
  have h₂ := readingCutHB_ε_central K passageUnitary N S
  h₂.comp h₁

end SymPlGH.Evaluation.Symmetric
