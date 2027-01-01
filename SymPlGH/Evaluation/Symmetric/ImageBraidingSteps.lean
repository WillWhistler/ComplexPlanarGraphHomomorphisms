module

public import SymPlGH.Evaluation.Symmetric.ReadingCompPass
public import SymPlGH.Evaluation.Symmetric.ReadingSteps
public import SymPlGH.Evaluation.Symmetric.CompletedHalfBraiding
public import SymPlGH.Evaluation.Symmetric.QuotientHalfBraiding
public import SymPlGH.Evaluation.Symmetric.ProjectionHalfBraiding
public import SymPlGH.Evaluation.Symmetric.OpenedHalfBraiding

/-!
# The carried half-braidings are images along each step of the cut chain

Lemma 17.16. Each step of the chain from the palette to the pointed cut
category is strict monoidal on the images of objects, and the half-braiding it carries is the image of the given one:
the opening (`openedHalfBraiding_image`), the completion of the Hom spaces (`completedHalfBraiding_image`), the
trivial projection corner (`cornerHalfBraiding_image`) and the monoidal quotient (`quotientHalfBraiding_image`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u v uS vS

section Opened

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P]
  {E : Type uS} [Category.{vS} E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E]
  [RightRigidCategory E] {J' : E ⥤ Center P} [J'.Braided] {F : E ⥤ ModuleCat.{0} ℂ} [F.LaxBraided]

/-- The monoidal structure on `Opened (centralImage J') F`. -/
local instance imageStepsOpenedMonoidal : MonoidalCategory (Opened (centralImage J') F) := monoidalOpened J' F
/-- `inclusion (centralImage J') F` is a monoidal functor. -/
local instance imageStepsInclusion : (inclusion (centralImage J') F).Monoidal := inclusionMonoidal J' F

/-- **The opened half-braiding is the image of the half-braiding** along the inclusion into the opening. -/
theorem openedHalfBraiding_image {Z : P} (b : HalfBraiding Z)
    (t : ∀ A, (centralPassage J' A Z).inv = (b.β ((centralImage J').obj A)).hom) (U : P) :
    ImageBraidingAt (inclusion (centralImage J') F) b (openedHalfBraiding J' F b t) U := by
  unfold ImageBraidingAt
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  erw [Category.id_comp, Category.comp_id]
  try rfl

end Opened

section Completed

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {D : MonoidalDagger C} (N : CStarNorm D.toComplexDagger) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance imageStepsCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- `N.toCompleted` is a monoidal functor. -/
local instance imageStepsToCompleted : N.toCompleted.Monoidal := N.monoidalToCompleted T

/-- **The completed half-braiding is the image of the half-braiding** along the completion of the Hom spaces. -/
theorem completedHalfBraiding_image {X : C} (b : HalfBraiding X) (U : C) :
    ImageBraidingAt N.toCompleted b (N.completedHalfBraiding b) U := by
  unfold ImageBraidingAt
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  erw [Category.id_comp, Category.comp_id]
  try rfl

end Completed

section Corner

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (D : MonoidalDagger C)

/-- `Karoubi C` is a `ℂ`-linear category. -/
local instance imageStepsKaroubiLinear : Linear ℂ (Karoubi C) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi C`. -/
local instance imageStepsKaroubiMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi C` is additive in each variable. -/
local instance imageStepsKaroubiPreadditive : MonoidalPreadditive (Karoubi C) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi C` is `ℂ`-linear in each variable. -/
local instance imageStepsKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi C) := karoubi_monoidal_linear
/-- The property `projectionProperty D.toComplexDagger` contains the unit and is closed under the
    tensor product. -/
local instance imageStepsProjectionMonoidal : (projectionProperty D.toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal D
/-- `projectionIncl D` is a monoidal functor. -/
local instance imageStepsProjectionIncl : (projectionIncl D).Monoidal := projectionInclMonoidal D

/-- **The corner half-braiding is the image of the half-braiding** along the inclusion into the projections. -/
theorem cornerHalfBraiding_image {Z : C} (b : HalfBraiding Z) (U : C) :
    ImageBraidingAt (projectionIncl D) b (cornerHalfBraiding D b) U := by
  unfold ImageBraidingAt
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  rw [cornerHalfBraiding_β_f]
  change (Z ◁ 𝟙 U) ≫ (b.β U).hom = (IdempotentCompletion.includeTensorIso Z U).hom.f ≫ (b.β U).hom ≫
    (IdempotentCompletion.includeTensorIso U Z).inv.f
  rw [IdempotentCompletion.includeTensorIso_hom_f, IdempotentCompletion.includeTensorIso_inv_f,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  exact (Category.id_comp _).symm

end Corner

section Quotient

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (r : HomRel C) [stable : Quotient.WhiskerStable r]

/-- The monoidal structure on `Quotient r`. -/
local instance imageStepsQuotientMonoidal : MonoidalCategory (Quotient r) := Quotient.monoidalOfWhiskerStable r stable
/-- `Quotient.functor r` is a monoidal functor. -/
local instance imageStepsQuotientFunctor : (Quotient.functor r).Monoidal := Quotient.functorMonoidalOfWhiskerStable r

/-- **The quotient half-braiding is the image of the half-braiding** along the quotient functor. -/
theorem quotientHalfBraiding_image {X : C} (b : HalfBraiding X) (U : C) :
    ImageBraidingAt (Quotient.functor r) b (Quotient.quotientHalfBraiding r b) U := by
  unfold ImageBraidingAt
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  erw [Category.id_comp, Category.comp_id]
  try rfl

end Quotient

end SymPlGH.Evaluation.Symmetric
