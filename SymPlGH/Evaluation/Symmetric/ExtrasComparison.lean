module

public import SymPlGH.Evaluation.Symmetric.ExtrasCentralFunctor

/-!
# The identity comparison of the central functor of the plus part

See Lemma 17.16 (a larger category `𝒞` contains `𝒟` and has the indicated central functor from `ℰ`) with Section
17. The comparison `extrasτ` of the central image of the plus part with
the inclusion of the plus part into the palette with the extras has identity components (`extrasτ_hom_app`,
`extrasτ_inv_app`), so it is unitary (`extrasτ_unitary`). The half-braiding of the central functor at an object of
the plus part is the half-braiding by the extras (`extrasJ_centralPassage`), so the passage of the central functor
through the comparison is that half-braiding (`extras_passage_hbIso`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] paletteProjectionMonoidal palette₂ProjectionMonoidal paletteInclusionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq
attribute [local instance] to_ext_component_additive toExtComponentMonoidal
  IdempotentCompletion.liftFunctorMonoidal

variable {χ : K.ComponentDatum} (G : K.OpenedGrades χ)
  [LeftRigidCategory (UnitPalette χ)] [IsIdempotentComplete (UnitPalette χ)]
  (T : G.paletteGrades.toStructuralGrading.Balanced) (hZ : ZeroGradePasses χ G)

attribute [local irreducible] paletteInclusion in
/-- **The comparison of the central image with the inclusion of the plus part is unitary.** -/
theorem extrasτ_unitary (A : G.paletteGrades.Even T) :
    (paletteDagger₂ χ).adjoint ((extrasτ G T hZ).hom.app A) = (extrasτ G T hZ).inv.app A :=
  (paletteDagger₂ χ).adjoint_id _

attribute [local irreducible] paletteInclusion in
/-- **The passage of the central functor of the plus part through the comparison is the half-braiding by the
extras.** -/
theorem extras_passage_hbIso (A : G.paletteGrades.Even T) (Y : UnitPalette₂ χ) :
    (centralPassage (extrasJ G T hZ) A Y).hom ≫ (Y ◁ (extrasτ G T hZ).hom.app A) =
      ((extrasτ G T hZ).hom.app A ▷ Y) ≫ (hbIso G hZ A.obj (even_grade G T A) Y).hom := by
  change (centralPassage (extrasJ G T hZ) A Y).hom ≫ (Y ◁ 𝟙 ((centralImage (extrasJ G T hZ)).obj A)) =
    (𝟙 ((centralImage (extrasJ G T hZ)).obj A) ▷ Y) ≫ (centralPassage (extrasJ G T hZ) A Y).hom
  rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.comp_id, Category.id_comp]

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
