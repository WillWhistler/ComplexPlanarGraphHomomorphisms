module

public import SymPlGH.Evaluation.Symmetric.FermionNeutralCutReading
public import SymPlGH.Evaluation.Symmetric.FermionSectorSpecial

/-!
# The special law of a graded read product at the pointed cut category of a reading

See Lemma 17.16: the restricted products `m_(g,h) = sqrt(r) mu_(g,h)` are
coisometries. For a reading of the palette and an isometry `ι₀` onto a letter, the special law
`c ((Π ⊗ Π) μ)^* (Π ⊗ Π) μ = Π` of the read product for the range projection `Π = ι₀^* ι₀` passes to the reading at
the pointed cut category and the image of `ι₀` (`paletteCut_special_law`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open Functor.LaxMonoidal Functor.OplaxMonoidal



variable {P : Type} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P] {paletteDagger : MonoidalDagger P}
variable {E : Type} [Category.{0} E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E]
  [RightRigidCategory E] {dE : MonoidalDagger E}
  {J' : E ⥤ Center P} [J'.Braided] {F : E ⥤ ModuleCat.{0} ℂ} [F.Braided]
  (K : DaggerFibre dE paletteDagger (centralImage J') F)
  (passageUnitary : ∀ (X : E) (Y : P), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened K passageUnitary).toComplexDagger) [T : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal

local notation "OCd" => orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
  S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point

attribute [local instance] openedOrbitCutMonoidal openedOrbitCut_additive openedOrbitCut_linear

local notation "M" => completedProjectionNorm N
local notation "Jo" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (Jo))
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

set_option quotPrecheck false in
local notation "Qf" => (q) ⋙ projectionIncl (Dq)

set_option quotPrecheck false in
local notation "pOC" => paletteOrbitCut K passageUnitary N S

set_option quotPrecheck false in
local notation "preK" V => (M).toCompleted.obj ((projectionIncl (CStarNorm.monoidalDaggerCompleted
  (daggerMonoidalOpened K passageUnitary) N T)).obj (N.toCompleted.obj ((inclusion (centralImage J') F).obj V)))

attribute [local instance] SymPlGH.Evaluation.Ordinary.Palette.paletteOrbitCut_additive
  SymPlGH.Evaluation.Ordinary.Palette.paletteOrbitCut_linear

/-- **The special law of the read product at the pointed cut category** (Section 17): from
`c ((Π ⊗ Π) μ)^* (Π ⊗ Π) μ = Π` for `Π = ι₀^* ι₀` at the palette to the same law for the range projection of the image
of `ι₀` and the read product at the cut. -/
theorem paletteCut_special_law {L : Type} {Fa : Alphabet L} (Rp : GeneratedReading paletteDagger Fa)
    (hR : Rp.UnitDetects) {Nw : Word L} (μw : Fa.homSpan (.tensor Nw Nw) Nw) {V : P} (ι₀ : V ⟶ Rp.w Nw) (c : ℂ)
    (h : c • (paletteDagger.adjoint (((paletteDagger.adjoint ι₀ ≫ ι₀) ⊗ₘ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫
        Rp.pointMul μw) ≫ (((paletteDagger.adjoint ι₀ ≫ ι₀) ⊗ₘ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫ Rp.pointMul μw)) =
      paletteDagger.adjoint ι₀ ≫ ι₀) :
    c • ((OCd).adjoint ((((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀) ⊗ₘ
        ((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀)) ≫ (paletteCutReading K passageUnitary N S Rp hR).pointMul μw) ≫
      ((((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀) ⊗ₘ ((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀)) ≫
        (paletteCutReading K passageUnitary N S Rp hR).pointMul μw)) =
      (OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀ :=
  (congrArg (fun X => c • ((OCd).adjoint ((((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀) ⊗ₘ
      ((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀)) ≫ X) ≫ ((((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀) ⊗ₘ
        ((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀)) ≫ X)))
    (paletteCutReading_pointMul K passageUnitary N S Rp hR μw)).trans
    (map_special_law_of_eq _ (paletteOrbitCut_daggerTensor K passageUnitary N S) _ _ _
      (((pOC).map_comp _ _).trans
        (congrArg (· ≫ (pOC).map ι₀) ((paletteOrbitCut_daggerTensor K passageUnitary N S).map_adjoint ι₀))) h)

end SymPlGH.Evaluation.Symmetric
