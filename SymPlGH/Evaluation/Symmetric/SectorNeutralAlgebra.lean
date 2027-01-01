module

public import SymPlGH.Evaluation.Symmetric.SectorNeutralCut
public import SymPlGH.Evaluation.Symmetric.CentreUnitNorm

/-!
# The cup of a neutral sector at the pointed cut category

See Lemmas 17.16 and 17.19. For a neutral sector `ι` of the palette carrying a product `μ` and a
unit `η` to the images of `m₀` and `η₀`
(`sectorNeutral_specialDaggerFrobeniusMatrix`), the cup `η_c μ_c^*` of the product and unit read through the
comparisons of the functor to the pointed cut category has the coordinates `M₀^* e₀` on the tensor points of the
points of the sector (`sectorNeutral_cup_coord`), with `M₀` and `e₀` the fibre caps of `m₀` and `η₀`. When these
coordinates form a unitary matrix, the unit has its standard norm (`unitNorm_of_cup_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open OpenedPoints (tensorPt)
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v uS vS w

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P] {paletteDagger : MonoidalDagger P}
variable {E : Type uS} [Category.{vS} E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E]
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

variable {Ab : Type w} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal

local notation "OCd" => orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
  S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point

attribute [local instance] openedOrbitCutMonoidal openedOrbitCut_additive openedOrbitCut_linear

set_option quotPrecheck false in
local notation "Φc" => (inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)

/-! ## The coordinates of the cup -/

section Cup

variable {A : E} {V : P} (ι : (centralImage J').obj A ⟶ V) {n : ℕ} (b : Module.Basis (Fin n) ℂ (F.obj A))
  (hb : ∀ i j, fibreCap (F := F) (ε_ A (Aᘁ)) (K.vectors.conjugate A (b i)) (b j) = if i = j then 1 else 0)
  (μ : V ⊗ V ⟶ V) (η : 𝟙_ P ⟶ V)

include hb in
/-- **The cup of the cut product and unit has the coordinates `M₀^* e₀` on the tensor points of the sector**
(Lemma 17.19): for an isometric `ι` carrying `μ` and `η` to the images of `m₀` and `η₀`, with
`Π = ι^* ι` grading `μ`, and `μc`, `ηc` the images of `μ`, `η` through the comparisons of the functor from the palette
to the pointed cut category. -/
theorem sectorNeutral_cup_coord (hι : ι ≫ paletteDagger.adjoint ι = 𝟙 _)
    (m₀ : A ⊗ A ⟶ A) (η₀ : 𝟙_ E ⟶ A)
    (hμ : (ι ⊗ₘ ι) ≫ μ ≫ paletteDagger.adjoint ι =
      Functor.LaxMonoidal.μ (centralImage J') A A ≫ (centralImage J').map m₀)
    (hη : η ≫ paletteDagger.adjoint ι = Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map η₀)
    (hgr : ((paletteDagger.adjoint ι ≫ ι) ▷ V) ≫ μ ≫ (paletteDagger.adjoint ι ≫ ι) =
      ((paletteDagger.adjoint ι ≫ ι) ⊗ₘ (paletteDagger.adjoint ι ≫ ι)) ≫ μ)
    (μc : (paletteOrbitCut K passageUnitary N S).obj V ⊗ (paletteOrbitCut K passageUnitary N S).obj V ⟶
      (paletteOrbitCut K passageUnitary N S).obj V)
    (hμc : μc = Functor.LaxMonoidal.μ (paletteOrbitCut K passageUnitary N S) V V ≫
      (paletteOrbitCut K passageUnitary N S).map μ)
    (ηc : 𝟙_ _ ⟶ (paletteOrbitCut K passageUnitary N S).obj V)
    (hηc : ηc = Functor.LaxMonoidal.ε (paletteOrbitCut K passageUnitary N S) ≫
      (paletteOrbitCut K passageUnitary N S).map η) (a c : Fin n) :
    (ηc ≫ (OCd).adjoint μc) ≫ (OCd).adjoint (tensorPt (sectorNeutralPt K passageUnitary N S ι b a)
        (sectorNeutralPt K passageUnitary N S ι b c)) =
      cupCoord (sectorNeutralMulCoord K b m₀) (sectorNeutralUnitCoord K b η₀) a c • 𝟙 _ := by
  have hμc' : μc = Functor.LaxMonoidal.μ (Φc) V V ≫ (Φc).map μ := hμc
  have hηc' : ηc = Functor.LaxMonoidal.ε (Φc) ≫ (Φc).map η := hηc
  subst hμc' hηc'
  exact neutral_cup_coord (d := OCd) (u := sectorNeutralPt K passageUnitary N S ι b)
    (sectorNeutralPt_orth K passageUnitary N S ι b hb hι) (sectorNeutralPt_proj K passageUnitary N S ι b hb)
    (cut_graded K passageUnitary N S _ μ hgr)
    (fun e a' c' => sectorNeutralPt_mul_coord K passageUnitary N S ι b μ m₀ hμ e a' c')
    (fun e => sectorNeutralPt_unit_coord K passageUnitary N S ι b η η₀ hη e) a c

end Cup

end SymPlGH.Evaluation.Symmetric
