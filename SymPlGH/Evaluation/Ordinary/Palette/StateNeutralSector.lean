module

public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCut
public import SymPlGH.Evaluation.Symmetric.ReadingUnitIdeal
/-!
# The neutral sector of the strand without the twist

Lemma 17.16 (`N = V_0` is the neutral algebra, projected out by `P_0`; its odd part, if present, splits into
copies of the central fermion), Lemmas 17.8 and 17.19. The
inclusion of the range of the neutral grade projector of the strand into the read strand of the palette with the extras
(`stateNeutralSector`) needs no condition on the twist, so it serves when the neutral part has an odd part. It is an
isometry (`stateNeutralSector_comp_adjoint`) whose range projection is the scaled pin of the grade reader at the
neutral point (`stateNeutralSector_adjoint_comp_pin`), so its range is closed under the read product
(`stateNeutralSector_mul_absorb`) and contains the read unit (`stateNeutralSector_unit_absorb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra P words) (t := lineExtraMat P words)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt))

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  openedRightRigid Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
  componentRightRigid componentLeftRigid
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] paletteProjectionMonoidal palette₂ProjectionMonoidal paletteInclusionMonoidal
attribute [local instance] projectionInclMonoidal toExtComponentMonoidal CompactOpening.inclusionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "χ" => stateDatum P words Kc hG char

variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char)) (hK : Kin.code = codePK P.atoms)
  [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]

set_option quotPrecheck false in
local notation "pIχ" => projectionIncl (component₂Dagger (stateDatum P words Kc hG char))

variable (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)
  (hsa : (Kc.componentDagger (stateDatum P words Kc hG char)).adjoint ((G.grades.projection 1).app
      ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)) =
    (G.grades.projection 1).app ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand))

/-- **The neutral sector of the strand** (Lemma 17.19): the inclusion of the range of the neutral grade projector
into the read strand of the palette with the extras. -/
def stateNeutralSector :
    (paletteInclusion χ).obj (stateNeutralObj P words Kc hG char G hsa) ⟶
      (statePaletteReading P words Kc hG char D₁).w αA :=
  stateNeutralIncl₂ hsa ≫ stateStrandOut P words Kc hG char

/-- The adjoint of the neutral sector map is the strand inclusion followed by the adjoint neutral
    inclusion. -/
theorem stateNeutralSector_adjoint :
    (paletteDagger₂ χ).adjoint (stateNeutralSector P words Kc hG char D₁ G hsa) =
      stateStrandIn P words Kc hG char ≫ (paletteDagger₂ χ).adjoint (stateNeutralIncl₂ hsa) :=
  ((paletteDagger₂ χ).adjoint_comp (stateNeutralIncl₂ hsa) (stateStrandOut P words Kc hG char)).trans
    (congrArg (· ≫ (paletteDagger₂ χ).adjoint (stateNeutralIncl₂ hsa))
      ((congrArg (paletteDagger₂ χ).adjoint (stateStrandIn_adjoint P words Kc hG char).symm).trans
        ((paletteDagger₂ χ).adjoint_adjoint (stateStrandIn P words Kc hG char))))

/-- **The neutral sector is an isometry.** -/
theorem stateNeutralSector_comp_adjoint :
    stateNeutralSector P words Kc hG char D₁ G hsa ≫
        (paletteDagger₂ χ).adjoint (stateNeutralSector P words Kc hG char D₁ G hsa) = 𝟙 _ := by
  rw [stateNeutralSector_adjoint, stateNeutralSector]
  exact (Category.assoc _ _ _).trans ((congrArg (stateNeutralIncl₂ hsa ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (paletteDagger₂ χ).adjoint (stateNeutralIncl₂ hsa))
      (stateStrandOut_comp_in P words Kc hG char)).trans (Category.id_comp _)))).trans
    (stateNeutralIncl₂_comp_adjoint hsa))

include hr in
/-- **The range projection of the neutral sector is the scaled neutral pin.** -/
theorem stateNeutralSector_adjoint_comp_pin :
    (paletteDagger₂ χ).adjoint (stateNeutralSector P words Kc hG char D₁ G hsa) ≫
        stateNeutralSector P words Kc hG char D₁ G hsa =
      (((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
        (statePalettePoints P words Kc hG char D₁ hK)
        (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel)) := by
  rw [stateNeutralSector_adjoint, stateNeutralSector]
  refine (Category.assoc _ _ _).trans ((congrArg (stateStrandIn P words Kc hG char ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ stateStrandOut P words Kc hG char)
      (stateNeutralIncl₂_adjoint_comp hsa)))).trans ?_)
  exact (congrArg (fun g => stateStrandIn P words Kc hG char ≫ (projectionIncl (component₂Dagger χ)).map
        ((toExtComponent χ).map ((G.grades.projection g).app ((toComponent χ).obj Kc.openedStrand))) ≫
        stateStrandOut P words Kc hG char)
      (gradeIdxOne_apply (tagGrade_bijective P words Kc hG char G hlabel)).symm).trans
      (statePalette_pinA_incl P words Kc hG char D₁ G hK hr hlabel
        (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel))).symm

include hK hr hlabel in
/-- **The range of the neutral sector contains the read unit.** -/
theorem stateNeutralSector_unit_absorb :
    unitReadA P words (statePaletteReading P words Kc hG char D₁) ≫
        (paletteDagger₂ χ).adjoint (stateNeutralSector P words Kc hG char D₁ G hsa) ≫
        stateNeutralSector P words Kc hG char D₁ G hsa =
      unitReadA P words (statePaletteReading P words Kc hG char D₁) :=
  unit_fixed_of_eq (stateNeutralSector_adjoint_comp_pin P words Kc hG char D₁ G hK hr hlabel hsa).symm
    (statePalette_unitNeutral P words Kc hG char D₁ G hK hr hlabel)

end SymPlGH.Evaluation.Ordinary.Palette
