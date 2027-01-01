module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutNeutralCup
public import SymPlGH.Evaluation.Symmetric.FermionSectorCupGraded

/-!
# The read COPY cup at the pointed cut category graded by the image of a sector

Lemmas 17.16 and 17.19. Let `ι₀ : V → A` be a map of the palette into the read strand
whose range projection `Π₀ = ι₀^* ι₀` absorbs either factor of the read product into its output and fixes the read
unit. At the pointed cut category the read product and unit are the images of those of the palette
(`stateCut_mulReadA`, `stateCut_unitReadA`), so the range projection `Π` of the image of `ι₀` absorbs either factor of
the read product (`stateCut_sector_graded_left`, `stateCut_sector_graded_right`), fixes the read unit
(`stateCut_sector_unit_absorb`), and grades the read COPY cup (`stateCut_cupA_graded_of_sector`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

section SelCut

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (Ssym : SymmetryInput G T monodromy)

variable {Pc : Type} [Category.{0} Pc] [Preadditive Pc] [Linear ℂ Pc] [MonoidalCategory Pc]
  [MonoidalPreadditive Pc] [MonoidalLinear ℂ Pc] {paletteDagger : MonoidalDagger Pc}
  {J' : G.Even T ⥤ Center Pc} [J'.Braided] {dE : MonoidalDagger (G.Even T)}
  (Kf : DaggerFibre dE paletteDagger (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.Even T) (Y : Pc), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

variable {Ab : Type} [Group Ab] (Sel : CompletedOrbitSelection (completedProjectionNorm N) Ab)

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

variable (R : GeneratedReading paletteDagger (statePalette P words)) (hR : R.UnitDetects)

set_option quotPrecheck false in
local notation "OCd" => orbitCutDagger (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
  Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point

set_option quotPrecheck false in
local notation "SRK" => stateCutReading P words Kf passageUnitary N Sel R hR

set_option quotPrecheck false in
local notation "pOC" => paletteOrbitCut Kf passageUnitary N Sel

variable {V : Pc} (ι₀ : V ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))
  (hl : ((paletteDagger.adjoint ι₀ ≫ ι₀) ▷ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) ≫
      mulReadA P words R ≫ (paletteDagger.adjoint ι₀ ≫ ι₀) =
    ((paletteDagger.adjoint ι₀ ≫ ι₀) ⊗ₘ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫ mulReadA P words R)
  (hr : (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ◁ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫
      mulReadA P words R ≫ (paletteDagger.adjoint ι₀ ≫ ι₀) =
    ((paletteDagger.adjoint ι₀ ≫ ι₀) ⊗ₘ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫ mulReadA P words R)
  (hη : unitReadA P words R ≫ paletteDagger.adjoint ι₀ ≫ ι₀ = unitReadA P words R)

include hl in
/-- **The image of a sector absorbing the first factor of the read product does so at the cut.** -/
theorem stateCut_sector_graded_left :
    (((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀) ▷ (SRK).w αA) ≫ mulReadA P words (SRK) ≫
        ((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀) =
      (((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀) ⊗ₘ ((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀)) ≫
        mulReadA P words (SRK) :=
  laxMap_graded_left_of_eq (F := pOC) hl
    (map_rangeProj (pOC) (paletteOrbitCut_daggerTensor Kf passageUnitary N Sel) ι₀)
    (stateCut_mulReadA P words Ssym Kf passageUnitary N Sel R hR)

include hr in
/-- **The image of a sector absorbing the second factor of the read product does so at the cut.** -/
theorem stateCut_sector_graded_right :
    ((SRK).w αA ◁ ((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀)) ≫ mulReadA P words (SRK) ≫
        ((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀) =
      (((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀) ⊗ₘ ((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀)) ≫
        mulReadA P words (SRK) :=
  laxMap_graded_right_of_eq (F := pOC) hr
    (map_rangeProj (pOC) (paletteOrbitCut_daggerTensor Kf passageUnitary N Sel) ι₀)
    (stateCut_mulReadA P words Ssym Kf passageUnitary N Sel R hR)

include hη in
/-- **The image of a sector fixing the read unit fixes it at the cut.** -/
theorem stateCut_sector_unit_absorb :
    unitReadA P words (SRK) ≫ (OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀ = unitReadA P words (SRK) :=
  laxMap_unit_fixed_of_eq (F := pOC) hη
    (map_rangeProj (pOC) (paletteOrbitCut_daggerTensor Kf passageUnitary N Sel) ι₀)
    (stateCut_unitReadA P words Ssym Kf passageUnitary N Sel R hR)

include hl hr hη in
/-- **The read COPY cup at the cut is graded by the range projection of the image of a sector** absorbing either
factor of the read product and fixing the read unit (Guards step 103; Lemma 17.16). -/
theorem stateCut_cupA_graded_of_sector :
    readCup (SRK) (stateCupA P words) ≫ (((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀) ▷ (SRK).w αA) =
      readCup (SRK) (stateCupA P words) ≫ ((SRK).w αA ◁ ((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀)) := by
  have hread : readCup (SRK) (stateCupA P words) =
      unitReadA P words (SRK) ≫ (OCd).adjoint (mulReadA P words (SRK)) :=
    stateCupA_read P words (SRK)
  have hadj : (OCd).adjoint ((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀) =
      (OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀ :=
    ((OCd).adjoint_comp _ _).trans (congrArg ((OCd).adjoint ((pOC).map ι₀) ≫ ·) ((OCd).adjoint_adjoint _))
  have hcup := cup_graded_of_absorb (OCd) (mulReadA P words (SRK)) (unitReadA P words (SRK))
    ((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀) hadj
    (stateCut_sector_unit_absorb P words Ssym Kf passageUnitary N Sel R hR ι₀ hη)
    (stateCut_sector_graded_left P words Ssym Kf passageUnitary N Sel R hR ι₀ hl)
    (stateCut_sector_graded_right P words Ssym Kf passageUnitary N Sel R hR ι₀ hr)
  exact (congrArg (fun x => x ≫ (((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀) ▷ (SRK).w αA)) hread).trans
    (hcup.trans (congrArg (fun x => x ≫ ((SRK).w αA ◁ ((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀))) hread).symm)

end SelCut

end SymPlGH.Evaluation.Ordinary.Palette
