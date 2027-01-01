module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreCut
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentrePoints

/-!
# The points of a neutral sector pass the read crossings of the strand at the pointed cut category

Lemma 17.19,
Lemmas 17.15 and 17.16. The opened points of a sector pass the half-braiding of the sector
in the opening, and so do their images at the pointed cut category followed by a map of the palette that intertwines
the half-braiding with another map (`sectorCutPoints_pass_comp`). So when the inclusion of a neutral sector into the
strand intertwines the half-braiding of the sector with the read crossing of the strand past every letter, the points of
the neutral sector at the cut pass the read crossings of the strand literally (`stateCut_pointsPass`).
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
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open OpenedPoints (tensorPt)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "Gx" => recordGenMapX P words 0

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
attribute [local instance] openedOrbitCutMonoidal openedOrbitCut_additive openedOrbitCut_linear

local notation "OCd" => orbitCutDagger (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
  Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point

variable (R : GeneratedReading paletteDagger (statePalette P words)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

set_option quotPrecheck false in
local notation "SR" => stateCutReading P words Kf passageUnitary N Sel R hR

variable {A : G.Even T}
  (ιN : (centralImage J').obj A ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj A))
  (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ A (Aᘁ)) (Kf.vectors.conjugate A (b i)) (b j) = if i = j then 1 else 0)

include hb in
/-- **The points of the neutral sector at the cut pass the read crossings of the strand literally**
(Lemmas 17.19 and 17.16 and Theorem 13.16) when the inclusion of the sector intertwines the
half-braiding of the sector with the read crossing of
the strand past every letter. -/
theorem stateCut_pointsPass
    (hιpass : ∀ y : PLetter L.period, (ιN ▷ R.w (.letter y)) ≫ ((R.e αA (.letter y)).inv ≫
        R.G (stateLetterCross P words (some CompiledLetter.even) y) ≫ (R.e (.letter y) αA).hom) =
      (centralPassage J' A (R.w (.letter y))).hom ≫ (R.w (.letter y) ◁ ιN)) :
    PointsPass (SR) (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b) := by
  intro y k
  unfold GeneratedReading.PointPasses
  have e : ((SR).e αA (.letter y)).inv ≫ (SR).G (stateLetterCross P words (some CompiledLetter.even) y) ≫
      ((SR).e (.letter y) αA).hom =
      Functor.LaxMonoidal.μ (paletteOrbitCut Kf passageUnitary N Sel) (R.w αA) (R.w (.letter y)) ≫
        (paletteOrbitCut Kf passageUnitary N Sel).map ((R.e αA (.letter y)).inv ≫
          R.G (stateLetterCross P words (some CompiledLetter.even) y) ≫ (R.e (.letter y) αA).hom) ≫
        Functor.OplaxMonoidal.δ (paletteOrbitCut Kf passageUnitary N Sel) (R.w (.letter y)) (R.w αA) := by
    change ((Functor.Monoidal.μIso (paletteOrbitCut Kf passageUnitary N Sel) _ _).hom ≫
        (paletteOrbitCut Kf passageUnitary N Sel).map (R.e αA (.letter y)).inv) ≫
        (paletteOrbitCut Kf passageUnitary N Sel).map (R.G (stateLetterCross P words (some CompiledLetter.even) y)) ≫
        ((paletteOrbitCut Kf passageUnitary N Sel).map (R.e (.letter y) αA).hom ≫
          (Functor.Monoidal.μIso (paletteOrbitCut Kf passageUnitary N Sel) _ _).inv) = _
    simp only [Functor.map_comp, Category.assoc]
    rfl
  exact (congrArg (fun t => (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b k ▷
      (SR).w (.letter y)) ≫ t) e).trans
    (sectorCutPoints_pass_comp Kf passageUnitary N Sel b hb ιN _ (hιpass y) k)

end SelCut

end SymPlGH.Evaluation.Ordinary.Palette
