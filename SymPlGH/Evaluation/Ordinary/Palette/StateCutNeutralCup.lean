module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutCentreFactors
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutCupClosure
public import SymPlGH.Evaluation.Symmetric.SectorNeutralAlgebra
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCutUnits
public import SymPlGH.Evaluation.Ordinary.Palette.StandardCupGradedCoords
public import SymPlGH.Evaluation.Symmetric.OrbitCutGradedCoords

/-!
# Unitary cup coordinates of a neutral sector at the pointed cut category of a structural palette

Lemma 17.19 (the counit is a trace by the unitarity of the coordinates of the cup and the standardness of the
cup at the cut), Lemma 17.16.

Let a reading of the palette with field lines on states carry a neutral sector `ι` whose range projection `Π` absorbs
either factor of the read product into its output and fixes the read unit. At the pointed cut category the read COPY
cup is the read unit followed by the adjoint read product (`stateCupA_read`), the images of those of the palette
(`stateCut_mulReadA`, `stateCut_unitReadA`), so it is graded by the projection of the opened points of the sector
(`laxMap_graded_left_of_eq`, `laxMap_graded_right_of_eq`, `laxMap_unit_fixed_of_eq`, `cup_graded_of_absorb`),
and its coefficients on these points are the cup coordinates `M₀^* e₀` (`sectorNeutral_cup_coord`). When the cup
is standard in the regular fibre over the roster, they are unitary (`stateCut_cupCoord_unitary_of_standard`).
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

/-- **The cup coordinates of a neutral sector at the pointed cut category are unitary** (Lemmas 17.16 and 17.19):
if the COPY cup of the strand is standard in the regular fibre over the roster and the range projection
`Π = ι^* ι` of an isometric neutral sector absorbs either factor of the read product and fixes the read unit, then
for a basis `b` of the fibre orthonormal for the cap the cup coordinates `C = M₀^* e₀` satisfy `C C^* = 1`. -/
theorem stateCut_cupCoord_unitary_of_standard
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (hstd : CupStandard (orbitCutRegularFibre Sel squares (SRK)) (stateCupA P words))
    {A : G.Even T} (ιs : (centralImage J').obj A ⟶ R.w αA) (hι : ιs ≫ paletteDagger.adjoint ιs = 𝟙 _)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj A))
    (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ A (Aᘁ)) (Kf.vectors.conjugate A (b i)) (b j) = if i = j then 1 else 0)
    (m₀ : A ⊗ A ⟶ A) (η₀ : 𝟙_ (G.Even T) ⟶ A)
    (hμ : (ιs ⊗ₘ ιs) ≫ mulReadA P words R ≫ paletteDagger.adjoint ιs =
      Functor.LaxMonoidal.μ (centralImage J') A A ≫ (centralImage J').map m₀)
    (hη : unitReadA P words R ≫ paletteDagger.adjoint ιs =
      Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map η₀)
    (hl : ((paletteDagger.adjoint ιs ≫ ιs) ▷ R.w αA) ≫ mulReadA P words R ≫ (paletteDagger.adjoint ιs ≫ ιs) =
      ((paletteDagger.adjoint ιs ≫ ιs) ⊗ₘ (paletteDagger.adjoint ιs ≫ ιs)) ≫ mulReadA P words R)
    (hr : (R.w αA ◁ (paletteDagger.adjoint ιs ≫ ιs)) ≫ mulReadA P words R ≫ (paletteDagger.adjoint ιs ≫ ιs) =
      ((paletteDagger.adjoint ιs ≫ ιs) ⊗ₘ (paletteDagger.adjoint ιs ≫ ιs)) ≫ mulReadA P words R)
    (hηP : unitReadA P words R ≫ (paletteDagger.adjoint ιs ≫ ιs) = unitReadA P words R) :
    cupCoord (sectorNeutralMulCoord Kf b m₀) (sectorNeutralUnitCoord Kf b η₀) *
      (cupCoord (sectorNeutralMulCoord Kf b m₀) (sectorNeutralUnitCoord Kf b η₀))ᴴ = 1 := by
  have hμc := stateCut_mulReadA P words Ssym Kf passageUnitary N Sel R hR
  have hηc := stateCut_unitReadA P words Ssym Kf passageUnitary N Sel R hR
  have hpp : (paletteOrbitCut Kf passageUnitary N Sel).map (paletteDagger.adjoint ιs ≫ ιs) =
      pointsProj (OCd) (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιs b) :=
    (sectorNeutralPt_proj Kf passageUnitary N Sel ιs b hb).symm
  have hcup := cup_graded_of_absorb (OCd) (mulReadA P words (SRK)) (unitReadA P words (SRK))
    (pointsProj (OCd) (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιs b)) (pointsProj_adjoint _ _)
    (laxMap_unit_fixed_of_eq (F := paletteOrbitCut Kf passageUnitary N Sel) hηP hpp hηc)
    (laxMap_graded_left_of_eq (F := paletteOrbitCut Kf passageUnitary N Sel) hl hpp hμc)
    (laxMap_graded_right_of_eq (F := paletteOrbitCut Kf passageUnitary N Sel) hr hpp hμc)
  have hco := sectorNeutral_cup_coord Kf passageUnitary N Sel ιs b hb (mulReadA P words R) (unitReadA P words R) hι
    m₀ η₀ hμ hη hl (mulReadA P words (SRK)) hμc (unitReadA P words (SRK)) hηc
  have hread : readCup (SRK) (stateCupA P words) =
      unitReadA P words (SRK) ≫ (OCd).adjoint (mulReadA P words (SRK)) :=
    stateCupA_read P words (SRK)
  exact orbitCut_coord_unitary_of_graded Sel squares (SRK) (stateCupA P words) hstd
    (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιs b)
    (stateCutNeutralPt_orth P words Ssym Kf passageUnitary N Sel R hR ιs b hb hι) _ rfl
    ((congrArg (fun x => x ≫ (pointsProj (OCd) (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιs b) ▷
        (SRK).w αA)) hread).trans
      (hcup.trans (congrArg (fun x => x ≫ ((SRK).w αA ◁
        pointsProj (OCd) (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιs b))) hread).symm))
    _ (fun a c => (congrArg (fun x => x ≫ (OCd).adjoint (OpenedPoints.tensorPt
      (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιs b a)
      (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιs b c))) hread).trans
      (hco a c))

end SelCut

end SymPlGH.Evaluation.Ordinary.Palette
