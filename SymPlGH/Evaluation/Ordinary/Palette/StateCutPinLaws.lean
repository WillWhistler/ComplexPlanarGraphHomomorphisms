module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreCut
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutPin
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutGradeTags

/-!
# The scaled pins at the pointed cut category of a structural palette

Theorems 17.1 and 17.23 and Lemmas 17.15, 17.16 and 17.19. At the pointed cut category of a selected
orbit the pins of the grade reader are the images of the pins in
the palette (`stateCut_pinA`, `stateCut_gradeOf_eq`); so the scaled pins at the cut grade the read product, are
orthogonal self-adjoint idempotents adding up to the identity and absorb the read unit when they do so in the palette
(`stateCut_pins_gradedMulR`, `stateCut_pins_comp`, `stateCut_pins_adj`, `stateCut_pins_total`,
`stateCut_pins_unitNeutral`), and the projection onto the points of a neutral sector at the cut is the scaled pin
of its grade (`stateCut_neutralPt_proj`).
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
  [hFD : ∀ X Y : OrbitCut (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj Sel.labels.inverse
    Sel.labels.unitIso Sel.labels.tensorIso Sel.point, FiniteDimensional ℂ (X ⟶ Y)]

set_option hygiene false in
local notation "SR" => stateCutReading P words Kf passageUnitary N Sel R hR
set_option hygiene false in
local notation "SO" => stateCutPoints P words Kf passageUnitary N Sel R hR O
set_option hygiene false in
local notation "Φc" => paletteOrbitCut Kf passageUnitary N Sel

/-- **The pin of the grade reader at the cut is the image of the pin in the palette.** -/
theorem stateCut_pinA (t : Fin D) : statePinA P words (SR) (SO) t = (Φc).map (statePinA P words R O t) :=
  (Category.assoc _ _ _).trans (stateCut_pinned_pin P words Kf passageUnitary N Sel R hR O t)

/-- **The grade factors at the cut are the scaled pins at the cut.** -/
theorem stateCut_gradeOf_eq (c : ℂ) (t : Fin D) :
    stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c t = c • statePinA P words (SR) (SO) t :=
  (Functor.map_smul (Φc) c (statePinA P words R O t)).trans
    (congrArg (c • ·) (stateCut_pinA P words Ssym Kf passageUnitary N Sel R hR O t).symm)

/-- **The scaled pins at the cut grade the read product** when they grade it in the palette. -/
theorem stateCut_pins_gradedMulR (c : ℂ) {mulIdx : Fin D → Fin D → Fin D}
    (hmul : GradedMulR P words R (fun t => c • statePinA P words R O t) mulIdx) :
    GradedMulR P words (SR) (fun t => c • statePinA P words (SR) (SO) t) mulIdx :=
  Eq.mp (congrArg (fun x => GradedMulR P words (SR) x mulIdx)
      (funext (stateCut_gradeOf_eq P words Ssym Kf passageUnitary N Sel R hR O c)))
    (stateCut_gradedMulR_of_pins P words Ssym Kf passageUnitary N Sel R hR O c hmul)

/-- **The scaled pin of a point at the cut absorbs the read unit** when it does in the palette. -/
theorem stateCut_pins_unitNeutral (c : ℂ) {t₀ : Fin D}
    (hunit : unitReadA P words R ≫ (c • statePinA P words R O t₀) = unitReadA P words R) :
    unitReadA P words (SR) ≫ (c • statePinA P words (SR) (SO) t₀) = unitReadA P words (SR) :=
  Eq.mp (congrArg (fun x => unitReadA P words (SR) ≫ x = unitReadA P words (SR))
      (stateCut_gradeOf_eq P words Ssym Kf passageUnitary N Sel R hR O c t₀))
    (stateCut_unitNeutral_of_pin P words Ssym Kf passageUnitary N Sel R hR O c hunit)

/-- **The scaled pins at the cut are orthogonal idempotents** when they are in the palette. -/
theorem stateCut_pins_comp (c : ℂ)
    (hcomp : ∀ g g', (c • statePinA P words R O g) ≫ (c • statePinA P words R O g') =
      if g = g' then c • statePinA P words R O g else 0) (g g' : Fin D) :
    (c • statePinA P words (SR) (SO) g) ≫ (c • statePinA P words (SR) (SO) g') =
      if g = g' then c • statePinA P words (SR) (SO) g else 0 :=
  (congrArg₂ (· ≫ ·) (stateCut_gradeOf_eq P words Ssym Kf passageUnitary N Sel R hR O c g)
      (stateCut_gradeOf_eq P words Ssym Kf passageUnitary N Sel R hR O c g')).symm.trans
    ((((Φc).map_comp _ _).symm.trans (congrArg (Φc).map (hcomp g g'))).trans
      ((apply_ite (Φc).map (g = g') _ _).trans
        (ite_congr rfl (fun _ => stateCut_gradeOf_eq P words Ssym Kf passageUnitary N Sel R hR O c g)
          (fun _ => Functor.map_zero _ _ _))))

/-- **The scaled pins at the cut add up to the identity** when they do in the palette. -/
theorem stateCut_pins_total (c : ℂ) (htot : ∑ g, c • statePinA P words R O g = 𝟙 _) :
    ∑ g, c • statePinA P words (SR) (SO) g = 𝟙 _ :=
  (Finset.sum_congr rfl fun g _ => (stateCut_gradeOf_eq P words Ssym Kf passageUnitary N Sel R hR O c g).symm).trans
    (((Φc).map_sum _ _).symm.trans ((congrArg (Φc).map htot).trans ((Φc).map_id _)))

/-- **The scaled pins at the cut are self-adjoint** when they are in the palette. -/
theorem stateCut_pins_adj (c : ℂ)
    (hadj : ∀ g, paletteDagger.adjoint (c • statePinA P words R O g) = c • statePinA P words R O g) (g : Fin D) :
    (OCd).adjoint (c • statePinA P words (SR) (SO) g) = c • statePinA P words (SR) (SO) g :=
  (congrArg (OCd).adjoint (stateCut_gradeOf_eq P words Ssym Kf passageUnitary N Sel R hR O c g).symm).trans
    (((paletteOrbitCut_daggerTensor Kf passageUnitary N Sel).map_adjoint _).symm.trans
      ((congrArg (Φc).map (hadj g)).trans (stateCut_gradeOf_eq P words Ssym Kf passageUnitary N Sel R hR O c g)))

variable {A : G.Even T}
  (ιN : (centralImage J').obj A ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj A))
  (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ A (Aᘁ)) (Kf.vectors.conjugate A (b i)) (b j) = if i = j then 1 else 0)

include hb in
/-- **The projection onto the points of a neutral sector at the cut is the scaled pin of its point** when the
projection onto the sector is the scaled pin in the palette. -/
theorem stateCut_neutralPt_proj {s₀ : ℂ} {t₀ : Fin D}
    (hpinP : paletteDagger.adjoint ιN ≫ ιN = s₀ • statePinA P words R O t₀) :
    pointsProj (OCd) (stateCutNeutralPt P words Ssym Kf passageUnitary N Sel R hR ιN b) =
      s₀ • statePinA P words (SR) (SO) t₀ :=
  (sectorNeutralPt_proj Kf passageUnitary N Sel ιN b hb).trans
    ((congrArg (Φc).map hpinP).trans (stateCut_gradeOf_eq P words Ssym Kf passageUnitary N Sel R hR O s₀ t₀))

end SelCut

end SymPlGH.Evaluation.Ordinary.Palette
