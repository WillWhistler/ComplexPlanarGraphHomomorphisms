module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutPinLaws
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutTags
public import SymPlGH.Paper.Section17GradingCut
public import SymPlGH.Evaluation.Ordinary.Palette.StateXAddPass

/-!
# Lemma 17.15(a) at the pointed cut category of a selected orbit

For a reading of the palette with field lines on states whose scaled pins of the grade reader are a scaled coisometry
for the product of the strand (`CoisometryFamily`, the relation of Lemma 17.15(a)), the grade factors at the pointed
cut category of a selected orbit (`stateCutGradeOf`, the images of the scaled pins) are a scaled coisometry for the
product of the strand read there (`stateCut_coisometry`), and in the coordinates of the regular fibre over the roster
(`orbitRosterPointed`), when the grade factor of `a` joins a roster label `l` only to `σ l`, every vector in the range
of the grade factor of `a + b` between `l` and `l'` is a combination of the products `μ(π_a ξ ⊗ π_b ζ)` of point
vectors joined at `σ l` (`stateCut_fibre_coisometry_span`): the product of the parts of grades `a` and `b` is onto
the part of grade `a + b` at the one intermediate face label `σ l`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.Palette
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open Matrix

universe u v

/-! ## At the pointed cut category of a selected orbit -/

section SelCut

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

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

variable (R : GeneratedReading paletteDagger (statePalette P words)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)
  [∀ X Y : OrbitCut (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj Sel.labels.inverse
    Sel.labels.unitIso Sel.labels.tensorIso Sel.point, FiniteDimensional ℂ (X ⟶ Y)]

/-- **Lemma 17.15(a) at the pointed cut category of a selected orbit**: when the scaled pins are a scaled
coisometry for the product of the strand in the palette, the grade factors at the cut are one for the product of the
strand read at the cut. -/
theorem stateCut_coisometry (c k : ℂ) {mulIdx : Fin D → Fin D → Fin D}
    (hco : CoisometryFamily P words R (fun t => c • statePinA P words R O t) k mulIdx) :
    CoisometryFamily P words (stateCutReading P words Kf passageUnitary N Sel R hR)
      (stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c) k mulIdx := by
  unfold stateCutReading
  exact comp_coisometry P words R (paletteOrbitCut Kf passageUnitary N Sel)
    (paletteOrbitCut_daggerTensor Kf passageUnitary N Sel).map_adjoint
    (paletteOrbitCut_daggerTensor Kf passageUnitary N Sel).μ_unitary
    (paletteOrbitCut_daggerTensor Kf passageUnitary N Sel).ε_unitary
    (fun f h => GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_unit_ne_zero Sel) f h) O c k hco

omit [∀ X Y : OrbitCut (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj Sel.labels.inverse
    Sel.labels.unitIso Sel.labels.tensorIso Sel.point, FiniteDimensional ℂ (X ⟶ Y)] in
/-- **Lemma 17.15(a) at the pointed cut category for the scaled pins read there**: when the scaled pins are a scaled
coisometry for the product of the strand in the palette, the scaled pins of the reading at the cut are one for the
product of the strand read at the cut. -/
theorem stateCut_pins_coisometry
    (hFD : ∀ X Y : OrbitCut (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj Sel.labels.inverse
      Sel.labels.unitIso Sel.labels.tensorIso Sel.point, FiniteDimensional ℂ (X ⟶ Y))
    (c k : ℂ) {mulIdx : Fin D → Fin D → Fin D}
    (hco : CoisometryFamily P words R (fun t => c • statePinA P words R O t) k mulIdx) :
    CoisometryFamily P words (stateCutReading P words Kf passageUnitary N Sel R hR)
      (fun t => c • statePinA P words (stateCutReading P words Kf passageUnitary N Sel R hR)
        (stateCutPoints P words Kf passageUnitary N Sel R hR O) t) k mulIdx := by
  haveI := hFD
  exact Eq.mp (congrArg
    (fun x => CoisometryFamily P words (stateCutReading P words Kf passageUnitary N Sel R hR) x k mulIdx)
    (funext (stateCut_gradeOf_eq P words Ssym Kf passageUnitary N Sel R hR O c)))
    (stateCut_coisometry P words Ssym Kf passageUnitary N Sel R hR O c k hco)

variable (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
    ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
      g ≫ (completedProjectionNorm N).dagger.adjoint g)

/-- **Lemma 17.15(a) in the coordinates over the roster at the cut, at one intermediate face label**: when the grade
factor of `a` joins a roster label `l` only to `σ l`, every vector in the range of the grade factor of `a + b` between
`l` and `l'` is a combination of the products `μ(π_a ξ ⊗ π_b ζ)` of point vectors `ξ` between `l` and `σ l` and `ζ`
between `σ l` and `l'`. -/
theorem stateCut_fibre_coisometry_span (c k : ℂ) {mulIdx : Fin D → Fin D → Fin D}
    (hco : CoisometryFamily P words R (fun t => c • statePinA P words R O t) k mulIdx) (a b : Fin D)
    {σ : OrbitRoster Sel → OrbitRoster Sel}
    (hσ : (orbitRosterPointed Sel squares).LabelSupport
      (stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c a) σ) (l l' : OrbitRoster Sel)
    (v : ((stateCutReading P words Kf passageUnitary N Sel R hR).regularFibre (orbitRosterPointed Sel squares)).Idx
      (Word.letter (some CompiledLetter.even : PLetter L.period)) l l' → ℂ) :
    ∃ cf : ((stateCutReading P words Kf passageUnitary N Sel R hR).regularFibre (orbitRosterPointed Sel squares)).Idx
        (Word.letter (some CompiledLetter.even : PLetter L.period)) l (σ l) ×
      ((stateCutReading P words Kf passageUnitary N Sel R hR).regularFibre (orbitRosterPointed Sel squares)).Idx
        (Word.letter (some CompiledLetter.even : PLetter L.period)) (σ l) l' → ℂ,
      (stateCutReading P words Kf passageUnitary N Sel R hR).fibreMor (orbitRosterPointed Sel squares)
          (stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c (mulIdx a b)) l l' *ᵥ v =
        ∑ x, cf x • ((stateCutReading P words Kf passageUnitary N Sel R hR).fibreMor (orbitRosterPointed Sel squares)
          (((stateCutReading P words Kf passageUnitary N Sel R hR).e _ _).hom ≫
            mulReadA P words (stateCutReading P words Kf passageUnitary N Sel R hR)) l l' *ᵥ
          ((stateCutReading P words Kf passageUnitary N Sel R hR).fibreJ (orbitRosterPointed Sel squares) _ _ l l' *ᵥ
            relTensorVec (σ l) ((stateCutReading P words Kf passageUnitary N Sel R hR).fibreMor
                (orbitRosterPointed Sel squares) (stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c a)
                  l (σ l) *ᵥ Pi.single x.1 1)
              ((stateCutReading P words Kf passageUnitary N Sel R hR).fibreMor (orbitRosterPointed Sel squares)
                (stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c b) (σ l) l' *ᵥ Pi.single x.2 1))) := by
  unfold stateCutReading
  exact comp_fibre_coisometry_span P words R (paletteOrbitCut Kf passageUnitary N Sel)
    (paletteOrbitCut_daggerTensor Kf passageUnitary N Sel).map_adjoint
    (paletteOrbitCut_daggerTensor Kf passageUnitary N Sel).μ_unitary
    (paletteOrbitCut_daggerTensor Kf passageUnitary N Sel).ε_unitary
    (fun f h => GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_unit_ne_zero Sel) f h)
    (orbitRosterPointed Sel squares) O c k hco a b hσ l l' v

end SelCut

end SymPlGH.Paper.Section17
