module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCodeLiterals
public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteCut
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreWords

/-!
# The code maps of the palette with field lines on states

At the opened points the passages are literal, so at fixed tags these tracks are deleted (Theorem 17.5,
Lemmas 17.15, 17.16 and 17.27). The code maps of the palette (`stateCodeOps`) are the passage of the
code past every letter and past the code
(the braiding of the code range past the realized words, `stateCodePassage`), the coproduct and the counit of the
code range (`stateCodeCopy`, `stateCodeCounit`); each is the reading of one generator. Their copies and counits at
the opened points of the palette with the extras pass to the pointed cut category of a selected orbit
(`stateCutPoints_copy`, `stateCutPoints_counit`), as their literal passages do (`stateCutPoints_pass`).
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
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs (CodeOps RReal)
open scoped Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "κ" => (Word.letter (none : PLetter L.period))

section Cut

variable {C : Type} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {paletteDagger : MonoidalDagger C}
variable {E : Type} [Category.{0} E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E]
  [RightRigidCategory E] {dE : MonoidalDagger E}
  {J' : E ⥤ Center C} [J'.Braided] {F : E ⥤ ModuleCat.{0} ℂ} [F.LaxBraided]
  (Kf : DaggerFibre dE paletteDagger (centralImage J') F)
  (passageUnitary : ∀ (X : E) (Y : C), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [T : N.TensorContractive]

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
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

variable (R : GeneratedReading paletteDagger (statePalette P words)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

/-- **The opened points in the pointed cut category are copied by the coproduct of the code**, when they are in
the palette. -/
theorem stateCutPoints_copy (h : CopyPassLiteral P words R O) :
    CopyPassLiteral P words (stateCutReading P words Kf passageUnitary N S R hR)
      (stateCutPoints P words Kf passageUnitary N S R hR O) := by
  unfold CopyPassLiteral stateCutReading stateCutPoints
  intro i
  exact R.copy_comp (paletteOrbitCut Kf passageUnitary N S)
    (paletteOrbitCut_daggerTensor Kf passageUnitary N S).map_adjoint
    (paletteOrbitCut_daggerTensor Kf passageUnitary N S).μ_unitary
    (paletteOrbitCut_daggerTensor Kf passageUnitary N S).ε_unitary
    (fun f h => GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_unit_ne_zero S) f h)
    O (stateCodeCopy P words) h i

/-- **The opened points in the pointed cut category are read one by the counit of the code**, when they are in
the palette. -/
theorem stateCutPoints_counit (h : CounitPassLiteral P words R O) :
    CounitPassLiteral P words (stateCutReading P words Kf passageUnitary N S R hR)
      (stateCutPoints P words Kf passageUnitary N S R hR O) := by
  unfold CounitPassLiteral stateCutReading stateCutPoints
  intro i
  exact R.counit_comp (paletteOrbitCut Kf passageUnitary N S)
    (paletteOrbitCut_daggerTensor Kf passageUnitary N S).map_adjoint
    (paletteOrbitCut_daggerTensor Kf passageUnitary N S).μ_unitary
    (paletteOrbitCut_daggerTensor Kf passageUnitary N S).ε_unitary
    (fun f h => GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_unit_ne_zero S) f h)
    O (stateCodeCounit P words) h i

end Cut

end SymPlGH.Evaluation.Ordinary.Palette
