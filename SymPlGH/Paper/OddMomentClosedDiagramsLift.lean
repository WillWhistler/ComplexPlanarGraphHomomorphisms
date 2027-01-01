module

public import SymPlGH.Evaluation.Ordinary.Palette.StateOpeningDatum
public import SymPlGH.Paper.OddMomentClosedDiagrams

/-!
# The third clause of the lemma on the hidden structure, on a lift

On an ordinary sheet with unit diagonal, scale one and finite type, with an odd residue `r₀` below
the period at which a moment does not vanish (`PaletteData`), take the palette with field lines on
states whose runs of lines are all the words of line letters with trivial total translation
(`neutralRuns`). It is the calculus of the problem. Its opening datum (`stateOpening_elim`) gives
code opening data of the lift, opened grades labelled by all the points, symmetry inputs with the
structural pointed palette of the completed second opening, a dagger fibre with unitary passages,
a tensor-contractive C⋆ norm on the opening, and a selected orbit of the completion of its
projections over the invertible labels; for these `ClosedDiagramCharacters` holds
(`problemCalculus_closedDiagramCharacters_of_lift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.NeutralReconstruction
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter lineProbeCharge)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)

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
attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion
attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted
attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11


/-- The runs of lines of the calculus of the problem: the words of line letters whose translations
compose to the identity. -/
abbrev NeutralRun : Type :=
  {w : List (LineLetter L.period) //
    (w.map (lineProbeCharge L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀)).prod = 1}

/-- The word of a run of lines. -/
abbrev neutralRuns : NeutralRun P → List (LineLetter L.period) := Subtype.val

attribute [local instance] openingRule_additive openingRule_linear openingRigid opening_idempotent
  extrasJBraided extrasτ_monoidal extrasJ_additive extrasJ_linear

/-- **The closed diagrams of the calculus of the problem and their characters, on a lift** (the
third clause of the lemma on the hidden structure, with the second at the same datum): on an
ordinary sheet with unit diagonal, scale one, finite type and an odd residue of nonzero moment, the
palette with field lines on states and all runs of lines of trivial total translation has code
opening data of the lift, opened grades labelled by all the points, symmetry inputs with the
structural pointed palette, a dagger fibre with unitary passages, a tensor-contractive C⋆ norm on
its opening and a selected orbit of the completion of its projections over the invertible labels,
for which the closed diagrams form a commutative algebra whose characters separate its elements,
the group of labels acts on the characters with finite orbits, and every number before completion
keeps its value at every character. -/
theorem problemCalculus_closedDiagramCharacters_of_lift :
    ∃ (Kc : @CodeOpeningData (liftAlph L P.hdiag P.frt) (liftTypedFamily L P.hdiag P.scale P.frt)
        (liftFamilyInput P))
      (hG : ∀ A, PassesExtras (Φ := liftTypedFamily L P.hdiag P.scale P.frt) (E := LineExtra P (neutralRuns P))
        (t := lineExtraMat P (neutralRuns P)) ((centralImage Kc.J).obj A))
      (char : letI := (Kc.extensionOfPassing (LineExtra P (neutralRuns P)) (lineExtraMat P (neutralRuns P))
          hG).openedMonoidal₂
        UnitCharacter (Kc.extensionOfPassing (LineExtra P (neutralRuns P)) (lineExtraMat P (neutralRuns P))
          hG).openedDagger₂)
      (G : Kc.OpenedGrades (stateDatum P (neutralRuns P) Kc hG char)) (_ : Function.Surjective G.label)
      (_ : RigidCategory (UnitPalette (stateDatum P (neutralRuns P) Kc hG char)))
      (_ : IsIdempotentComplete (UnitPalette (stateDatum P (neutralRuns P) Kc hG char)))
      (T' : G.paletteGrades.toStructuralGrading.Balanced)
      (monodromy : ∀ X Y : UnitPalette (stateDatum P (neutralRuns P) Kc hG char),
        (β_ X Y).hom ≫ (β_ Y X).hom =
          ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y))
      (Ssym : SymmetryInput G.paletteGrades T' monodromy) (_ : StructuralPointedPalette Ssym)
      (J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ (stateDatum P (neutralRuns P) Kc hG char)))
      (_ : J'.Braided)
      (Kf : DaggerFibre (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
        (paletteDagger₂ (stateDatum P (neutralRuns P) Kc hG char)) (centralImage J') Ssym.fib)
      (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum P (neutralRuns P) Kc hG char)),
        (paletteDagger₂ (stateDatum P (neutralRuns P) Kc hG char)).adjoint (centralPassage J' X Y).hom =
          (centralPassage J' X Y).inv)
      (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) (_ : N.TensorContractive)
      (S : CompletedOrbitSelection (completedProjectionNorm N)
        (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)))),
      ClosedDiagramCharacters (completedProjectionNorm N) S := by
  refine stateOpening_elim P (neutralRuns P) (fun w => w.2) ?_
  intro Kc hG char _ _ _ _ _ G hlab _ _ _ _ T' mono Ssym hSP _ _ _ _ _ J' _ Kf pU _ _ _ _ _ _ _ _ N _ S _ _
  exact ⟨Kc, hG, char, G, hlab, inferInstance, inferInstance, T', mono, Ssym, hSP, J', inferInstance, Kf, pU, N,
    inferInstance, S, closedDiagram_characters (completedProjectionNorm N) S⟩

end SymPlGH.Paper.OddMoment
