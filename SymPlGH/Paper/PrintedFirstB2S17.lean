module

public import SymPlGH.Paper.OddMomentHiddenPrintedLift

/-!
# Lemma 17.16 as printed, on a lift

On an ordinary sheet with unit diagonal, scale one and finite type, with an odd residue below the
period at which a moment does not vanish, the palette with field lines on states and all runs of
lines of trivial total translation is the calculus of the problem. For one choice of the opening
data, the three clauses of the lemma on the hidden structure hold together
(`lemma_17_16_printed`): (a) the coordinates of the wires of grade zero (a faithful fibre that reads
adjoints as adjoints, with unitary tensorators and the unit read as the standard one); (b) the
structural pointed palette `𝒮⁺`; (c) the hidden structure of the enlarged calculus over the invertible
wires of that `𝒮⁺`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.PrintedFirstB2

open SymPlGH.Evaluation.Ordinary.Palette SymPlGH.Paper.OddMoment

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


attribute [local instance] openingRule_additive openingRule_linear openingRigid opening_idempotent
  extrasJBraided extrasτ_monoidal extrasJ_additive extrasJ_linear

attribute [local instance] IdempotentCompletion.includeMonoidal

set_option maxHeartbeats 2000000 in
/-- **Lemma 17.16 (the hidden structure)**, as printed, on an ordinary sheet with unit diagonal,
scale one, finite type and an odd residue of nonzero moment, with a numbering adjoined (the palette
with field lines on states and all runs of lines of trivial total translation). There are code
opening data of the lift, opened grades labelled by all the points and symmetry inputs `S` such that:
(a) the scalar calculus of the wires of grade zero has coordinates: the fibre of `S` is faithful,
reads adjoints as conjugate transposes, has unitary tensorators and reads the unit as the standard
one; (b) the calculus `𝒮⁺` obtained by adjoining these coordinates is the structural pointed palette
of `S` (its scalar simple wires are invertible, the grade map is onto with the neutral kernel, there
are finitely many invertible labels, at most twice the grades, and every wire is finitely resolved
by them); (c) for a dagger fibre of the central functor with the extras with unitary passages and a
tensor-contractive C⋆ norm on its opening, the enlarged calculus, its algebra of closed diagrams, the
calculus `𝒮⁺` carried into it by the functor of openings and the calculus of the problem carried
into it by its inclusion satisfy the third clause as printed (`HiddenStructurePrinted`): a
commutative algebra with an adjoint and a character nonnegative on squares, (HS2), (HS3), finite
orbits, and the values of closed diagrams of class maps. -/
theorem lemma_17_16_printed_core :
    ∃ (Kc : @CodeOpeningData (liftAlph L P.hdiag P.frt) (liftTypedFamily L P.hdiag P.scale P.frt)
        (liftFamilyInput P))
      (hG : ∀ A, PassesExtras (Φ := liftTypedFamily L P.hdiag P.scale P.frt) (E := LineExtra P (neutralRuns P))
        (t := lineExtraMat P (neutralRuns P)) ((centralImage Kc.J).obj A))
      (char : letI := (Kc.extensionOfPassing (LineExtra P (neutralRuns P)) (lineExtraMat P (neutralRuns P))
          hG).openedMonoidal₂
        UnitCharacter (Kc.extensionOfPassing (LineExtra P (neutralRuns P)) (lineExtraMat P (neutralRuns P))
          hG).openedDagger₂)
      (G : Kc.OpenedGrades (stateDatum P (neutralRuns P) Kc hG char)) (_ : Function.Surjective G.label)
      (hZ : ZeroGradePasses (stateDatum P (neutralRuns P) Kc hG char) G)
      (_ : RigidCategory (UnitPalette (stateDatum P (neutralRuns P) Kc hG char)))
      (_ : IsIdempotentComplete (UnitPalette (stateDatum P (neutralRuns P) Kc hG char)))
      (T' : G.paletteGrades.toStructuralGrading.Balanced)
      (monodromy : ∀ X Y : UnitPalette (stateDatum P (neutralRuns P) Kc hG char),
        (β_ X Y).hom ≫ (β_ Y X).hom =
          ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y))
      (Ssym : SymmetryInput G.paletteGrades T' monodromy)
      (Kf : DaggerFibre (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
        (paletteDagger₂ (stateDatum P (neutralRuns P) Kc hG char)) (centralImage (extrasJ G T' hZ)) Ssym.fib)
      (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum P (neutralRuns P) Kc hG char)),
        (paletteDagger₂ (stateDatum P (neutralRuns P) Kc hG char)).adjoint (centralPassage (extrasJ G T' hZ) X Y).hom =
          (centralPassage (extrasJ G T' hZ) X Y).inv)
      (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) (_ : N.TensorContractive),
      -- (a)
      (Ssym.fib.Faithful ∧
        (∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
          physicalMapRead Ssym.fib (Ssym.basis Y) (Ssym.basis X)
            ((G.paletteGrades.evenDagger T' paletteDagger).adjoint f) =
          (physicalMapRead Ssym.fib (Ssym.basis X) (Ssym.basis Y) f)ᴴ) ∧
        (∀ X Y, (tensoratorMatrix Ssym.fib Ssym.basis X Y)ᴴ * tensoratorMatrix Ssym.fib Ssym.basis X Y = 1) ∧
        (∀ v : Ssym.fib.obj (𝟙_ (G.paletteGrades.Even T')),
          (Functor.OplaxMonoidal.η Ssym.fib v : ℂ) =
            star ((Ssym.basis (𝟙_ _)).equivFun (Functor.LaxMonoidal.ε Ssym.fib (1 : ℂ))) ⬝ᵥ
              (Ssym.basis (𝟙_ _)).equivFun v)) ∧
      -- (b)
      StructuralPointedPalette Ssym ∧
      -- (c)
      HiddenStructurePrinted (daggerMonoidalOpened Kf passageUnitary) N
        (IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
          (centralImage (extrasJ G T' hZ)) (paletteInclusion (stateDatum P (neutralRuns P) Kc hG char))
          (extrasτ G T' hZ) Ssym.fib))
        (inclusion (centralImage (extrasJ G T' hZ)) Ssym.fib ⋙
          toKaroubi (Opened (centralImage (extrasJ G T' hZ)) Ssym.fib))
        (paletteInclusion (stateDatum P (neutralRuns P) Kc hG char)) := by
  refine stateOpening_elim_extras P (neutralRuns P) (fun w => w.2) ?_
  intro Kc hG char _ _ _ _ _ G hlab hZ _ _ _ T' mono Ssym hSP _ hfaith _ hAdj hTen hUnit Kf pU _ _ _ _ _ _ N _ S
    squares _
  let := mapOpenedMonoidal (paletteInclusion (stateDatum P (neutralRuns P) Kc hG char))
    (G.paletteGrades.evenCenter T') (extrasJ G T' hZ) Ssym.fib (extrasτ G T' hZ)
    (extras_passage G T' hZ)
  let := IdempotentCompletion.liftFunctorMonoidal (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
    (centralImage (extrasJ G T' hZ)) (paletteInclusion (stateDatum P (neutralRuns P) Kc hG char))
    (extrasτ G T' hZ) Ssym.fib)
  let := karoubi_lift_additive (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
    (centralImage (extrasJ G T' hZ)) (paletteInclusion (stateDatum P (neutralRuns P) Kc hG char))
    (extrasτ G T' hZ) Ssym.fib)
  let := karoubi_lift_linear (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
    (centralImage (extrasJ G T' hZ)) (paletteInclusion (stateDatum P (neutralRuns P) Kc hG char))
    (extrasτ G T' hZ) Ssym.fib)
  let := toKaroubi_linear (C := Opened (centralImage (extrasJ G T' hZ)) Ssym.fib)
  exact ⟨Kc, hG, char, G, hlab, hZ, inferInstance, inferInstance, T', mono, Ssym, Kf, pU, N,
    inferInstance, ⟨hfaith, hAdj, hTen, hUnit⟩, hSP, hiddenStructurePrinted _ N S _ _ _
      (Fibres.range_unit_scalarSimple (Kc.componentDagger (stateDatum P (neutralRuns P) Kc hG char))
        (component_unit_scalarSimple (stateDatum P (neutralRuns P) Kc hG char))) squares⟩

end SymPlGH.Paper.PrintedFirstB2
