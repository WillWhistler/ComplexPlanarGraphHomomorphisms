module

public import SymPlGH.Paper.PrintedFirstB2S17
public import SymPlGH.Paper.Section17HiddenStructureLift
public import SymPlGH.Paper.Section17SignedCoordinates

/-!
# Lemma 17.16 (the hidden structure) in full

On an ordinary sheet with unit diagonal, scale one, finite type and an odd residue below the period at which a moment
does not vanish, with a numbering adjoined (the palette with field lines on states and all runs of lines of trivial
total translation, the calculus of the problem), there are code opening data, opened grades labelled by all the points
and symmetry inputs `Ssym` at which every clause of Lemma 17.16 holds (`lemma_17_16_printed_full`):

* (a) the scalar calculus of the wires of grade zero has signed coordinates: a unitary super fibre of `G.Neutral`
  with the inherited passages and adjoint, which carries cups to the standard ones up to a unitary
  (`UnitarySuperFibre`, `Section17Signed.exists_neutral_unitarySuperFibre`); on its even part the fibre of `Ssym` is
  faithful, reads adjoints as conjugate transposes, has unitary tensorators and reads the unit as the standard one;
* (b) the calculus `𝒮⁺` obtained by adjoining these coordinates to the structural calculus is the structural pointed
  palette of `Ssym`; its closed diagrams are numbers, its simple wires are exactly its invertible wires, and their
  isomorphism types form a finite abelian group that the total grade maps onto the grading group, with kernel trivial
  or the unit and one odd wire `ŏ` of grade zero (`SimpleWiresClause`);
* (HS1) in `𝒮⁺` a wire of grade zero is the sum of unit wires and of copies of `ŏ`, which is unique, and for a
  self-adjoint projection on a wire of grade zero the sum is orthogonal (`GradeZeroClause`, at the coordinates of (a));
* (c) with (HS2), (HS3), the finite orbits and the values of closed diagrams of class maps, the enlarged calculus `𝔈`
  and its algebra of closed diagrams (`HiddenStructurePrinted`).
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
attribute [local instance] SymmetryInput.braided SymmetryInput.additive SymmetryInput.linear

section Words

variable {W : Type} (words : W → List (LineLetter L.period))
  (hneutral : ∀ w, ((words w).map (lineProbeCharge L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀)).prod = 1)

include hneutral in
set_option maxHeartbeats 4000000 in
/-- **Lemma 17.16 (the hidden structure)**, every clause as printed, for the palette with field lines on states and the
runs `words` of lines of trivial total translation: (a) the coordinates of the wires of grade zero, (b) the
structural pointed palette `𝒮⁺` with its simple wires, the finite abelian group of their isomorphism types mapping
onto the grading group with kernel trivial or the unit and one odd wire, (HS1) the wires of grade zero of `𝒮⁺` as
(orthogonal) sums of unit wires and copies of `ŏ`, and (c) with (HS2) and (HS3). -/
theorem lemma_17_16_full_words :
    ∃ (Kc : @CodeOpeningData (liftAlph L P.hdiag P.frt) (liftTypedFamily L P.hdiag P.scale P.frt)
        (liftFamilyInput P))
      (hG : ∀ A, PassesExtras (Φ := liftTypedFamily L P.hdiag P.scale P.frt) (E := LineExtra P words)
        (t := lineExtraMat P words) ((centralImage Kc.J).obj A))
      (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words)
          hG).openedMonoidal₂
        UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words)
          hG).openedDagger₂)
      (G : Kc.OpenedGrades (stateDatum P words Kc hG char)) (_ : Function.Surjective G.label)
      (hZ : ZeroGradePasses (stateDatum P words Kc hG char) G)
      (_ : RigidCategory (UnitPalette (stateDatum P words Kc hG char)))
      (_ : IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char)))
      (T' : G.paletteGrades.toStructuralGrading.Balanced)
      (monodromy : ∀ X Y : UnitPalette (stateDatum P words Kc hG char),
        (β_ X Y).hom ≫ (β_ Y X).hom =
          ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y))
      (Ssym : SymmetryInput G.paletteGrades T' monodromy)
      (Kf : DaggerFibre (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
        (paletteDagger₂ (stateDatum P words Kc hG char)) (centralImage (extrasJ G T' hZ)) Ssym.fib)
      (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum P words Kc hG char)),
        (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (centralPassage (extrasJ G T' hZ) X Y).hom =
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
      -- (a), signed coordinates of the whole scalar calculus of grade zero, with the cups read as the standard
      -- ones up to a unitary
      (letI := G.paletteGrades.neutralSymmetric T';
        Nonempty (UnitarySuperFibre G.paletteGrades.Neutral
          (SymPlGH.Paper.Section17Signed.neutralDagger G.paletteGrades paletteDagger))) ∧
      -- (b)
      StructuralPointedPalette Ssym ∧
      SimpleWiresClause Ssym ∧
      -- (HS1)
      (∀ (hF : Ssym.fib.Faithful)
        (fibreAdjoint : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
          physicalMapRead Ssym.fib (Ssym.basis Y) (Ssym.basis X)
            ((G.paletteGrades.evenDagger T' paletteDagger).adjoint f) =
          (physicalMapRead Ssym.fib (Ssym.basis X) (Ssym.basis Y) f)ᴴ)
        (fibreTensor : ∀ X Y,
          (tensoratorMatrix Ssym.fib Ssym.basis X Y)ᴴ * tensoratorMatrix Ssym.fib Ssym.basis X Y = 1)
        (fibreUnit : ∀ v : Ssym.fib.obj (𝟙_ (G.paletteGrades.Even T')),
          (Functor.OplaxMonoidal.η Ssym.fib v : ℂ) =
            star ((Ssym.basis (𝟙_ _)).equivFun (Functor.LaxMonoidal.ε Ssym.fib (1 : ℂ))) ⬝ᵥ
              (Ssym.basis (𝟙_ _)).equivFun v),
        GradeZeroClause Ssym paletteDagger hF fibreAdjoint fibreTensor fibreUnit) ∧
      -- (c)
      HiddenStructurePrinted (daggerMonoidalOpened Kf passageUnitary) N
        (IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
          (centralImage (extrasJ G T' hZ)) (paletteInclusion (stateDatum P words Kc hG char))
          (extrasτ G T' hZ) Ssym.fib))
        (inclusion (centralImage (extrasJ G T' hZ)) Ssym.fib ⋙
          toKaroubi (Opened (centralImage (extrasJ G T' hZ)) Ssym.fib))
        (paletteInclusion (stateDatum P words Kc hG char)) := by
  refine stateOpening_elim_extras P words hneutral ?_
  intro Kc hG char _ _ _ _ _ G hlab hZ _ _ fin T' mono Ssym hSP sq hfaith _ hAdj hTen hUnit Kf pU _ _ _ _ _ _ N _ S
    squares _
  let := mapOpenedMonoidal (paletteInclusion (stateDatum P words Kc hG char))
    (G.paletteGrades.evenCenter T') (extrasJ G T' hZ) Ssym.fib (extrasτ G T' hZ)
    (extras_passage G T' hZ)
  let := IdempotentCompletion.liftFunctorMonoidal (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
    (centralImage (extrasJ G T' hZ)) (paletteInclusion (stateDatum P words Kc hG char))
    (extrasτ G T' hZ) Ssym.fib)
  let := karoubi_lift_additive (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
    (centralImage (extrasJ G T' hZ)) (paletteInclusion (stateDatum P words Kc hG char))
    (extrasτ G T' hZ) Ssym.fib)
  let := karoubi_lift_linear (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
    (centralImage (extrasJ G T' hZ)) (paletteInclusion (stateDatum P words Kc hG char))
    (extrasτ G T' hZ) Ssym.fib)
  let := toKaroubi_linear (C := Opened (centralImage (extrasJ G T' hZ)) Ssym.fib)
  refine ⟨Kc, hG, char, G, hlab, hZ, inferInstance, inferInstance, T', mono, Ssym, Kf, pU, N,
    inferInstance, ⟨hfaith, hAdj, hTen, hUnit⟩, ?_, hSP, simpleWiresClause_of Ssym hSP,
    fun hF fA fT fU => gradeZeroClause_of Ssym hSP paletteDagger hF fA fT fU
      (fun P' => Decision.Spaces.Fibres.rangeRowState P' (componentRows _ P'.obj.X))
      (palette_full_finiteDimensional _ fin (G.paletteGrades.evenProperty T'))
      (Decision.Spaces.Fibres.range_unit_scalarSimple (Kc.componentDagger _) (component_unit_scalarSimple _))
      sq (palette_braiding_unitary _) (fun f => Decision.Spaces.Fibres.range_squareBound (componentRows _) fin f),
    hiddenStructurePrinted _ N S _ _ _
      (Fibres.range_unit_scalarSimple (Kc.componentDagger (stateDatum P words Kc hG char))
        (component_unit_scalarSimple (stateDatum P words Kc hG char))) squares⟩
  obtain ⟨V0, gen⟩ := SymPlGH.Paper.Section17Signed.palette_exists_neutral_simpleRetracts
    (stateDatum P words Kc hG char) G
  exact SymPlGH.Paper.Section17Signed.exists_neutral_unitarySuperFibre G.paletteGrades T' paletteDagger
    (palette_braiding_unitary _)
    (fun P' => Decision.Spaces.Fibres.rangeRowState P' (componentRows _ P'.obj.X))
    (palette_full_finiteDimensional _ fin G.paletteGrades.neutralProperty)
    (Decision.Spaces.Fibres.range_unit_scalarSimple (Kc.componentDagger _) (component_unit_scalarSimple _))
    V0 gen

end Words

set_option maxHeartbeats 4000000 in
/-- **Lemma 17.16 (the hidden structure)**, every clause as printed, on an ordinary sheet with unit diagonal, scale
one, finite type and an odd residue of nonzero moment, with a numbering adjoined (the palette with field lines on
states and all runs of lines of trivial total translation). There are code opening data of the lift, opened grades
labelled by all the points and symmetry inputs `Ssym` such that: (a) the fibre of `Ssym` is faithful, reads adjoints
as conjugate transposes, has unitary tensorators and reads the unit as the standard one; (b) the calculus `𝒮⁺` is the
structural pointed palette of `Ssym`, its closed diagrams are numbers, its simple wires are its invertible wires, and
their isomorphism types form a finite abelian group mapping onto the grading group with kernel trivial or the unit and
one odd wire of grade zero; (HS1) a wire of grade zero of `𝒮⁺`, or the range of a self-adjoint projection on one, is
the (orthogonal) sum of unit wires and of copies of the unique neutral fermion `ŏ`; (c) for a dagger fibre of the
central functor with the extras with unitary passages and a tensor-contractive C⋆ norm on its opening, the enlarged
calculus satisfies the third clause as printed, with (HS2) and (HS3). -/
theorem lemma_17_16_printed_full :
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
      -- (a), signed coordinates of the whole scalar calculus of grade zero, with the cups read as the standard
      -- ones up to a unitary
      (letI := G.paletteGrades.neutralSymmetric T';
        Nonempty (UnitarySuperFibre G.paletteGrades.Neutral
          (SymPlGH.Paper.Section17Signed.neutralDagger G.paletteGrades paletteDagger))) ∧
      -- (b)
      StructuralPointedPalette Ssym ∧
      SimpleWiresClause Ssym ∧
      -- (HS1)
      (∀ (hF : Ssym.fib.Faithful)
        (fibreAdjoint : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
          physicalMapRead Ssym.fib (Ssym.basis Y) (Ssym.basis X)
            ((G.paletteGrades.evenDagger T' paletteDagger).adjoint f) =
          (physicalMapRead Ssym.fib (Ssym.basis X) (Ssym.basis Y) f)ᴴ)
        (fibreTensor : ∀ X Y,
          (tensoratorMatrix Ssym.fib Ssym.basis X Y)ᴴ * tensoratorMatrix Ssym.fib Ssym.basis X Y = 1)
        (fibreUnit : ∀ v : Ssym.fib.obj (𝟙_ (G.paletteGrades.Even T')),
          (Functor.OplaxMonoidal.η Ssym.fib v : ℂ) =
            star ((Ssym.basis (𝟙_ _)).equivFun (Functor.LaxMonoidal.ε Ssym.fib (1 : ℂ))) ⬝ᵥ
              (Ssym.basis (𝟙_ _)).equivFun v),
        GradeZeroClause Ssym paletteDagger hF fibreAdjoint fibreTensor fibreUnit) ∧
      -- (c)
      HiddenStructurePrinted (daggerMonoidalOpened Kf passageUnitary) N
        (IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
          (centralImage (extrasJ G T' hZ)) (paletteInclusion (stateDatum P (neutralRuns P) Kc hG char))
          (extrasτ G T' hZ) Ssym.fib))
        (inclusion (centralImage (extrasJ G T' hZ)) Ssym.fib ⋙
          toKaroubi (Opened (centralImage (extrasJ G T' hZ)) Ssym.fib))
        (paletteInclusion (stateDatum P (neutralRuns P) Kc hG char)) :=
  lemma_17_16_full_words P (neutralRuns P) (fun w => w.2)

end SymPlGH.Paper.PrintedFirstB2
