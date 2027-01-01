module

public import SymPlGH.Paper.Section17HiddenStructureUnitary
public import SymPlGH.Paper.Section17HiddenStructurePassage
public import SymPlGH.Paper.Section17HiddenStructureLabels
public import SymPlGH.Paper.OddMomentClosedDiagramsLift
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralFermionFrame
public import SymPlGH.Evaluation.Ordinary.Palette.StrandCupCurl
public import SymPlGH.Util.KernelGoals

/-!
# Lemma 17.16(b), (HS1)–(HS3) and (c) on a lift

On an ordinary sheet with unit diagonal, scale one and finite type, with an odd residue of nonzero moment
(`PaletteData`), take the palette with field lines on states and all runs of lines of trivial total translation, the
calculus of the problem. Its opening datum (`stateOpening_elim`) gives symmetry inputs `Ssym` with the structural
pointed palette, whose completed second opening `S⁺ = Karoubi (Opened (centralImage J) Ssym.fib)` is the result of
adjoining the even coordinates to the structural calculus, and the completion `𝔈 = (completedProjectionNorm N).Completed`
with a selected orbit `S`, the result of adjoining them to the calculus of the problem. At this datum
(`hiddenStructure_of_lift`):

* (b) `S⁺` has closed diagrams that are numbers, its simple wires are the invertible ones, and their isomorphism types
  form a finite abelian group mapping onto the grading group with kernel trivial or the unit and one odd wire
  (`SimpleWiresClause`);
* (HS1) the wires of grade zero of `S⁺` are sums of unit wires and copies of the odd wire, orthogonal sums for
  self-adjoint projections (`GradeZeroClause`);
* (HS2) the passage from `S⁺` to `𝔈` is a functor that respects composition, identities, sums, scalars and
  juxtaposition (an additive, linear, monoidal functor `Φ`), so that every equation between maps of `S⁺` holds for
  their images, and it carries the invertible labels of `S⁺` to the labels of the orbit; every simple wire of `S⁺` is
  carried to a wire isomorphic to a label;
* (HS3) the maps of the images of the simple wires and the automorphisms `α_Y` (`HS3Clause`, from
  `hiddenStructure_HS3`);
* (c) the closed diagrams of `𝔈` and their characters (`ClosedDiagramCharacters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric SymPlGH.NeutralReconstruction
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (η)
open scoped Matrix

/-! ## The clauses, for symmetry inputs -/

section Clauses

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]
  [IsIdempotentComplete C]
variable {Γ : Type w} [CommGroup Γ] [Fintype Γ] {D : GradeProjectors C Γ}
  {T : D.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y)}
variable (S : SymmetryInput D T monodromy)

attribute [local instance] hsOpenedMonoidal hsOpenedPreadditive hsOpenedLinear hsOpenedLeftRigid hsOpenedBraided
  hsKaroubiMonoidal hsKaroubiLinear hsKaroubiPreadditive hsKaroubiMonoidalLinear hsKaroubiLeftRigid
  hsKaroubiBraided

/-- **Lemma 17.16(b)**, as a proposition: the closed diagrams of `S⁺` are numbers; its simple wires are its invertible
wires; their isomorphism types form a finite abelian group, which the total grade maps onto the grading group with
kernel trivial or the unit and one odd wire of grade zero. -/
def SimpleWiresClause : Prop :=
  ScalarSimple (𝟙_ (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib))) ∧
    (∀ X : Karoubi (Opened (centralImage (D.evenCenter T)) S.fib),
      ScalarSimple X ↔ Nonempty (TensorInverse X)) ∧
    (∀ a b : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)), a * b = b * a) ∧
    Finite (InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib))) ∧
    Function.Surjective ((hsGrading S).labelGrade (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib)) ∧
    (hsGrading S).NeutralKernel (hsBalanced S) (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib)

theorem simpleWiresClause_of (hS : StructuralPointedPalette S) : SimpleWiresClause S :=
  hiddenStructure_simpleWires S hS

/-- **Lemma 17.16 (HS1)**, as a proposition, for the adjoint of the opening given by unitary coordinates of the
fibre: a wire of grade zero of `S⁺` is the direct sum of unit wires and of copies of the neutral fermion `ŏ` (the
simple wire of grade zero of sign `-1`), which is unique; for a self-adjoint projection the sum is orthogonal. -/
def GradeZeroClause (d : MonoidalDagger C) (hF : S.fib.Faithful)
    (adjoint : ∀ {X Y : D.Even T} (f : X ⟶ Y),
      physicalMapRead S.fib (S.basis Y) (S.basis X) ((D.evenDagger T d).adjoint f) =
        (physicalMapRead S.fib (S.basis X) (S.basis Y) f)ᴴ)
    (tensor : ∀ X Y, (tensoratorMatrix S.fib S.basis X Y)ᴴ * tensoratorMatrix S.fib S.basis X Y = 1)
    (unitFibre : ∀ v : S.fib.obj (𝟙_ (D.Even T)), (η S.fib v : ℂ) =
      star ((S.basis (𝟙_ (D.Even T))).equivFun (ε S.fib (1 : ℂ))) ⬝ᵥ (S.basis (𝟙_ (D.Even T))).equivFun v) :
    Prop :=
  haveI := hF
  (∀ W : Karoubi (Opened (centralImage (D.evenCenter T)) S.fib), (hsGrading S).homogeneous W 1 →
      ∃ (n : ℕ) (E : FiniteDecomposition
          (fun a : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)) => a.obj) W n),
        ∀ i, E.label i = 1 ∨
          (hsGrading S).NeutralFermion (hsBalanced S) (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib)
            (E.label i)) ∧
    (∀ f g : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)),
      (hsGrading S).NeutralFermion (hsBalanced S) (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib) f →
      (hsGrading S).NeutralFermion (hsBalanced S) (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib) g →
      f = g) ∧
    (∀ W : DaggerKaroubi (hsDagger S d adjoint tensor unitFibre), (hsGrading S).homogeneous W.obj 1 →
      ∃ (n : ℕ) (E : FiniteDecomposition
          (fun Y : {Y : DaggerKaroubi (hsDagger S d adjoint tensor unitFibre) // ScalarSimple Y} => Y.val) W n),
        (∀ j, E.out j = (DaggerKaroubi.dagger (hsDagger S d adjoint tensor unitFibre)).adjoint (E.into j)) ∧
        ∀ j, ∃ a : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)),
          Nonempty ((E.label j).val.obj ≅ a.obj) ∧
          (a = 1 ∨ (hsGrading S).NeutralFermion (hsBalanced S)
            (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib) a))

theorem gradeZeroClause_of (hS : StructuralPointedPalette S) (d : MonoidalDagger C) (hF : S.fib.Faithful)
    (adjoint : ∀ {X Y : D.Even T} (f : X ⟶ Y),
      physicalMapRead S.fib (S.basis Y) (S.basis X) ((D.evenDagger T d).adjoint f) =
        (physicalMapRead S.fib (S.basis X) (S.basis Y) f)ᴴ)
    (tensor : ∀ X Y, (tensoratorMatrix S.fib S.basis X Y)ᴴ * tensoratorMatrix S.fib S.basis X Y = 1)
    (unitFibre : ∀ v : S.fib.obj (𝟙_ (D.Even T)), (η S.fib v : ℂ) =
      star ((S.basis (𝟙_ (D.Even T))).equivFun (ε S.fib (1 : ℂ))) ⬝ᵥ (S.basis (𝟙_ (D.Even T))).equivFun v)
    (sourceRows : ∀ X : C, d.toComplexDagger.RowState X) (finite : SymPlGH.HasFinDimHom (D.Even T))
    (unit : ScalarSimple (𝟙_ C))
    (sq : ∀ X, D.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (unitaryBraiding : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (sourceBounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, d.toComplexDagger.SquareBound f r) :
    GradeZeroClause S d hF adjoint tensor unitFibre :=
  haveI := hF
  hiddenStructure_HS1 S d adjoint tensor unitFibre sourceRows finite unit sq unitaryBraiding sourceBounds hS

end Clauses

section Labels

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} (N : CStarNorm d) [T : N.TensorContractive]

local instance hsLiftCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
local instance hsLiftCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
local instance hsLiftCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
local instance hsLiftAlgebra : CommCStarAlgebra (End (𝟙_ N.Completed)) := completedUnitAlgebra N

/-- **Lemma 17.16 (HS3)**, as a proposition, for a completed opening with a selected orbit: every map of a wire
isomorphic to a label `Y` is `ϑ ⊗ 1_Y` for exactly one closed diagram `ϑ`, and `1_Y ⊗ ϑ = α_Y(ϑ) ⊗ 1_Y` for star
automorphisms `α_Y` of the closed diagrams that depend on the isomorphism type of `Y` alone and form a homomorphism
of the group of labels. -/
def HS3Clause {A : Type w} [Group A] (S : CompletedOrbitSelection N A) : Prop :=
  ∃ α : A → (End (𝟙_ N.Completed) ≃⋆ₐ[ℂ] End (𝟙_ N.Completed)),
    (∀ (a : A) (W : N.Completed), Nonempty (W ≅ S.labels.obj a) → ∀ f : W ⟶ W,
      ∃! θ : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed, f = leftUnitEnd W θ) ∧
    (∀ (a : A) (W : N.Completed), Nonempty (W ≅ S.labels.obj a) → ∀ θ : End (𝟙_ N.Completed),
      rightUnitEnd W θ.asHom = leftUnitEnd W (α a θ).asHom) ∧
    (∀ a b : A, Nonempty (S.labels.obj a ≅ S.labels.obj b) → α a = α b) ∧
    α 1 = StarAlgEquiv.refl ℂ _ ∧
    (∀ (a b : A) (θ : End (𝟙_ N.Completed)), α (a * b) θ = α a (α b θ))

theorem hs3Clause_of {A : Type w} [Group A] (S : CompletedOrbitSelection N A) : HS3Clause N S :=
  hiddenStructure_HS3 N S

open scoped ComplexOrder in
/-- **Lemma 17.16(c), the characters**, as a proposition: every character is nonnegative on the squares `a* a` of
the maps `a` from the empty string, and the group of labels acts on the characters by `χ ↦ χ ∘ α_Y`: the action of
`Y⁻¹` is the composite with `α_Y`. -/
def CharacterClause {A : Type w} [Group A] (S : CompletedOrbitSelection N A) : Prop :=
  (∀ {X : N.Completed} (a : 𝟙_ N.Completed ⟶ X) (x : completedUnitSpectrum N),
    0 ≤ x (End.of (a ≫ N.dagger.adjoint a))) ∧
  letI := completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso
  ∀ (g : A) (x : completedUnitSpectrum N) (z : End (𝟙_ N.Completed)),
    (g⁻¹ • x) z = x (hiddenAutomorphism N S g z)

open scoped ComplexOrder in
theorem characterClause_of {A : Type w} [Group A] (S : CompletedOrbitSelection N A)
    (squares : ∀ {X Y : N.Completed} (f : X ⟶ Y), ∃ g : X ⟶ X, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g) :
    CharacterClause N S := by
  refine ⟨fun {X} a x => ?_, fun g x z => ?_⟩
  · obtain ⟨g, hg⟩ := squares a
    rw [hg]
    have e : End.of (g ≫ N.dagger.adjoint g) = star (End.of g) * End.of g := by
      change End.of (g ≫ N.dagger.adjoint g) = End.of (g ≫ (star (End.of g)).asHom)
      rfl
    rw [e, map_mul, map_star]
    exact star_mul_self_nonneg _
  · have inv : (hiddenAutomorphism N S g⁻¹).symm z = hiddenAutomorphism N S g z := by
      rw [StarAlgEquiv.symm_apply_eq, ← hiddenAutomorphism_mul, inv_mul_cancel, hiddenAutomorphism_one]
      rfl
    rw [← inv]
    rfl

end Labels

/-! ## At the datum of the lift -/

open SymPlGH.Evaluation.Ordinary.Palette
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric.CodeOpeningData
open SymPlGH.Tensor.Opening SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter lineProbeCharge)
open scoped Kronecker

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
attribute [local instance] SymmetryInput.braided SymmetryInput.additive SymmetryInput.linear

set_option maxHeartbeats 4000000 in
/-- **Lemma 17.16 at the datum of the lift**: on an ordinary sheet with unit diagonal, scale one, finite type and an
odd residue of nonzero moment, the calculus of the problem has an opening datum (code opening data, opened grades
labelled by all the points, symmetry inputs `Ssym` with the structural pointed palette and unitary coordinates of a
faithful fibre, a dagger fibre with unitary passages, a monoidal comparison `τ` of central functors preserving the
sector passages, under which the comparison of the openings preserves the adjoints, a tensor-contractive C⋆ norm on
the opening and a selected orbit of the completion `𝔈` of its projections over the invertible labels, whose labels
are the images of the invertible labels of `S⁺ = Karoubi (Opened (centralImage J) Ssym.fib)`) at which:

* (b) holds for `S⁺` (`SimpleWiresClause`), with unitary isomorphisms between simple self-adjoint ranges
  (`UnitaryClause`, first part);
* (HS1) holds for `S⁺` (`GradeZeroClause`), the orthogonal summands unitarily isomorphic to the self-adjoint
  representatives of the unit and of `ŏ` (`UnitaryClause`, second part);
* (HS2) the passage from `S⁺` to `𝔈` respects every operation (`HS2Clause`);
* (HS3) holds for the labels of the orbit in `𝔈` (`HS3Clause`);
* (c) the closed diagrams of `𝔈` form a commutative algebra with an adjoint whose characters separate it, are
  nonnegative on the squares, and are permuted by the group of labels by `χ ↦ χ ∘ α_Y` with finite orbits, and a
  closed diagram that is a number keeps its value (`ClosedDiagramCharacters`, `CharacterClause`). -/
theorem hiddenStructure_of_lift :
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
      (fin : ∀ X Y : Kc.Component (stateDatum P (neutralRuns P) Kc hG char), FiniteDimensional ℂ (X ⟶ Y))
      (T' : G.paletteGrades.toStructuralGrading.Balanced)
      (monodromy : ∀ X Y : UnitPalette (stateDatum P (neutralRuns P) Kc hG char),
        (β_ X Y).hom ≫ (β_ Y X).hom =
          ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y))
      (Ssym : SymmetryInput G.paletteGrades T' monodromy) (hSP : StructuralPointedPalette Ssym)
      (sq : ∀ X : UnitPalette (stateDatum P (neutralRuns P) Kc hG char), G.paletteGrades.Homogeneous X 1 →
        T'.twist.app X ≫ T'.twist.app X = 𝟙 X)
      (hF : Ssym.fib.Faithful)
      (fibreAdjoint : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
          physicalMapRead Ssym.fib (Ssym.basis Y) (Ssym.basis X)
            ((G.paletteGrades.evenDagger T' paletteDagger).adjoint f) =
          (physicalMapRead Ssym.fib (Ssym.basis X) (Ssym.basis Y) f)ᴴ)
      (fibreTensor : ∀ X Y,
          (tensoratorMatrix Ssym.fib Ssym.basis X Y)ᴴ * tensoratorMatrix Ssym.fib Ssym.basis X Y = 1)
      (fibreUnit : ∀ v : Ssym.fib.obj (𝟙_ (G.paletteGrades.Even T')),
          (Functor.OplaxMonoidal.η Ssym.fib v : ℂ) =
            star ((Ssym.basis (𝟙_ _)).equivFun (Functor.LaxMonoidal.ε Ssym.fib (1 : ℂ))) ⬝ᵥ
              (Ssym.basis (𝟙_ _)).equivFun v)
      (J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ (stateDatum P (neutralRuns P) Kc hG char)))
      (_ : J'.Braided)
      (dE : MonoidalDagger (G.paletteGrades.Even T'))
      (Kf : DaggerFibre dE (paletteDagger₂ (stateDatum P (neutralRuns P) Kc hG char)) (centralImage J') Ssym.fib)
      (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum P (neutralRuns P) Kc hG char)),
        (paletteDagger₂ (stateDatum P (neutralRuns P) Kc hG char)).adjoint (centralPassage J' X Y).hom =
          (centralPassage J' X Y).inv)
      (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙
          paletteInclusion (stateDatum P (neutralRuns P) Kc hG char))
      (_ : NatTrans.IsMonoidal τ.hom)
      (_ : Fact (PreservesSectorPassage (K := paletteInclusion (stateDatum P (neutralRuns P) Kc hG char))
        (J := G.paletteGrades.evenCenter T') (J' := J') τ))
      (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) (_ : N.TensorContractive)
      (S : CompletedOrbitSelection (completedProjectionNorm N)
        (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)))),
      (∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
        ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
          (centralImage J') (paletteInclusion (stateDatum P (neutralRuns P) Kc hG char)) τ Ssym.fib)).obj x.obj)) ∧
      SimpleWiresClause Ssym ∧
      GradeZeroClause Ssym paletteDagger hF fibreAdjoint fibreTensor fibreUnit ∧
      UnitaryClause Ssym paletteDagger fibreAdjoint fibreTensor fibreUnit
        (fun P' => Decision.Spaces.Fibres.rangeRowState P' (componentRows _ P'.obj.X))
        (palette_full_finiteDimensional _ fin (G.paletteGrades.evenProperty T'))
        (Decision.Spaces.Fibres.range_unit_scalarSimple (Kc.componentDagger _) (component_unit_scalarSimple _))
        sq (palette_braiding_unitary _) (fun f => Decision.Spaces.Fibres.range_squareBound (componentRows _) fin f) ∧
      HS2ClauseAt Ssym paletteDagger fibreAdjoint fibreTensor fibreUnit (palette_braiding_unitary _)
        (paletteInclusion (stateDatum P (neutralRuns P) Kc hG char)) τ Kf passageUnitary N S
        (fun P' => Decision.Spaces.Fibres.rangeRowState P' (componentRows _ P'.obj.X))
        (palette_full_finiteDimensional _ fin (G.paletteGrades.evenProperty T'))
        (Decision.Spaces.Fibres.range_unit_scalarSimple (Kc.componentDagger _) (component_unit_scalarSimple _))
        (fun f => Decision.Spaces.Fibres.range_squareBound (componentRows _) fin f) sq ∧
      HS3Clause (completedProjectionNorm N) S ∧
      ClosedDiagramCharacters (completedProjectionNorm N) S ∧
      CharacterClause (completedProjectionNorm N) S := by
  refine stateOpening_elim P (neutralRuns P) (fun w => w.2) ?_
  intro Kc hG char _ _ _ _ _ G hlab hZ iR iI fin T' mono Ssym hSP sq hF fA fT fU J' iJ Kf pU τ hτ hJ hτu hA hU hT
    hKf N iN S squares hL
  haveI hpass : Fact (PreservesSectorPassage (K := paletteInclusion (stateDatum P (neutralRuns P) Kc hG char))
      (J := G.paletteGrades.evenCenter T') (J' := J') τ) :=
    ⟨stateCut_extrasPassage P (neutralRuns P) Kc hG char G τ hZ hJ⟩
  have e : Kf = daggerFibreOfUnitaryCoordinates (G.paletteGrades.evenDagger T' paletteDagger)
      (paletteDagger₂ (stateDatum P (neutralRuns P) Kc hG char)) (centralImage J') Ssym.fib Ssym.basis fA fT fU
      hA hU hT := hKf
  have hH := fun {X Y : Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib} (f : X ⟶ Y) =>
    structuralMap_map_adjoint Ssym paletteDagger Ssym.basis fA fT fU (palette_braiding_unitary _)
      (paletteInclusion _) τ hA hU hT (paletteInclusion_daggerTensor _) hτu pU f
  rw [← e] at hH
  refine ⟨Kc, hG, char, G, hlab, iR, iI, fin, T', mono, Ssym, hSP, sq, hF, fA, fT, fU, J', iJ,
    paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'), Kf, pU, τ, hτ, hpass, N, iN, S, ?_,
    simpleWiresClause_of Ssym hSP, ?_, ?_, ?_,
    hs3Clause_of (completedProjectionNorm N) S, closedDiagram_characters (completedProjectionNorm N) S,
    characterClause_of (completedProjectionNorm N) S squares⟩
  · kernel_exact_at_goal hL
  · exact gradeZeroClause_of Ssym hSP paletteDagger hF fA fT fU
      (fun P' => Decision.Spaces.Fibres.rangeRowState P' (componentRows _ P'.obj.X))
      (palette_full_finiteDimensional _ fin (G.paletteGrades.evenProperty T'))
      (Decision.Spaces.Fibres.range_unit_scalarSimple (Kc.componentDagger _) (component_unit_scalarSimple _))
      sq (palette_braiding_unitary _) (fun f => Decision.Spaces.Fibres.range_squareBound (componentRows _) fin f)
  · exact hiddenStructure_HS1_unitary Ssym paletteDagger fA fT fU
      (fun P' => Decision.Spaces.Fibres.rangeRowState P' (componentRows _ P'.obj.X))
      (palette_full_finiteDimensional _ fin (G.paletteGrades.evenProperty T'))
      (Decision.Spaces.Fibres.range_unit_scalarSimple (Kc.componentDagger _) (component_unit_scalarSimple _))
      sq (palette_braiding_unitary _) (fun f => Decision.Spaces.Fibres.range_squareBound (componentRows _) fin f) hSP
  · refine ⟨paletteInclusion_daggerTensor _, hH, hiddenStructure_HS2 Ssym paletteDagger fA fT fU
      (palette_braiding_unitary _) (paletteInclusion _) τ Kf pU N (paletteInclusion_daggerTensor _) hH S
      (fun P' => Decision.Spaces.Fibres.rangeRowState P' (componentRows _ P'.obj.X))
      (palette_full_finiteDimensional _ fin (G.paletteGrades.evenProperty T'))
      (Decision.Spaces.Fibres.range_unit_scalarSimple (Kc.componentDagger _) (component_unit_scalarSimple _))
      (fun f => Decision.Spaces.Fibres.range_squareBound (componentRows _) fin f) sq hSP ?_⟩
    kernel_exact_at_goal hL

end SymPlGH.Paper.OddMoment
