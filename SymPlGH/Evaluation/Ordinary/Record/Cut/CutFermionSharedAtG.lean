module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperTypes
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerPins
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionPinsFull
public import SymPlGH.Util.InlineProofs
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Util.SharedProofsInline

/-!
# The shared data of the records assembly at the fermionic cut: the statement over any palette

See Lemmas 17.27 and 17.16. The statement of the shared data of the
records assembly at every braided cut fermion over a neutral fermion label, over any palette datum
(`CutFermionSharedG`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.ComplexDagger
open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames
open SymPlGH.NeutralReconstruction
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette stateCutReading statePaletteReading
  statePaletteReading_unitDetects statePalettePoints stateNeutralι stateNeutralEven stateNeutralObj
  stateNeutralEvenMul stateNeutralEvenUnit stateDatum tagGrade tagGrade_bijective LineExtra lineExtraMat
  LineCodePasses liftFamilyInput stateCutPoints gradeIdxMul gradeIdxOne)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

with_shared_proofs_inline
/-- The type of `FermionCutShared` over a palette datum, as a family over its reading. -/
abbrev FermionCutSharedSig {q₁ : ℕ} {K₁ : Type} [Field K₁] {ι₁ : K₁ →+* ℂ} {M₁ : Matrix (Fin q₁) (Fin q₁) K₁}
    {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι₁ (M₁ x y)} (Pg : SymPlGH.Evaluation.Ordinary.Palette.PaletteData L)
    {W : Type} (wg : W → List (SymPlGH.Evaluation.Ordinary.TypedRecord.LineLetter L.period)) : Type 2 :=
  ∀ {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q] [MonoidalPreadditive Q]
    [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
    (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette Pg wg))
    [fin : ∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] {J₀ : Type} [Fintype J₀]
    [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
    {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
    (_ : FermionMove Pl fo ε) {D : ℕ} [hD : NeZero D]
    (_ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter L.period))) D)
    {Pr : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter L.period))} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
    {Vo : Fin m' → (fo ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo (Palette.mulReadA Pg wg R)
      (Palette.unitReadA Pg wg R) M eu) {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ}
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n) (_ : (hP.coordAlgebra eqv s laws hn).EvenBlocks)
    {Dk : ℕ} (_ : ℂ) {mulIdx : Fin D → Fin D → Fin D} {t₀ : Fin D} {c : ℂ}
    (_ : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε), Type 1


with_shared_proofs_inline
/-- The tail of `CutFermionSharedG` over a reading: super points, their passages, graded blocks and the shared data. -/
def FermionCutSharedTail {q₁ : ℕ} {K₁ : Type} [Field K₁] {ι₁ : K₁ →+* ℂ} {M₁ : Matrix (Fin q₁) (Fin q₁) K₁}
    {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι₁ (M₁ x y)} {Pg : SymPlGH.Evaluation.Ordinary.Palette.PaletteData L}
    {W : Type} {wg : W → List (SymPlGH.Evaluation.Ordinary.TypedRecord.LineLetter L.period)}
    (Concl : FermionCutSharedSig Pg wg)
    {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q] [MonoidalPreadditive Q]
    [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
    (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette Pg wg))
    [fin : ∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] {J₀ : Type} [Fintype J₀]
    [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
    {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
    (Mv : FermionMove Pl fo ε) {D : ℕ} [hD : NeZero D]
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter L.period))) D)
    (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (Pr : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))
    (s cg : ℂ) (mulIdx : Fin D → Fin D → Fin D) (t₀ : Fin D) (c : ℂ) : Prop :=
  ∀ (m m' : ℕ)
    (U : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))
    (V : Fin m' → (fo ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))
    (M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ) (e : Fin m ⊕ Fin m' → ℂ),
  ∀ (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr U V (Palette.mulReadA Pg wg R)
      (Palette.unitReadA Pg wg R) M e),
  ∀ (hpU : Palette.PointsPass R U)
    (hpV : ∀ (b : PLetter L.period) (j : Fin m'), R.OddPointPasses Bf.toHalfBraiding
      (V j) (R.G (Palette.stateLetterCross Pg wg (some CompiledLetter.even) b))),
  ∀ (n : ℕ) (eqv : Fin m ⊕ Fin m' ≃ Fin n),
  ∀ (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1)
    (hn : star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n),
  ∀ (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) (Dk : ℕ) (_ : ∀ l, Zb.k l = Dk),
  Nonempty (Concl R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c))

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
attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] Palette.paletteOrbitCut_additive Palette.paletteOrbitCut_linear
attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11
attribute [local instance] extrasJBraided extrasτ_monoidal

/-- The cardinality of a finite type with an element is nonzero, at a given `Fintype` structure. -/
theorem neZero_card_of_elem {α : Type*} (inst : Fintype α) (a : α) : NeZero (@Fintype.card α inst) :=
  ⟨@Fintype.card_ne_zero α inst ⟨a⟩⟩

section Cut

variable {q₁ : ℕ} {K₁ : Type} [Field K₁] {ι₁ : K₁ →+* ℂ} {M₁ : Matrix (Fin q₁) (Fin q₁) K₁}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι₁ (M₁ x y)} (Pg : SymPlGH.Evaluation.Ordinary.Palette.PaletteData L)
  {W : Type} (wg : W → List (SymPlGH.Evaluation.Ordinary.TypedRecord.LineLetter L.period))
variable {C : Type} {cC : Category.{0} C} {pC : Preadditive C} {lC : Linear ℂ C} {mC : MonoidalCategory C}
  {mpC : MonoidalPreadditive C} {mlC : MonoidalLinear ℂ C} {paletteDagger : MonoidalDagger C}
variable {E : Type} {cE : Category.{0} E} {mE : MonoidalCategory E} {bE : BraidedCategory E} {pE : Preadditive E}
  {lE : Linear ℂ E} [RightRigidCategory E] {dE : MonoidalDagger E}
  {J' : E ⥤ Center C} {bJ : J'.Braided} {F : E ⥤ ModuleCat.{0} ℂ} {bF : F.LaxBraided}
  (Kf : DaggerFibre dE paletteDagger (centralImage J') F)
  (passageUnitary : ∀ (X : E) (Y : C), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [N.TensorContractive]
  {Ab : Type} [_root_.Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)
  (R : GeneratedReading paletteDagger (statePalette Pg wg)) (hR : R.UnitDetects)

with_shared_proofs_inline
/-- The cut fermions over a completed object `L₀` of the pointed cut category of a reading, with the tail of
`CutFermionSharedG` at each braiding of each of them. -/
def FermionCutSharedCut (Concl : FermionCutSharedSig Pg wg)
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (fin : Palette.FiniteHomsAt (orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
      S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point))
    (L₀ : (completedProjectionNorm N).Completed) {D : ℕ} [hD : NeZero D]
    (O : OpenedPoints paletteDagger (R.w (Word.letter (none : PLetter L.period))) D) {X : C}
    (ι₀ : X ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) (s cg : ℂ)
    (mulIdx : Fin D → Fin D → Fin D) (t₀ : Fin D) (c : ℂ) : Prop :=
  ∀ cf : CutFermion S squares, cf.obj = orbitCompletedCut S L₀ →
    ∀ (Bf : FermionBraiding (orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
      S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point) cf.obj cf.square),
    FermionCutSharedTail Concl (stateCutReading Pg wg Kf passageUnitary N S R hR) (fin := fin) cf.move
      (stateCutPoints Pg wg Kf passageUnitary N S R hR O) Bf
      ((orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
        S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point).adjoint
        ((paletteOrbitCut Kf passageUnitary N S).map ι₀) ≫
        (paletteOrbitCut Kf passageUnitary N S).map ι₀)
      s cg mulIdx t₀ c

end Cut



without_info_trees
open scoped Notation.Pd

without_info_trees
open scoped Notation.Wd

without_info_trees
open scoped Notation.Jx

without_info_trees
open scoped Notation.τx

without_info_trees
open scoped Notation.OCx

without_info_trees
open scoped Notation.SRx

without_info_trees
open scoped Notation.ιx

without_info_trees
open scoped Notation.sΓ

without_info_trees
open scoped Notation.SOx

without_info_trees
open scoped Notation.SRg

without_info_trees
open scoped Notation.ιg

without_info_trees
open scoped Notation.SOg

section Generic

without_info_trees
variable {q₁ : ℕ} {K₁ : Type} [Field K₁] {ι₁ : K₁ →+* ℂ} {M₁ : Matrix (Fin q₁) (Fin q₁) K₁}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι₁ (M₁ x y)} (Pg : SymPlGH.Evaluation.Ordinary.Palette.PaletteData L)
  {W : Type} (wg : W → List (SymPlGH.Evaluation.Ordinary.TypedRecord.LineLetter L.period))
  {Φ : TypedFamily (liftAlph L Pg.hdiag Pg.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}

without_info_trees
set_option maxHeartbeats 1700000 in
with_shared_proofs_inline
set_option maxHeartbeats 1700000 in
set_option linter.unusedVariables false in
/-- The statement of `CutFermionSharedAt` at any palette data, with the shared data `Concl` over the reading. -/
def CutFermionSharedG (Concl : FermionCutSharedSig Pg wg) : Prop :=
  ∀ (Kc : @CodeOpeningData (liftAlph L Pg.hdiag Pg.frt) Φ
        Kin)
      (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra Pg wg)
        (t := lineExtraMat Pg wg) ((centralImage Kc.J).obj A))
      (char : letI := (Kc.extensionOfPassing (LineExtra Pg wg) (lineExtraMat Pg wg) hG).openedMonoidal₂
        UnitCharacter (Kc.extensionOfPassing (LineExtra Pg wg) (lineExtraMat Pg wg) hG).openedDagger₂)
      (D₁ : LetterDuals (liftAlph L Pg.hdiag Pg.frt))
      (hK : Kin.code = codePK Pg.atoms)
      (hr : Kin.reader = codeReader Pg.atoms)
      (hcr : Φ.passage.c pair pair =
        crossing (liftAlph L Pg.hdiag Pg.frt) (codeCross Pg.tri (codePK Pg.atoms)) pair pair)
      (hLC : LineCodePasses Pg wg)
      (G : Kc.OpenedGrades (stateDatum Pg wg Kc hG char)) (hlabel : Function.Surjective G.label)
      (hZ : ZeroGradePasses (stateDatum Pg wg Kc hG char) G)
      [RigidCategory (UnitPalette (stateDatum Pg wg Kc hG char))]
      [IsIdempotentComplete (UnitPalette (stateDatum Pg wg Kc hG char))]
      (fin : ∀ X Y : Kc.Component (stateDatum Pg wg Kc hG char), FiniteDimensional ℂ (X ⟶ Y))
      {T' : G.paletteGrades.toStructuralGrading.Balanced}
      {monodromy : ∀ X Y : UnitPalette (stateDatum Pg wg Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
        ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
      (Ssym : SymmetryInput G.paletteGrades T' monodromy) (hS : StructuralPointedPalette Ssym)
      (sq : ∀ X : UnitPalette (stateDatum Pg wg Kc hG char), G.paletteGrades.Homogeneous X 1 →
        T'.twist.app X ≫ T'.twist.app X = 𝟙 X)
      (hfib : Ssym.fib.Faithful)
      (hInc : (CompactOpening.inclusion (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib).Faithful)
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
        (Kf : DaggerFibre (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum Pg wg Kc hG char)) (centralImage Jx) Ssym.fib)
        (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum Pg wg Kc hG char)),
          (paletteDagger₂ (stateDatum Pg wg Kc hG char)).adjoint (centralPassage Jx X Y).hom =
            (centralPassage Jx X Y).inv)
      (hpassage : ∀ (A : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum Pg wg Kc hG char)),
        (centralPassage Jx A Y).hom ≫ (Y ◁ (τx).hom.app A) =
          ((τx).hom.app A ▷ Y) ≫ (hbIso G hZ A.obj (even_grade G T' A) Y).hom)
      (hτu : ∀ A, (paletteDagger₂ (stateDatum Pg wg Kc hG char)).adjoint ((τx).hom.app A) = (τx).inv.app A)
      (hA : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
          (paletteDagger₂ (stateDatum Pg wg Kc hG char)).adjoint ((centralImage Jx).map f) =
            (centralImage Jx).map ((paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T')).adjoint f))
        (hU : (paletteDagger₂ (stateDatum Pg wg Kc hG char)).adjoint (Functor.LaxMonoidal.ε (centralImage Jx)) =
          Functor.OplaxMonoidal.η (centralImage Jx))
        (hT : ∀ A B, (paletteDagger₂ (stateDatum Pg wg Kc hG char)).adjoint
          (Functor.OplaxMonoidal.δ (centralImage Jx) A B) = Functor.LaxMonoidal.μ (centralImage Jx) A B)
      (hKf : @Eq (DaggerFibre (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum Pg wg Kc hG char)) (centralImage Jx) Ssym.fib) Kf
        (daggerFibreOfUnitaryCoordinates (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum Pg wg Kc hG char)) (centralImage Jx) Ssym.fib Ssym.basis
          fibreAdjoint fibreTensor fibreUnit hA hU hT))
      (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [N.TensorContractive]
        (S : CompletedOrbitSelection (completedProjectionNorm N)
          (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))))
        (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
          ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
            g ≫ (completedProjectionNorm N).dagger.adjoint g)
        (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
          ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
            (centralImage Jx) (paletteInclusion (stateDatum Pg wg Kc hG char)) τx Ssym.fib)).obj x.obj)),
    ∀ (fl : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))),
      (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
          (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
          (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).NeutralFermion
        (openedKaroubiBalancedOfMonodromySum (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib T'
          G.paletteGrades (GradeProjectors.evenCenter_neutral G.paletteGrades T')
          (GradeProjectors.evenCenter_neutral G.paletteGrades T') (GradeProjectors.evenCenter_even G.paletteGrades T')
          (G.paletteGrades.evenCenter_passage T') monodromy)
        (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) fl →
    FermionCutSharedCut Pg wg Kf passageUnitary N S (statePaletteReading Pg wg Kc hG char D₁)
      (statePaletteReading_unitDetects Pg wg Kc hG char D₁) Concl squares
      (orbitCut_finiteHomsAtFibre Kf passageUnitary N S squares)
      ((completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
        ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
          (centralImage Jx) (paletteInclusion (stateDatum Pg wg Kc hG char)) τx Ssym.fib)).obj fl.obj))
      (hD := neZero_card_of_elem _ (G.label 1)) (statePalettePoints Pg wg Kc hG char D₁ hK)
      (Palette.stateNeutralSector Pg wg Kc hG char D₁ G (G.projection_adjoint 1)) (sΓ)
      (((Real.sqrt G.d : ℝ) : ℂ)) (gradeIdxMul (tagGrade_bijective Pg wg Kc hG char G hlabel))
      (gradeIdxOne (tagGrade_bijective Pg wg Kc hG char G hlabel))
      ((((Real.sqrt G.d : ℝ) : ℂ)) * (Fintype.card G.Γ : ℂ))⁻¹

end Generic

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
