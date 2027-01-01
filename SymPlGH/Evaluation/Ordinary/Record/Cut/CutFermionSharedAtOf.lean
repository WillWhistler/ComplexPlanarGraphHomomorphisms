module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerDatum
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionCupStandardDatum
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSharedOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSectorVac
public import SymPlGH.Evaluation.Ordinary.Palette.CutFermionCupWeightsVal
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutGradeLabelPoint
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutPairGrades
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutStandardCup
public import SymPlGH.Evaluation.Ordinary.Palette.StateGradeLabel
public import SymPlGH.Evaluation.Ordinary.Palette.CutFermionLeftPoints
public import SymPlGH.Evaluation.Symmetric.CutFermionRosterShift
public import SymPlGH.Evaluation.Symmetric.CutFermionUnitCentral
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionPinsFull
public import SymPlGH.Literature.CompactOpeningFermionLabelComm
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSharedAtG
public import SymPlGH.Util.ConstApp
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Util.SharedProofsInline

/-!
# The shared data of the records assembly at the fermionic cut at every opening datum

See Lemmas 17.27, 17.19 and 17.16. At the opening datum, at a braided cut fermion over a neutral
fermion label `fl` and super points
of the neutral sector at the cut with their pin data (`CutFermionSuperPinsAt`), the shared data of the records assembly
(`CutFermionSharedAt`) come from the passages of the super points (`FermionCutShared.ofPins17`):

* the vacuum pin reads as the range of the neutral sector (`cutSectorVacPinAt`) and as `√d` times the pin of the
  neutral grade (`stateVacPin_read`), and the grade pins carry the laws of `stateCut_fermionCutPins`;
* the fermion of the cut is central for the unit actions (`CutFermion.orbitUnitCentral`) and moves the roster cuts as
  the roster shift by `fl` (`cutFermion_labelShift_eq_rosterShift`); the labels of one grade are a label of a section
  of the grade and its product with `fl` (`StructuralGrading.labelGrade_eq_fermion`), so the grades act on the pairs
  (`rosterPairAction`) and the scaled pins have the pair support of this action (`stateCut_pairGradeSupport`);
* the read COPY cup is standard over the pairs (`cutFermion_cupStandard`, `stateCut_cupA_standard`), the closed
  scalars and the cup weights depend on the left unit points of the pairs (`cutFermion_hsc`,
  `recordZCutFermion_cupWeight_average_of_val`, with the support of `stateCut_gradeOf_support_point`, the count of
  `cond_fermion_bijective` and the closures of `statePalette_cupClosure`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart statePalette PointsOrth GradeFactorsA GradedMulR statePinA
  unitReadA PointsPass superBlockState evenBlockCoord stateCodeVacuum StateMatrixUnits RoleParity
  superEvenPt)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

open scoped Notation.PD_PW Notation.dK SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA Notation.Tu

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

section Fields

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option maxHeartbeats 1700000 in
/-- Shared data from the grade pins, before choosing the concrete cut. -/
def FermionCutShared.ofPins17 {D : ℕ} [NeZero D]
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R)
      M eu) {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ} (hs : s ≠ 0)
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n) (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks)
    {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk) (cg : ℂ) {mulIdx : Fin D → Fin D → Fin D} {t₀ : Fin D} {c : ℂ}
    (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)
    (hε : (DaggerKaroubi.monoidalDagger d).adjoint ε.hom = ε.inv)
    (hPr : R.G (Palette.stateVacPin (PD) (PW)) = Pr)
    (hcg17 : cg = ((Real.sqrt (PD).atoms.d : ℝ) : ℂ))
    (hpU : PointsPass R Ue)
    (hpV : ∀ (b : PLetter Lf.period) j, R.OddPointPasses Bf.toHalfBraiding (Vo j)
      (R.G (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) b)))
    {c₀ : ℂ} (hvpin : R.diag (Palette.recordGenMapX (PD) (PW) 0) Palette.vacPinDiag =
      c₀ • superProj (DaggerKaroubi.monoidalDagger d) Ue Vo) (hc₀ : star c₀ = c₀)
    (hX : SuperCrossFlips Ue Vo (Palette.strandCrossRead R)) (hscale : Palette.pzScale (PD) * c₀ ^ 20 = s * star s)
    (pins : FermionCutPins R O₀ cg c mulIdx t₀) (hc : c ≠ 0)
    (Gl : Type) [CommGroup Gl] [Fintype Gl] [DecidableEq Gl] [MulAction Gl J₀]
    (gtr : Fin D → Gl) (hgtr : Function.Bijective gtr) (htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t)
    (ht₀ : gtr t₀ = 1)
    (hA : CupStandard (R.regularFibre Pl) (Palette.stateCupA (PD) (PW)))
    (hgrS : Pl.PairGradeSupport (fun t => cg • statePinA _ _ R O₀ t) gtr)
    (x₀ : J₀) (Y : Type) (yL : J₀ → Y) {qw : ℂ} (hqw : qw ≠ 0)
    (hY : ∀ E : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ 𝟙_ (DaggerKaroubi d.toComplexDagger), ∃ g : Y → ℂ, ∀ b,
      Pl.coeff b ((λ_ (Pl.obj b)).inv ≫ (E ▷ Pl.obj b) ≫ (λ_ (Pl.obj b)).hom) = g (yL b.1))
    (hwtZ : ∀ (Z : ZChart (PD) (PW)) (_ : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
      (_ : Z.proj = Palette.statePZ (PD) (PW)) (g : Y → ℂ), ∑ b : J₀ × Bool,
        Palette.cupWeight Pl (Palette.recordZReading Z R) (Palette.recordZCupA Z) (x₀, false) b * g (yL b.1) =
      qw * ((Fintype.card (J₀ × Bool) : ℂ)⁻¹ * ∑ x : J₀ × Bool, g (yL x.1))) :
    FermionCutShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c) := by
  have hv : R.G (Palette.stateVacPin (PD) (PW)) = cg • statePinA _ _ R O₀ t₀ := by
    rw [hcg17]
    exact Palette.stateVacPin_read (PD) (PW) R O₀ pins.vacuum
  exact FermionCutShared.ofPasses R Mv O₀ hP eqv hs laws hn Zb hk cg Bf h₁f hε hPr hv hpU hpV
    hvpin hc₀ hX hscale pins.factors pins.graded pins.comm pins.assoc pins.one_left pins.cancel hc
    pins.add pins.code pins.letter pins.copy pins.counit Gl gtr hgtr htm ht₀ hA hgrS x₀ Y yL hqw hY hwtZ

end Fields
end Ribbon
end SymPlGH.Evaluation.Ordinary.TypedRecord
end

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

section Transversal

without_info_trees
variable {Lb Gr Ix : Type*} [_root_.Group Lb] [_root_.Group Gr]

without_info_trees
/-- **A section of a grade with kernel `{1, fl}` and its products with `fl` are all the labels, each once**: when `gr`
is multiplicative with `gr fl = 1`, `fl ≠ 1` and two labels of one grade agree or differ by `fl`, and `φ ∘ tg` lifts a
bijection `tg` onto the grades. -/
theorem cond_fermion_bijective (gr : Lb →* Gr) {fl : Lb} (h1 : gr fl = 1) (hne : fl ≠ 1)
    (hker : ∀ a b, gr a = gr b → a = b ∨ a = fl * b) {tg : Ix → Gr} (htg : Function.Bijective tg) (φ : Gr → Lb)
    (hφ : ∀ g, gr (φ g) = g) :
    Function.Bijective fun ts : Ix × Bool => cond ts.2 (fl * φ (tg ts.1)) (φ (tg ts.1)) := by
  have hgr : ∀ ts : Ix × Bool, gr (cond ts.2 (fl * φ (tg ts.1)) (φ (tg ts.1))) = tg ts.1 := by
    rintro ⟨t, s⟩
    cases s
    · exact hφ _
    · change gr (fl * φ (tg t)) = tg t
      rw [map_mul, h1, one_mul, hφ]
  refine ⟨fun ts ts' h => ?_, fun a => ?_⟩
  · have ht : ts.1 = ts'.1 := htg.1 ((hgr ts).symm.trans ((congrArg gr h).trans (hgr ts')))
    obtain ⟨t, s⟩ := ts
    obtain ⟨t', s'⟩ := ts'
    change t = t' at ht
    subst ht
    cases s <;> cases s'
    · rfl
    · exact absurd (mul_eq_right.mp (show fl * φ (tg t) = φ (tg t) from h.symm)) hne
    · exact absurd (mul_eq_right.mp (show fl * φ (tg t) = φ (tg t) from h)) hne
    · rfl
  · obtain ⟨t, ht⟩ := htg.2 (gr a)
    rcases hker a (φ (tg t)) (by rw [hφ, ht]) with e | e
    · exact ⟨(t, false), e.symm⟩
    · exact ⟨(t, true), e.symm⟩

end Transversal

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.ComplexDagger
open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames
open SymPlGH.NeutralReconstruction
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette stateCutReading statePaletteReading
  statePaletteReading_unitDetects statePalettePoints stateNeutralι stateNeutralEven stateNeutralObj
  stateNeutralEvenMul stateNeutralEvenUnit stateDatum tagGrade tagGrade_bijective LineExtra lineExtraMat
  LineCodePasses liftFamilyInput stateCutPoints)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)
open PlanarCounting.Statement SymPlGH.GHStatement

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
set_option quotPrecheck false in
set_option hygiene false in
local notation "lgr" => (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
  (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
  (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).labelGrade
    (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib)

section CutCupWrap

variable {q₁ : ℕ} {K₁ : Type} [Field K₁] {ι₁ : K₁ →+* ℂ} {M₁ : Matrix (Fin q₁) (Fin q₁) K₁}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι₁ (M₁ x y)} (Pg : SymPlGH.Evaluation.Ordinary.Palette.PaletteData L)
  {W : Type} (wg : W → List (SymPlGH.Evaluation.Ordinary.TypedRecord.LineLetter L.period))

/-- The read cup is standard over the labels of a fermion move in a pointed dagger Karoubi category. -/
abbrev CutCupAt {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
    (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette Pg wg))
    [fin : ∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] {J₀ : Type} [Fintype J₀]
    [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
    {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
    (_ : FermionMove Pl fo ε) : Prop :=
  Ordinary.CupStandard (R.regularFibre Pl) (Palette.stateCupA Pg wg)


/-- The scaled pins of opened points have the pair support of a grading of the labels of a fermion move. -/
abbrev CutGradeAt {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
    (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette Pg wg))
    {J₀ : Type} [Fintype J₀]
    [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
    {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
    (_ : FermionMove Pl fo ε) {D : ℕ}
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter L.period))) D) (cg : ℂ)
    (Gl : Type) [CommGroup Gl] [MulAction Gl J₀] (gtr : Fin D → Gl) : Prop :=
  Pl.PairGradeSupport (fun t => cg • Palette.statePinA Pg wg R O₀ t) gtr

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
/-- The read cup standard over the roster cuts is standard over the labels of a fermion of the cut, as the cup of the
shared data over the reading at the cut. -/
def CutCupWrap
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (fin : Palette.FiniteHomsAt (orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
      S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point))
    (cf : CutFermion S squares) : Prop :=
  Ordinary.CupStandard (orbitCutRegularFibre S squares (stateCutReading Pg wg Kf passageUnitary N S R hR))
      (Palette.stateCupA Pg wg) →
    CutCupAt Pg wg (stateCutReading Pg wg Kf passageUnitary N S R hR) (fin := fin) cf.move

/-- **The read cup standard over the roster cuts is standard over the labels of a fermion of the
cut** (Lemma 17.16): the labels of the fermion are the roster cuts reindexed along the split. -/
theorem cutCupWrap
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (fin : Palette.FiniteHomsAt (orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
      S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point))
    (cf : CutFermion S squares) : CutCupWrap Pg wg Kf passageUnitary N S R hR squares fin cf := by
  intro h
  letI := S.finiteLabels
  haveI : ∀ X Y : OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point, FiniteDimensional ℂ (X ⟶ Y) :=
    (orbitCut_pointedLabels (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point squares).1
  kernel_exact Palette.cupStandard_reindex (orbitRosterPointed S squares)
    ((orbitRosterPointed S squares).fermionSplit cf.square cf.free) _ _ h


with_shared_proofs_inline
/-- The pair support of the scaled pins over the roster labels of a fermion of the cut, as the pair support of the
shared data over the reading at the cut. -/
def CutGradeWrap
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (cf : CutFermion S squares) {D : ℕ} (O : OpenedPoints paletteDagger (R.w (Word.letter (none : PLetter L.period))) D)
    (cg : ℂ) (Gl : Type) [CommGroup Gl] [MulAction Gl cf.Pairs] (gtr : Fin D → Gl) : Prop :=
  cf.labels.PairGradeSupport (fun t => cg • Palette.statePinA Pg wg (stateCutReading Pg wg Kf passageUnitary N S R hR)
      (stateCutPoints Pg wg Kf passageUnitary N S R hR O) t) gtr →
    CutGradeAt Pg wg (stateCutReading Pg wg Kf passageUnitary N S R hR) cf.move
      (stateCutPoints Pg wg Kf passageUnitary N S R hR O) cg Gl gtr

/-- **The pair support of the scaled pins at the cut is that of the shared data over the reading at the cut.** -/
theorem cut_grade_wrap
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (cf : CutFermion S squares) {D : ℕ} (O : OpenedPoints paletteDagger (R.w (Word.letter (none : PLetter L.period))) D)
    (cg : ℂ) (Gl : Type) [CommGroup Gl] [MulAction Gl cf.Pairs] (gtr : Fin D → Gl) :
    CutGradeWrap Pg wg Kf passageUnitary N S R hR squares cf O cg Gl gtr := by
  intro h
  kernel_exact h

end CutCupWrap

theorem eq_ite_of {β : Sort _} {p : Prop} [Decidable p] {x a b : β} (h₁ : p → x = a) (h₂ : ¬p → x = b) :
    x = if p then a else b := by
  split_ifs with h
  · exact h₁ h
  · exact h₂ h

open Lean Meta Elab Term in
/-- `grade_tr% h u`, `grade_tr% h hi ho`, for `h : ∀ t, F t = r t`: the expected fact about `F` from the same fact
about `r` (`u`), or, for orthogonal idempotents `∀ g k, F g ≫ F k = if g = k then F g else 0`, from the idempotents
`hi` and the orthogonality `ho` of `r`. The motive is abstracted from the expected type syntactically and the terms are
assembled directly; the kernel checks them. -/
local elab "grade_tr% " h:term:max us:(ppSpace colGt term:max)* : term <= expected => do
  let G ← instantiateMVars expected
  if G.hasExprMVar then throwError "grade_tr%: the expected type has metavariables"
  let alone (a : Syntax) : TermElabM Lean.Expr := do
    let e ← elabTerm a none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasExprMVar then throwErrorAt a "grade_tr%: expected a complete argument"
    return e
  let hv ← alone h
  let ht := (← instantiateMVars (← inferType hv)).consumeMData
  let .forallE n dom body _ := ht | throwError "grade_tr%: expected a pointwise equality"
  let body := body.consumeMData
  unless body.isAppOfArity ``Eq 3 do throwError "grade_tr%: expected a pointwise equality"
  let lhs := body.appFn!.appArg!.consumeMData
  let rhs := body.appArg!
  let α := body.appFn!.appFn!.appArg!
  unless lhs.isApp && lhs.appArg! == .bvar 0 && !lhs.appFn!.hasLooseBVars && !α.hasLooseBVars do
    throwError "grade_tr%: expected `∀ t, F t = r t`"
  let F₀ := lhs.appFn!
  let fty := mkForall n .default dom α
  let p := mkLambda n .default dom rhs
  let (M, newTy) ← withLocalDeclD `F fty fun F => do
    let G' := G.replace fun e => if e == F₀ then some F else none
    if G' == G then throwError "grade_tr%: the function does not occur in the expected type"
    let M ← mkLambdaFVars #[F] G'
    return (M, ← Core.betaReduce (M.beta #[p]))
  let pf ← match us.size with
    | 1 => mkExpectedTypeHint (← alone us[0]!) newTy
    | 2 => do
      let hi ← alone us[0]!
      let ho ← alone us[1]!
      forallBoundedTelescope newTy (some 2) fun gk eqn => do
        unless gk.size == 2 do throwError "grade_tr%: expected `∀ g k, …`"
        let g := gk[0]!
        let k := gk[1]!
        let eqn := eqn.consumeMData
        unless eqn.isAppOfArity ``Eq 3 do throwError "grade_tr%: expected an equation"
        let β := eqn.appFn!.appFn!.appArg!
        let x := eqn.appFn!.appArg!
        let r := eqn.appArg!.consumeMData
        unless r.isAppOfArity ``ite 5 do throwError "grade_tr%: expected `if … then … else …`"
        let ra := r.getAppArgs
        let c := ra[1]!
        let u ← getLevel β
        let uD ← getLevel dom
        let mot ← mkLambdaFVars #[k] (mkApp3 (mkConst ``Eq [u]) β x ra[3]!)
        let h₁ ← withLocalDeclD `e c fun e => do
          mkLambdaFVars #[e] (mkAppN (mkConst ``Eq.ndrec [levelZero, uD]) #[dom, g, mot, mkApp hi g, k, e])
        let h₂ ← withLocalDeclD `e (mkNot c) fun e => do
          mkLambdaFVars #[e] (mkAppN ho #[g, k, e])
        mkLambdaFVars #[g, k]
          (mkAppN (mkConst ``eq_ite_of [u]) #[β, c, ra[2]!, x, ra[3]!, ra[4]!, h₁, h₂])
    | _ => throwError "grade_tr%: one or two facts expected"
  let uD ← getLevel dom
  let uA ← getLevel α
  let uF ← getLevel fty
  let hf := mkAppN (mkConst ``funext [uD, uA]) #[dom, mkLambda n .default dom α, F₀, p, hv]
  let hc := mkAppN (mkConst ``congrArg [uF, levelOne]) #[fty, mkSort levelZero, F₀, p, M, hf]
  mkExpectedTypeHint (mkAppN (mkConst ``Eq.mpr [levelZero]) #[G, newTy, hc, pf]) G

section CutGradeOf

variable {q₁ : ℕ} {K₁ : Type} [Field K₁] {ι₁ : K₁ →+* ℂ} {M₁ : Matrix (Fin q₁) (Fin q₁) K₁}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι₁ (M₁ x y)} (Pg : SymPlGH.Evaluation.Ordinary.Palette.PaletteData L)
  {W : Type} (wg : W → List (SymPlGH.Evaluation.Ordinary.TypedRecord.LineLetter L.period))

/-- The weights of the record COPY cup at the labels of a fermion move average through a function of the pairs. -/
abbrev CutWeightAt {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
    (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette Pg wg))
    [fin : ∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] {J₀ : Type} [Fintype J₀]
    [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
    {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
    (_ : FermionMove Pl fo ε) (x₀ : J₀) (Y : Type) (yL : J₀ → Y) (qw : ℂ) : Prop :=
  ∀ (Z : Palette.ZChart Pg wg) (_ : ∀ r a, IsAlgebraic ℚ (Z.iso r a)) (_ : Z.proj = Palette.statePZ Pg wg) (g : Y → ℂ),
    ∑ b : J₀ × Bool, Palette.cupWeight Pl (Palette.recordZReading Z R) (Palette.recordZCupA Z) (x₀, false) b *
        g (yL b.1) =
      qw * ((Fintype.card (J₀ × Bool) : ℂ)⁻¹ * ∑ x : J₀ × Bool, g (yL x.1))

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (Ssym : SymmetryInput G T monodromy) {dC : MonoidalDagger C}
variable {Pc : Type} [Category.{0} Pc] [Preadditive Pc] [Linear ℂ Pc] [MonoidalCategory Pc]
  [MonoidalPreadditive Pc] [MonoidalLinear ℂ Pc] {paletteDagger : MonoidalDagger Pc}
  (A : C ⥤ Pc) [A.Monoidal] [A.Additive] [A.Linear ℂ]
  {J' : G.Even T ⥤ Center Pc} [J'.Braided]
  (Kf : DaggerFibre (dC.fullSubcategory (G.evenProperty T)) paletteDagger (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.Even T) (Y : Pc), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)
  (τ : centralImage J' ≅ centralImage (G.evenCenter T) ⋙ A) [NatTrans.IsMonoidal τ.hom]
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [N.TensorContractive]
  (Sel : CompletedOrbitSelection (completedProjectionNorm N)
    (InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib))))
  (R : GeneratedReading paletteDagger (statePalette Pg wg)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

set_option hygiene false in
local notation "lgrG" => (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
  (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).labelGrade
    (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib)

include hR in
/-- **The scaled pins at the cut have the pair support of their grades over the labels of a fermion of the cut**, as
the grade data of the shared data over the reading at the cut Lemmas 17.16 and 17.27. -/
theorem cutGradeOf (hS : StructuralPointedPalette Ssym)
    (hL : ∀ x, Sel.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (GradeProjectors.evenCenter G T))
        (centralImage J') A τ Ssym.fib)).obj x.obj))
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (tg : Fin D → Γ) (V : C)
    (hpin : ∀ t, ∃ (Y : Pc) (a : R.w (.letter (some CompiledLetter.even)) ⟶ Y) (c : ℂ) (u : Y ⟶ A.obj V)
      (v : A.obj V ⟶ Y) (b : Y ⟶ R.w (.letter (some CompiledLetter.even))),
      pin paletteDagger (R.G (Palette.stateReadA Pg wg) ≫
          (R.e (.letter none) (.letter (some CompiledLetter.even))).hom) (O.pt t) =
        a ≫ (c • (u ≫ A.map ((G.projection (tg t)).app V) ≫ v)) ≫ b)
    (cf : CutFermion Sel squares) (hgrade : ∀ a b, lgrG (a * b) = lgrG a * lgrG b)
    (fl : InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)))
    (hker : ∀ a b, lgrG a = lgrG b → a = b ∨ a = fl * b) (hcomm : ∀ a b : InvertibleLabel (Karoubi (Opened
      (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)), a * b = b * a)
    (φ : Γ → InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)))
    (hφ : ∀ g, lgrG (φ g) = g)
    (hσe : (orbitRosterPointed Sel squares).labelShift cf.square =
      (letI := Sel.finiteLabels
       letI := completedUnitAction (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
         Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso
       rosterShift Sel fl))
    (c : ℂ) :
    letI : MulAction Γ cf.Pairs := rosterPairAction Sel squares lgrG hgrade fl hker hcomm φ hφ _ _ hσe
    CutGradeAt Pg wg (stateCutReading Pg wg Kf passageUnitary N Sel R hR) cf.move
      (stateCutPoints Pg wg Kf passageUnitary N Sel R hR O) c Γ tg := by
  letI : MulAction Γ cf.Pairs := rosterPairAction Sel squares lgrG hgrade fl hker hcomm φ hφ _ _ hσe
  letI := Sel.finiteLabels
  haveI : ∀ X Y : OrbitCut (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj Sel.labels.inverse
      Sel.labels.unitIso Sel.labels.tensorIso Sel.point, FiniteDimensional ℂ (X ⟶ Y) :=
    (orbitCut_pointedLabels (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj Sel.labels.inverse
      Sel.labels.unitIso Sel.labels.tensorIso Sel.point squares).1
  have h := Palette.stateCut_pairGradeSupport Pg wg Ssym A Kf passageUnitary τ N Sel R hR O hS hL squares tg V hpin cf
    hgrade fl hker hcomm φ hφ hσe c
  have e := funext (Palette.stateCut_gradeOf_eq Pg wg Ssym Kf passageUnitary N Sel R hR O c)
  kernel_exact (congrArg (fun f => cf.labels.PairGradeSupport f tg) e).mp h


set_option maxHeartbeats 8000000 in
include hR in
/-- **The weights of the record COPY cup at the labels of a fermion of the cut average through the left unit points
of the pairs** (Lemmas 17.19, 17.16 and 17.26), from the grade factors of the scaled pins at the cut and the
grade supports of the pins, as the weight data of the shared data over the reading at the cut. -/
theorem cutWeightOf (hS : StructuralPointedPalette Ssym)
    (hL : ∀ x, Sel.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (GradeProjectors.evenCenter G T))
        (centralImage J') A τ Ssym.fib)).obj x.obj))
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (fin : Palette.FiniteHomsAt (orbitCutDagger (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
      Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point))
    (tg : Fin D → Γ) (V : C)
    (hpin : ∀ t, ∃ (Y : Pc) (a : R.w (.letter (some CompiledLetter.even)) ⟶ Y) (c : ℂ) (u : Y ⟶ A.obj V)
      (v : A.obj V ⟶ Y) (b : Y ⟶ R.w (.letter (some CompiledLetter.even))),
      pin paletteDagger (R.G (Palette.stateReadA Pg wg) ≫
          (R.e (.letter none) (.letter (some CompiledLetter.even))).hom) (O.pt t) =
        a ≫ (c • (u ≫ A.map ((G.projection (tg t)).app V) ≫ v)) ≫ b)
    (cf : CutFermion Sel squares)
    {fl : InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib))}
    (hf : (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
          (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).NeutralFermion
        (openedKaroubiBalancedOfMonodromySum (GradeProjectors.evenCenter G T) Ssym.fib T G
          (GradeProjectors.evenCenter_neutral G T) (GradeProjectors.evenCenter_neutral G T)
          (GradeProjectors.evenCenter_even G T) (G.evenCenter_passage T) monodromy)
        (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib) fl)
    (hσe : (orbitRosterPointed Sel squares).labelShift cf.square =
      (letI := Sel.finiteLabels
       letI := completedUnitAction (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
         Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso
       rosterShift Sel fl))
    (hcent : OrbitUnitCentral Sel (Sel.labels.obj fl))
    (τl : Fin D → InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)))
    (hτl : ∀ t, lgrG (τl t) = tg t)
    (hτ : Function.Bijective fun ts : Fin D × Bool => cond ts.2 (fl * τl ts.1) (τl ts.1))
    (c z : ℂ)
    (hid0 : ∀ t, (c • Palette.statePinA Pg wg R O t) ≫ (c • Palette.statePinA Pg wg R O t) =
      c • Palette.statePinA Pg wg R O t)
    (hor0 : ∀ t s, t ≠ s → (c • Palette.statePinA Pg wg R O t) ≫ (c • Palette.statePinA Pg wg R O s) = 0)
    (had0 : ∀ t, paletteDagger.adjoint (c • Palette.statePinA Pg wg R O t) = c • Palette.statePinA Pg wg R O t)
    (hto0 : ∑ t, c • Palette.statePinA Pg wg R O t = 𝟙 _)
    (hpal : ∀ t, (R.e₀.inv ≫ R.G (Palette.stateCupA Pg wg)) ≫
      ((R.e (Word.letter (some CompiledLetter.even : PLetter L.period))
          (Word.letter (some CompiledLetter.even : PLetter L.period))).hom ≫
        ((c • Palette.statePinA Pg wg R O t) ▷ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) ≫
        (R.e (Word.letter (some CompiledLetter.even : PLetter L.period))
          (Word.letter (some CompiledLetter.even : PLetter L.period))).inv) ≫
        paletteDagger.adjoint (R.e₀.inv ≫ R.G (Palette.stateCupA Pg wg)) = z • 𝟙 _)
    (x₀ : cf.Pairs) :
    CutWeightAt Pg wg (stateCutReading Pg wg Kf passageUnitary N Sel R hR) (fin := fin) cf.move x₀
      (Palette.OrbitPoint Sel) (Palette.cutFermionLeftPoint Sel squares cf)
      ((Fintype.card (Fin D) : ℂ) * z) := by
  intro Z _ _ g
  letI := Sel.finiteLabels
  haveI : ∀ X Y : OrbitCut (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj Sel.labels.inverse
      Sel.labels.unitIso Sel.labels.tensorIso Sel.point, FiniteDimensional ℂ (X ⟶ Y) :=
    (orbitCut_pointedLabels (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj Sel.labels.inverse
      Sel.labels.unitIso Sel.labels.tensorIso Sel.point squares).1
  have hcomp : ∀ g g', (c • Palette.statePinA Pg wg R O g) ≫ (c • Palette.statePinA Pg wg R O g') =
      if g = g' then c • Palette.statePinA Pg wg R O g else 0 := by
    intro g g'
    split_ifs with e
    · subst e
      exact hid0 g
    · exact hor0 g g' e
  have hc := rapp% Palette.stateCut_pins_comp Pg wg Ssym Kf passageUnitary N Sel R hR O c hcomp
  have ha := rapp% Palette.stateCut_pins_adj Pg wg Ssym Kf passageUnitary N Sel R hR O c had0
  have ht := rapp% Palette.stateCut_pins_total Pg wg Ssym Kf passageUnitary N Sel R hR O c hto0
  have hgo := rapp% Palette.stateCut_gradeOf_eq Pg wg Ssym Kf passageUnitary N Sel R hR O c
  have hsupp := rapp% Palette.stateCut_gradeOf_support_point Pg wg Ssym A Kf passageUnitary τ N Sel R hR O hS hL
    squares tg V hpin hf hcent τl hτl c
  kernel_exact rapp% Palette.recordZCutFermion_cupWeight_average_of_val Pg wg Ssym Kf passageUnitary N Sel R hR O Z
    squares cf fl hσe hcent c z
    (by exact grade_tr% hgo (fun g => (hc g g).trans (if_pos rfl)) (fun g k e => (hc g k).trans (if_neg e)))
    (by exact grade_tr% hgo ha) (by exact grade_tr% hgo ht) τl hτ (fun _ _ => rfl)
    (fun x t b hb w => hsupp t x b hb w) hpal x₀ g

end CutGradeOf


open Lean Meta Elab Term in
/-- `wrap_app% w h hR sq fin`: the wrapper theorem `w` (statement `hyp → concl`) at `h`, its unit detection, square
roots and finite Hom spaces given, its other arguments read off the type of `h` and off the expected type; the kernel
checks the application. -/
local elab "wrap_app% " thm:ident h:term:max hr17:term:max sq17:term:max fin17:term:max : term <= expected => do
  let hv ← instantiateMVars (← elabTermAndSynthesize h none)
  let G ← instantiateMVars expected
  if G.hasExprMVar then throwError "wrap_app%: the expected type has metavariables"
  let hT ← instantiateMVars (← inferType hv)
  let ci ← getConstInfo (← realizeGlobalConstNoOverload thm)
  let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  let (ms, _, body) ← forallMetaTelescope (ci.type.instantiateLevelParams ci.levelParams us)
  let some st ← unfoldDefinition? body | throwError "wrap_app%: cannot unfold the statement"
  let st := st.consumeMData.headBeta
  let .forallE _ hyp concl _ := st | throwError "wrap_app%: unexpected statement"
  let some concl' ← unfoldDefinition? concl.consumeMData | throwError "wrap_app%: cannot unfold the cup"
  let concl' := concl'.consumeMData.headBeta
  -- the proof parameters, which need not occur in the data matched below
  for j in [37, 38, 39], stx in #[hr17, sq17, fin17] do
    if j == 39 && ci.name == ``cut_grade_wrap then continue
    let v ← instantiateMVars (← elabTermAndSynthesize stx none)
    ms[j]!.mvarId!.assign v
  SymPlGH.readOffMatch concl' G
  SymPlGH.readOffMatch hyp hT
  let mut unassigned : Array Nat := #[]
  for i in [:ms.size] do
    if (← instantiateMVars ms[i]!).isMVar then unassigned := unassigned.push i
  unless unassigned.isEmpty do throwError "wrap_app%: arguments not read off: {unassigned}"
  let hyp ← instantiateMVars hyp
  let concl' ← instantiateMVars concl'
  let us ← us.mapM instantiateLevelMVars
  let pf := mkApp (mkAppN (mkConst ci.name us) (← ms.mapM instantiateMVars)) hv
  mkExpectedTypeHint pf G

open Lean Meta Elab Term in
/-- `gen_app% c (x := e)…`: the theorem `c` at the expected type: the named arguments `x` are given (a `fun` or `by`
argument is elaborated against its binder type after the others), the remaining ones are read off the expected type
by matching the conclusion of `c`, instance arguments left over are synthesized; the kernel checks the application. -/
local elab "gen_app% " c:ident args:(ppSpace colGt Lean.Parser.Term.namedArgument)* : term <= expected => do
  let G ← instantiateMVars expected
  if G.hasExprMVar then throwError "gen_app%: the expected type has metavariables"
  let ci ← getConstInfo (← realizeGlobalConstNoOverload c)
  let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  let (ms, bis, body) ← forallMetaTelescope (ci.type.instantiateLevelParams ci.levelParams us)
  let mut names : Array Name := #[]
  let mut t := ci.type
  while t.isForall do
    names := names.push t.bindingName!
    t := t.bindingBody!
  let mut later : Array (Nat × Syntax) := #[]
  for a in args do
    let nm := a.raw[1].getId
    let v := a.raw[3]
    let some i := names.findIdx? (· == nm) | throwErrorAt a "gen_app%: no binder {nm}"
    let v' := if v.isOfKind ``Lean.Parser.Term.paren then v[1] else v
    if v'.isOfKind ``Lean.Parser.Term.fun || v'.isOfKind ``Lean.Parser.Term.byTactic then
      later := later.push (i, v)
    else
      let e ← instantiateMVars (← elabTermAndSynthesize v none)
      if e.hasExprMVar then throwErrorAt v "gen_app%: expected a complete argument"
      ms[i]!.mvarId!.assign e
  let mut concl := body.consumeMData.headBeta
  for _ in [:4] do
    if concl.getAppFn.isConst && concl.getAppFn.constName! == (G.getAppFn.constName?.getD .anonymous) then break
    let some c' ← unfoldDefinition? concl | break
    concl := c'.consumeMData.headBeta
  SymPlGH.readOffMatch concl G
  for (i, v) in later do
    let bt ← instantiateMVars (← inferType ms[i]!)
    let e ← instantiateMVars (← elabTermEnsuringType v bt)
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasExprMVar then throwErrorAt v "gen_app%: expected a complete argument"
    ms[i]!.mvarId!.assign e
  let mut missing : Array Name := #[]
  for i in [:ms.size] do
    let x ← instantiateMVars ms[i]!
    if let .mvar id := x then
      if bis[i]!.isInstImplicit then
        id.assign (← synthInstance (← instantiateMVars (← id.getType)))
      else missing := missing.push names[i]!
  unless missing.isEmpty do throwError "gen_app%: arguments not determined: {missing}"
  let us ← us.mapM instantiateLevelMVars
  mkExpectedTypeHint (mkAppN (mkConst ci.name us) (← ms.mapM instantiateMVars)) G

without_info_trees
variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]



open Lean Meta Elab Term in
local elab "pin_witness% " t:term : term <= expected => do
  let h ← instantiateMVars (← elabTermAndSynthesize t none)
  let ht := (← inferType h).consumeMData
  unless ht.isAppOfArity ``Eq 3 do throwError "expected the pin equality"
  let pairEnds (x : Lean.Expr) : TermElabM (Lean.Expr × Lean.Expr) := do
    let a := x.consumeMData.getAppArgs
    unless a.size ≥ 2 do throwError "missing pin factors"
    return (a[a.size-2]!.consumeMData, a.back!.consumeMData)
  let r := ht.appArg!.consumeMData
  let xs := r.getAppArgs
  unless xs.size ≥ 4 do throwError "missing middle object"
  let Y := xs[xs.size-4]!
  let (a, z) ← pairEnds r
  let (sm, b) ← pairEnds z
  let (c, w) ← pairEnds sm
  let (u, y) ← pairEnds w
  let (_, v) ← pairEnds y
  let mut ty ← instantiateMVars expected
  let mut steps : Array Lean.Expr := #[]
  for x in #[Y,a,c,u,v,b] do
    ty := ty.headBeta.consumeMData
    unless ty.isAppOfArity ``_root_.Exists 2 do throwError "expected six pin witnesses"
    let α := ty.appFn!.appArg!
    let p := ty.appArg!
    steps := steps.push (mkApp3 (mkConst ``_root_.Exists.intro [← getLevel α]) α p x)
    ty := mkApp p x
  let g ← mkFreshExprSyntheticOpaqueMVar expected
  g.mvarId!.assign (steps.foldr (fun f y => mkApp f y) h)
  return g



theorem support_by_point {A : Sort _} {B : Sort _} (P : (A → B) → Prop) {f g : A → B}
    (h : ∀ x, f x = g x) (u : P f) : P g := (congrArg P (funext h)).mp u

open Lean Meta Elab Term in
local elab "shift_point% " h:term:max u:term:max : term => do
  let t ← instantiateMVars (← elabTermAndSynthesize h none)
  let v ← instantiateMVars (← elabTermAndSynthesize u none)
  let ht := (← inferType t).consumeMData
  unless ht.isForall do throwError "expected pointwise grade equality"
  let e := ht.bindingBody!.consumeMData
  unless e.isAppOfArity ``Eq 3 do throwError "expected grade equality"
  let s := (← inferType v).consumeMData
  unless s.getAppNumArgs ≥ 2 do throwError "expected PairGradeSupport"
  let a := e.getAppArgs
  let A := ht.bindingDomain!
  let B := a[0]!
  if B.hasLooseBVars then throwError "grade type depends on the point"
  let ty ← mkArrow A B
  let p := Lean.mkLambda `gr .default ty (mkApp2 s.appFn!.appFn! (.bvar 0) s.appArg!)
  let f := Lean.mkLambda `x .default A a[1]!
  let g := Lean.mkLambda `x .default A a[2]!
  return mkAppN (mkConst ``support_by_point [← getLevel A, ← getLevel B]) #[A,B,p,f,g,t,v]
open Lean Meta Elab Term in
/-- Reindex the standard cup. Expose only the outer regular fibre and its two local definitions. -/
local elab "cup_reindex% " h:term:max e:term:max : term <= expected => do
  let hv ← instantiateMVars (← elabTermAndSynthesize h none)
  let ev ← instantiateMVars (← elabTermAndSynthesize e none)
  let ty := (← instantiateMVars (← inferType hv)).consumeMData
  let et := (← instantiateMVars expected).consumeMData
  unless ty.isAppOfArity ``CupStandard 9 && et.isAppOfArity ``CupStandard 9 do
    throwError "cup: {ty.getAppFn.constName?} {ty.getAppNumArgs}, {et.getAppFn.constName?} {et.getAppNumArgs}"
  let t := ty.getAppArgs
  let d := et.getAppArgs
  let mut rf := t[5]!.consumeMData
  for _ in [:8] do
    if rf.isAppOfArity ``GeneratedReading.regularFibre 16 then break
    if rf.isLet then
      rf := (rf.letBody!.instantiate1 rf.letValue!).consumeMData
    else
      let some r ← unfoldDefinition? rf | throwError "cup: unexpected fibre {rf.getAppFn.constName?} {rf.getAppNumArgs}"
      rf := r.consumeMData
  unless rf.isAppOfArity ``GeneratedReading.regularFibre 16 do throwError "cup: unexpected fibre"
  let a := rf.getAppArgs
  let mut letters := #[]
  for v in #[t[6]!,t[7]!] do
    let x ← whnf v
    unless x.isAppOfArity ``Word.letter 2 do throwError "cup: unexpected letter {x.getAppFn.constName?}"
    letters := letters.push x.appArg!
  let args := a.extract 0 10 ++ #[d[2]!,t[3]!,t[4]!,d[3]!,d[4]!,a[10]!,ev,a[11]!,a[12]!,a[13]!] ++
    letters ++ #[t[8]!,hv]
  let pf := mkAppN (mkConst ``Palette.cupStandard_reindex rf.getAppFn.constLevels!) args
  mkExpectedTypeHint pf et

/-- Orthogonal idempotents along a pointwise equality, for any composition. -/
theorem idem_of_eq {α : Sort _} (comp : α → α → α) (zero : α) {n : ℕ} (f p : Fin n → α)
    (h : ∀ t, f t = p t) (hid : ∀ g, comp (p g) (p g) = p g) (hor : ∀ g k, g ≠ k → comp (p g) (p k) = zero) :
    ∀ g k, comp (f g) (f k) = if g = k then f g else zero := by
  intro g k
  rw [h g, h k]
  split_ifs with e
  · subst e
    exact hid g
  · exact hor g k e

/-- Fixed points of a map along a pointwise equality. -/
theorem fix_of_eq {α ι : Sort _} (A : α → α) (f p : ι → α) (h : ∀ t, f t = p t)
    (ha : ∀ g, A (p g) = p g) : ∀ g, A (f g) = f g := fun g => by
  rw [h g]
  exact ha g

/-- A total along a pointwise equality. -/
theorem total_of_eq {α : Type _} [AddCommMonoid α] {n : ℕ} (e : α) (f p : Fin n → α)
    (h : ∀ t, f t = p t) (ht : ∑ g, p g = e) : ∑ g, f g = e := by
  rw [Finset.sum_congr rfl fun g _ => h g]
  exact ht

open Lean Meta Elab Term in
/-- The two sides of the pointwise equality `h : ∀ t, f t = p t`, as functions. -/
meta def CutFermionSharedAtOf.sidesOf (h : Lean.Expr) : TermElabM (Lean.Expr × Lean.Expr) := do
  forallTelescopeReducing (← instantiateMVars (← inferType h)) fun xs b => do
    let some (_, l, r) := b.consumeMData.eq? | throwError "expected a pointwise equality"
    return (← mkLambdaFVars xs l, ← mkLambdaFVars xs r)
open CutFermionSharedAtOf

open Lean Meta Elab Term in
/-- `transfer% h a₁ … aₖ`: the expected fact about `f` (orthogonal idempotents, fixed points or a total) from the same
fact about `p` and `h : ∀ t, f t = p t`, its data read off the expected type; the kernel checks the application. -/
local elab "transfer% " h:term:max as:(ppSpace colGt term:max)* : term <= expected => do
  let hv ← instantiateMVars (← elabTermAndSynthesize h none)
  let avs ← as.mapM fun a => do instantiateMVars (← elabTermAndSynthesize a none)
  let ty ← instantiateMVars expected
  let (_, p) ← sidesOf hv
  let pf ← forallTelescopeReducing ty fun xs b => do
    let some (_, l, r) := b.consumeMData.eq? | throwError "transfer%: expected an equation"
    match xs.size with
    | 2 =>
      let fg := l.appFn!.appArg!
      let f ← mkLambdaFVars #[xs[0]!] fg
      let comp := l.appFn!.appFn!
      let zero := r.appArg!
      let n := (← inferType xs[0]!).appArg!
      let α ← inferType l
      pure (mkAppN (mkConst ``idem_of_eq [← getLevel α]) (#[α, comp, zero, n, f, p, hv] ++ avs))
    | 1 =>
      let A := l.appFn!
      let f ← mkLambdaFVars #[xs[0]!] l.appArg!
      let α ← inferType l
      pure (mkAppN (mkConst ``fix_of_eq [← getLevel α, ← getLevel (← inferType xs[0]!)])
        (#[α, ← inferType xs[0]!, A, f, p, hv] ++ avs))
    | _ =>
      let a := l.getAppArgs
      let f := a.back!
      let α := a[1]!
      let n := (← inferType f).bindingDomain!.appArg!
      let some u := (← getLevel α).dec | throwError "transfer%: the total is not in a type"
      pure (mkAppN (mkConst ``total_of_eq [u]) (#[α, a[2]!, n, r, f, p, hv] ++ avs))
  mkExpectedTypeHint pf ty

open Lean Meta Elab Term in
/-- Apply the cup weight lemma at the specified shift. The right hand side of its defining equality
determines the shift, so that the proof of that equality is reflexivity. -/
local elab "weight% " h:term:max xs:(ppSpace colGt term:max)* : term <= expected => do
  let hv ← instantiateMVars (← elabTermAndSynthesize h none)
  let mut ty ← instantiateMVars (← inferType hv)
  let mut args := #[]
  let mut j := 0
  for i in [:19] do
    unless ty.isForall do ty ← whnf ty
    let .forallE _ dom body _ := ty | throwError "weight%: missing binder {i}"
    let v ← if i == 11 then mkFreshExprMVar dom else if i == 14 then do
      let (shift, proof) ← forallBoundedTelescope dom (some 2) fun vs b => do
        let some (_,_,rhs) := b.consumeMData.eq? | throwError "weight%: expected the shift law"
        return (← mkLambdaFVars vs rhs, ← mkLambdaFVars vs (← mkEqRefl rhs))
      args[11]!.mvarId!.assign shift
      pure proof
    else do
      let x := xs[j]!
      let a ← elabTerm x (if i == 8 || i == 9 || i == 10 || i == 15 then some dom else none)
      synthesizeSyntheticMVarsNoPostponing
      let a ← instantiateMVars a
      if a.hasExprMVar then throwErrorAt x "weight%: unresolved at {i}"
      pure a
    if i != 11 && i != 14 then j := j + 1
    args := args.push v
    ty := body.instantiate1 v
  unless j == xs.size do throwError "weight%: {j} arguments used"
  mkExpectedTypeHint (← instantiateMVars (mkAppN hv args)) expected

open Lean Meta Elab Tactic in
/-- `finish_shared t₁, …, tₙ` closes `Nonempty (FermionCutShared …)` by `FermionCutShared.ofPins17`: the arguments
shared with the goal are read off it, the explicit remaining ones are `t₁, …, tₙ` in order, and the implicit and
instance ones are unified and synthesized; the kernel checks the application. -/
local elab "finish_shared " xs:term,* : tactic => withMainContext do
  let goal ← getMainGoal
  let gty := (← instantiateMVars (← goal.getType)).consumeMData
  unless gty.isAppOfArity ``Nonempty 1 do throwError "finish_shared: goal is not Nonempty: {gty}"
  let mut sty := gty.appArg!.consumeMData
  for _ in [:12] do
    if sty.isAppOfArity ``FermionCutShared 51 then break
    sty := (mkAppN sty.getAppFn.consumeMData sty.getAppArgs).headBeta.consumeMData
  unless sty.isAppOfArity ``FermionCutShared 51 do
    throwError "finish_shared: unexpected head {sty.getAppFn} {sty.getAppNumArgs}"
  let a := sty.getAppArgs
  let ts := xs.getElems
  let mut ty := (← getConstInfo ``FermionCutShared.ofPins17).type
  let mut args : Array Expr := #[]
  let mut insts : Array Expr := #[]
  let mut ti := 0
  for i in [:84] do
    let .forallE _ bty body bi := ty | throwError "finish_shared: too few binders at {i}"
    let k? : Option Nat := if i < 42 then some i else if 43 ≤ i ∧ i ≤ 46 then some (i - 1)
      else if 48 ≤ i ∧ i ≤ 52 then some (i - 2) else none
    let arg ← match k? with
      | some k => pure a[k]!
      | none =>
        if bi.isInstImplicit then do
          let bty ← instantiateMVars bty
          if bty.hasExprMVar then
            let m ← mkFreshExprMVar bty .synthetic
            insts := insts.push m
            pure m
          else synthInstance bty
        else if bi.isExplicit || i == 59 || i == 80 then do
          let t := ts[ti]!
          ti := ti + 1
          if i == 75 || i == 76 || i == 83 then Term.elabTerm t (some (← instantiateMVars bty))
          else Term.elabTerm t none
        else mkFreshExprMVar bty
    args := args.push arg
    ty := body.instantiate1 arg
  Term.synthesizeSyntheticMVarsNoPostponing
  for m in insts do
    let m ← instantiateMVars m
    if let .mvar id := m then
      id.assign (← synthInstance (← instantiateMVars (← id.getType)))
  unless ti == ts.size do throwError "finish_shared: {ts.size} terms given, {ti} used"
  let pf ← instantiateMVars (mkAppN (mkConst ``FermionCutShared.ofPins17) args)
  if pf.hasExprMVar then throwError "finish_shared: unassigned arguments remain"
  let u ← getLevel gty.appArg!
  goal.assign (ShareCommon.shareCommon' (mkApp2 (mkConst ``Nonempty.intro [u]) gty.appArg! pf))
  replaceMainGoal []

without_info_trees
set_option maxHeartbeats 8000000 in
/-- **The shared data of the records assembly at the fermionic cut at every opening datum**
(Lemmas 17.27 and 17.19; Lemma 17.16): from the pin data of the super points of the neutral sector at the cut. -/
theorem cutFermionSharedAt_of (hpin : CutFermionSuperPinsAt Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    CutFermionSharedAt Lf hdiag scale frt hr₀ hrh₀ hW₀ := by
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf m m' U V M e hP
    hpU hpV n eqv laws hn Zb Dk hk
  -- the read COPY cup, before the finite Hom spaces of the cut enter the context
  have hpair : (liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt).duals.pair () = Equiv.refl _ := rfl
  have : Fact (PreservesSectorPassage (K := paletteInclusion (stateDatum Pd Wd Kc hG char))
      (J := G.paletteGrades.evenCenter T') (J' := Jx) τx) := ⟨extras_passage G T' hZ⟩
  haveI : Ssym.fib.Faithful := hfib
  note_app hAst := (cutFermionCupStandardAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
    Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL
  have finH : ∀ X Y : OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point, FiniteDimensional ℂ (X ⟶ Y) := by
    kernel_exact orbitCut_finiteHomsAtFibre Kf passageUnitary N S squares
  haveI : Nonempty Kc.Point := ⟨G.label 1⟩
  haveI : NeZero (Fintype.card Kc.Point) := ⟨Fintype.card_ne_zero⟩
  note_app hp := (hpin) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn
  have h₁f := hp.1
  have hε := hp.2.1
  refine hp.2.2.2.elim fun c₀ hq => ?_
  have hvpin := hq.1
  have hc₀ := hq.2.1
  have hX := hq.2.2.1
  have hscale := hq.2.2.2
  have pins := stateCut_fermionCutPins_full (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀)
    (hrh₀ := hrh₀) (hW₀ := hW₀) (Kc := Kc) (hG := hG) (char := char) (D₁ := D₁) (G := G) (hK := hK) (Ssym := Ssym)
    (Kf := Kf) (passageUnitary := passageUnitary) (N := N) (S := S) (hr := hr) (hlabel := hlabel)
    (squares := squares)
  have hs : (sΓ) ≠ 0 := by
    have hpos : 0 < Fintype.card G.Γ := Fintype.card_pos
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne'
  have hcg : (((Real.sqrt G.d : ℝ) : ℂ)) ≠ 0 := Palette.sqrt_grades_d_ne_zero Pd Wd Kc hG char G
  have hc : ((((Real.sqrt G.d : ℝ) : ℂ)) * (Fintype.card G.Γ : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero hcg (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  -- the vacuum pin
  note_app hPr0 := (cutSectorVacPinAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
    Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL
  have hPr := hPr0.symm
  have hcg17 := congrArg (fun n : ℕ => ((Real.sqrt n : ℝ) : ℂ))
    (Palette.stateGrades_d Pd Wd Kc hG char G hlabel)
  -- the fermion label
  have hco' : cf.obj = orbitCompletedCut S (S.labels.obj fl) :=
    hco.trans (congrArg (orbitCompletedCut S) (hL fl)).symm
  have hcent : OrbitUnitCentral S (S.labels.obj fl) := CutFermion.orbitUnitCentral S cf ⟨Bf⟩ hco'
  have hcomm : ∀ a b : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)),
      a * b = b * a := InvertibleLabel.mul_comm
  have hσe := cutFermion_labelShift_eq_rosterShift S squares cf fl
    (hco'.trans (orbitLabelCut_eq_completedCut S fl).symm) hcent
    (InvertibleLabel.mul_eq_inv_mul_of_sq hf.square)
  have hker : ∀ a b, lgr a = lgr b → a = b ∨ a = fl * b := fun a b h =>
    StructuralGrading.labelGrade_eq_fermion _ hS.2.2.1 hf h
  have hφ := Function.surjInv_eq hS.2.1
  -- the grade pins at the cut
  have hRdet : (statePaletteReading Pd Wd Kc hG char D₁).UnitDetects :=
    statePaletteReading_unitDetects Pd Wd Kc hG char D₁
  let Rp := statePaletteReading Pd Wd Kc hG char D₁
  let Op := statePalettePoints Pd Wd Kc hG char D₁ hK
  let cg0 := ((Real.sqrt G.d : ℝ) : ℂ)
  let Dp := Fintype.card Kc.Point
  have hτ := cond_fermion_bijective _ hf.grade_one hf.ne_one hker (tagGrade_bijective Pd Wd Kc hG char G hlabel)
    (Function.surjInv hS.2.1) hφ
  -- the action of the grades on the pairs
  let actP : MulAction G.Γ cf.Pairs := rosterPairAction S squares lgr (map_mul lgr) fl hker hcomm
    (Function.surjInv hS.2.1) hφ _ _ hσe
  let tg := tagGrade Pd Wd Kc hG char G hlabel
  let Vp := paletteStrand (stateDatum Pd Wd Kc hG char)
  have hmulGr := map_mul lgr
  let φp := Function.surjInv hS.2.1
  haveI := finH
  have hpal := fun t => Palette.statePalette_cupClosure Pd Wd Kc hG char D₁ G hK hr hlabel hpair t
  -- a pair of the fermion
  let x₀ : cf.Pairs := (((orbitRosterPointed S squares).fermionSplit cf.square cf.free).symm
    (Classical.choose (Palette.exists_rosterLeftPoint_base S))).1
  let τf := fun t => Function.surjInv hS.2.1 (tagGrade Pd Wd Kc hG char G hlabel t)
  have hqw : ((Fintype.card (Fin (Fintype.card Kc.Point)) : ℂ) * (G.d : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr G.d_pos.ne')
  finish_shared hs, hk, h₁f, hε, hPr, hcg17, hpU, hpV, c₀, hvpin, hc₀, hX, hscale, pins, hc, G.Γ,
    tagGrade Pd Wd Kc hG char G hlabel, tagGrade_bijective Pd Wd Kc hG char G hlabel,
    fun s t => Palette.gradeIdxMul_apply (tagGrade_bijective Pd Wd Kc hG char G hlabel) s t,
    Palette.gradeIdxOne_apply (tagGrade_bijective Pd Wd Kc hG char G hlabel),
    wrap_app% cutCupWrap hAst (@hRdet) (@squares) (@finH),
    gen_app% cutGradeOf (Ssym := Ssym) (A := paletteInclusion (stateDatum Pd Wd Kc hG char)) (τ := τx) (hS := hS)
      (hL := hL) (squares := @squares) (V := Vp)
      (hpin := fun s => pin_witness% (Palette.statePalette_pin_grade Pd Wd Kc hG char D₁ hK G hr
        (tagGrade Pd Wd Kc hG char G hlabel s) s (Palette.tagGrade_label Pd Wd Kc hG char G hlabel s)))
      (cf := cf) (tg := tg) (hgrade := hmulGr) (fl := fl) (hker := hker) (hcomm := hcomm) (φ := φp) (hφ := hφ)
      (hσe := hσe) (c := cg0),
    x₀, Palette.OrbitPoint S,
    Palette.cutFermionLeftPoint S squares cf, ((Fintype.card (Fin (Fintype.card Kc.Point)) : ℂ) * (G.d : ℂ)), hqw,
    Palette.cutFermion_hsc S squares cf fl hσe hcent,
    gen_app% cutWeightOf (Ssym := Ssym) (A := paletteInclusion (stateDatum Pd Wd Kc hG char)) (τ := τx) (O := Op)
      (hS := hS) (hL := hL) (squares := @squares) (V := Vp)
      (hpin := fun s => pin_witness% (Palette.statePalette_pin_grade Pd Wd Kc hG char D₁ hK G hr
        (tagGrade Pd Wd Kc hG char G hlabel s) s (Palette.tagGrade_label Pd Wd Kc hG char G hlabel s)))
      (tg := tg) (fl := fl) (hf := hf) (hσe := hσe) (hcent := hcent) (τl := τf)
      (hτl := fun t => hφ (tagGrade Pd Wd Kc hG char G hlabel t)) (hτ := hτ) (c := cg0)
      (hid0 := Palette.statePalette_pinA_idem Pd Wd Kc hG char D₁ hK G hr hlabel)
      (hor0 := Palette.statePalette_pinA_orth Pd Wd Kc hG char D₁ hK G hr hlabel)
      (had0 := Palette.statePalette_pinA_adj Pd Wd Kc hG char D₁ hK G hr hlabel)
      (hto0 := Palette.statePalette_pinA_total Pd Wd Kc hG char D₁ hK G hr hlabel)
      (hpal := hpal) (fin := @finH)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
