module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionInputsAtDatum
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutStandardCup
public import SymPlGH.Evaluation.Symmetric.LiftPalette
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.AppUnchecked
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The read cup of the strand is standard at the cut at the opening datum

Lemmas 17.15 and 17.16 and Theorem 17.23,
Lemma 17.16. At the opening datum of the palette with field lines on states, the native pairing of
the strand letter of the
lifted family is the identity and its curl is unitary (`liftTypedFamily_letterCurlUnitary`), and the extras preserve
the sector passage (`extras_passage`), so the read COPY cup of the strand is standard over the roster of the pointed
cut category (`stateCut_cupA_standard`): `cutFermionCupStandardAt`.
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
  LineCodePasses liftFamilyInput)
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
variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]

section Generic


without_info_trees
variable {q₁ : ℕ} {K₁ : Type} [Field K₁] {ι₁ : K₁ →+* ℂ} {M₁ : Matrix (Fin q₁) (Fin q₁) K₁}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι₁ (M₁ x y)} (Pg : SymPlGH.Evaluation.Ordinary.Palette.PaletteData L)
  {W : Type} (wg : W → List (SymPlGH.Evaluation.Ordinary.TypedRecord.LineLetter L.period))
  {Φ : TypedFamily (liftAlph L Pg.hdiag Pg.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}

without_info_trees
set_option maxHeartbeats 1700000 in
/-- **The read cup of the strand is standard at the cut, at any palette data**
(Lemmas 17.15 and 17.16 and Theorem 17.23,
Lemma 17.16): for a typed family whose duals pair by the identity and whose letters have unitary curls. -/
theorem cutFermionCupStandardG_of (hpair : Φ.duals.pair () = Equiv.refl _) (letter : Φ.LetterCurlUnitary) :
    CutFermionCupStandardG (Φ := Φ) (Kin := Kin) Pg wg := by
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint fibreTensor
    fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL
  subst hKf
  have hpass : Fact (PreservesSectorPassage (K := paletteInclusion (stateDatum Pg wg Kc hG char))
      (J := G.paletteGrades.evenCenter T') (J' := Jx) τx) := ⟨extras_passage G T' hZ⟩
  kernel_exact app_unchecked% @Palette.stateCut_cupA_standard _ _ _ _ _ _ Pg _ wg _ _ Kc hG char D₁ G iR iI T' monodromy
    Ssym (extrasJ G T' hZ) (extrasJBraided G T' hZ) passageUnitary τx (extrasτ_monoidal G T' hZ) hfib _ Ssym.basis
    fibreAdjoint fibreTensor fibreUnit hA hU hT N iN S hpair letter fin hτu hpass sq hS hL squares

end Generic

without_info_trees
set_option maxHeartbeats 1700000 in
/-- **The read cup of the strand is standard at the cut** Lemmas 17.15 and 17.16 and Theorem 17.23: at every
opening datum, the read COPY cup of the strand is standard over the roster of the pointed cut category. -/
theorem cutFermionCupStandardAt : CutFermionCupStandardAt Lf hdiag scale frt hr₀ hrh₀ hW₀ :=
  cutFermionCupStandardG_of (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt) (Kin := liftFamilyInput Pd) Pd Wd
    rfl (liftTypedFamily_letterCurlUnitary Lf (Pd).hdiag (Pd).scale (Pd).frt)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
