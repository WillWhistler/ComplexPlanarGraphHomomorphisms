module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutSectorVacPinDef
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperVacPinRange
public import SymPlGH.Evaluation.Symmetric.FermionMovePointFree
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.InlineProofs
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The pin, passages and scale of the super points of the neutral sector at the cut

See Section 17. At a braided cut
fermion, the fermion has no points (`FermionMove.point_eq_zero`), its square is unitary and the unit of the pointed cut
category is nonzero. When the range projection of the neutral sector at the cut is the read vacuum pin
(`CutSectorVacPinAt`), the vacuum pin reads as `(√d)⁻¹` times the projection onto the super points
(`SuperPoints.vacPinDiag_eq`), and the scale of the centre projection at `√|Γ| = √r` is `|Γ|` (`pzScale_sqrt_atoms`,
`stateGrades_card`). Super points passing the read crossings, the even ones literally and the odd ones with the
half-braiding of the fermion, flip at the read crossing of the strand (`superCrossFlips_of_reading`); this gives the pin
data of the super points (`cutFermionSuperPinsAt_of`).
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
open scoped Notation.OCx

without_info_trees
open scoped Notation.SRx

without_info_trees
open scoped Notation.ιx

without_info_trees
open scoped Notation.sΓ

without_info_trees
variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]



section GenericLift


without_info_trees
open scoped Notation.SRg

without_info_trees
open scoped Notation.ιg

without_info_trees
open scoped Notation.SOg

without_info_trees
variable {q₁ : ℕ} {K₁ : Type} [Field K₁] {ι₁ : K₁ →+* ℂ} {M₁ : Matrix (Fin q₁) (Fin q₁) K₁}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι₁ (M₁ x y)} (Pg : SymPlGH.Evaluation.Ordinary.Palette.PaletteData L)
  {W : Type} (wg : W → List (SymPlGH.Evaluation.Ordinary.TypedRecord.LineLetter L.period))

without_info_trees
set_option maxHeartbeats 1700000 in
/-- `cutFermionSuperPinsAt_of` at any palette data. -/
theorem cutFermionSuperPinsG_of
    (hrange : CutSectorVacPinG (Φ := liftTypedFamily L Pg.hdiag Pg.scale Pg.frt) (Kin := liftFamilyInput Pg) Pg wg) :
    CutFermionSuperPinsG (Φ := liftTypedFamily L Pg.hdiag Pg.scale Pg.frt) (Kin := liftFamilyInput Pg) Pg wg := by
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint fibreTensor
    fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf m m' U V M e hP hpU hpV
    n eqv laws hn
  note_app hr' := (hrange) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
    fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL
  have a0 := FermionMove.point_eq_zero cf.move
  have a1 := Palette.SuperPoints.vacPinDiag_eq_of_range (SRg) hr' hP
  have a2 := superCrossFlips_of_reading (SRg) Bf _ (fun a => hpU (some CompiledLetter.even) a)
    (fun j => hpV (some CompiledLetter.even) j)
  have hcard := Palette.stateGrades_card Pg wg Kc hG char G hlabel
  have a3 : Palette.pzScale Pg * ((((Real.sqrt Pg.atoms.d : ℝ) : ℂ))⁻¹) ^ 20 = (sΓ) * star (sΓ) := by
    rw [hcard]
    exact Palette.pzScale_sqrt_atoms
  refine ⟨?_, ?_, ?_, (((Real.sqrt Pg.atoms.d : ℝ) : ℂ))⁻¹, ?_, ?_, ?_, ?_⟩
  · kernel_exact a0
  · kernel_exact cf.unitary
  · kernel_exact orbitCut_unit_ne_zero S
  · kernel_exact a1
  · kernel_exact Palette.star_sqrt_d_inv (P := Pg)
  · kernel_exact a2
  · kernel_exact a3

end GenericLift

without_info_trees
set_option maxHeartbeats 1700000 in
/-- **The pin data of the super points of the neutral sector** (Section 17). -/
theorem cutFermionSuperPinsAt_of (hrange : CutSectorVacPinAt Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    CutFermionSuperPinsAt Lf hdiag scale frt hr₀ hrh₀ hW₀ :=
  cutFermionSuperPinsG_of Pd Wd hrange

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
