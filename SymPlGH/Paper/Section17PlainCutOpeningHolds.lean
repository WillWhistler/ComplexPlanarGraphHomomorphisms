module

public import SymPlGH.Util.KernelGoals

public import SymPlGH.Paper.Section17PlainCutOpening

/-!
# The coordinates of the plain case at every plain opening datum: the proof

`plainCoordsAtOpening_holds`: the neutral part is even, its cup coordinates are unitary, its points pass the
crossings literally, the read cup of the strand is standard over the roster, and the points at the cut are the
coordinates of the plain case (`plainFacts_neutral`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PlainCut

open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.ComplexDagger
open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette statePinA stateCutReading stateCutPoints
  stateCutNeutralPt statePaletteReading statePaletteReading_unitDetects statePalettePoints stateNeutralι
  stateNeutralEven stateNeutralObj stateNeutralEvenMul stateNeutralEvenUnit stateDatum tagGrade
  tagGrade_bijective gradeIdxOne gradeIdxMul stateCodeVacuum LineExtra lineExtraMat)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open PlanarCounting.Statement SymPlGH.GHStatement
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

/-! ## The coordinates of the plain case at every plain opening datum -/

section Opening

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

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]

set_option hygiene false in
local notation "Pd" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "Wd" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

set_option linter.tacticAnalysis.introMerge false in
set_option maxHeartbeats 1700000 in
attribute [local irreducible] paletteInclusion in
/-- **The coordinates of the plain case exist at every plain opening datum** (Lemmas 17.16 and 17.11): the
neutral part is even (`twist_eq_id_of_plain`), the cup coordinates of its points are unitary, they pass the crossings
literally, the read cup of the strand is standard over the roster, and the points at the cut are the coordinates of
the plain case (`plainFacts_neutral`). -/
theorem plainCoordsAtOpening_holds : PlainCoordsAtOpening Lf hdiag scale frt hr₀ hrh₀ hW₀ := by
  intro Kc hG char D₁ hK hr G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint fibreTensor
    fibreUnit Kf passageUnitary hτu hA hU hT hKf N iN S squares hL plain Rcut
  subst hKf
  have hsa := G.projection_adjoint 1
  have hhom := Palette.stateNeutralObj_homogeneous (P := (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)) (words :=
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)) (Kc := Kc) (hG := hG) (char := char)
    (G := G) hsa
  have htw := twist_eq_id_of_plain Ssym hS plain hInc hhom (sq _ hhom)
  have hb := CoordinateAlgebra.cap_dualConjugationOfUnitaryFibre Ssym.basis fibreTensor
    _ fibreAdjoint fibreUnit (stateNeutralEven hsa htw)
  have hpassF : Fact (PreservesSectorPassage (K := paletteInclusion (stateDatum (physPaletteData Lf hdiag scale frt hr₀
    hrh₀
    hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) Kc hG char))
      (J := G.paletteGrades.evenCenter T') (J' := (extrasJ G T' hZ)) (extrasτ G T' hZ)) := ⟨extras_passage G T' hZ⟩
  have : Ssym.fib.Faithful := hfib
  have hpair : (liftTypedFamily Lf (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).hdiag (physPaletteData Lf hdiag
    scale frt hr₀ hrh₀ hW₀).scale (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).frt).duals.pair () = Equiv.refl _
      := rfl
  have letter := liftTypedFamily_letterCurlUnitary Lf (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).hdiag
    (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).scale (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).frt
  note_app hC := (@Palette.stateNeutralCut_cupCoord_unitary_std _ _ _ _ _ _ (physPaletteData Lf hdiag scale frt hr₀
    hrh₀ hW₀) _ (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) _ _ Kc hG char D₁ G) iR iI T'
    monodromy Ssym (extrasJ G T' hZ) (extrasJBraided G T' hZ) passageUnitary (extrasτ G T' hZ)
    (extrasτ_monoidal G T' hZ) hfib Ssym.dim Ssym.basis fibreAdjoint fibreTensor fibreUnit hA hU hT N iN S hK hr hlabel
    hsa htw hpair letter fin hτu hpassF sq hS hL squares (Ssym.dim (stateNeutralEven hsa htw)) (Ssym.basis
      (stateNeutralEven hsa htw)) hb
  note_app hFr := (@Palette.stateNeutralCut_specialDaggerFrobeniusMatrix _ _ _ _ _ _ (physPaletteData Lf hdiag scale
    frt hr₀ hrh₀ hW₀) _ (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) _ _ Kc hG char D₁ G)
    hK iR iI T' monodromy Ssym (extrasJ G T' hZ) (extrasJBraided G T' hZ)
    (G.paletteGrades.evenDagger T' paletteDagger) (daggerFibreOfUnitaryCoordinates (G.paletteGrades.evenDagger T' paletteDagger)
    (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀
      hrh₀ hW₀) Kc hG char)) (centralImage (extrasJ G T' hZ)) Ssym.fib
    Ssym.basis fibreAdjoint fibreTensor fibreUnit hA hU hT) passageUnitary (extrasτ G T' hZ)
    (extrasτ_monoidal G T' hZ) hτu N iN (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter
      T')) Ssym.fib))) (show _root_.Group (InvertibleLabel (Karoubi (Opened (centralImage
        (G.paletteGrades.evenCenter T')) Ssym.fib))) from inferInstance) S hr hlabel hsa htw
      (Ssym.dim (stateNeutralEven hsa htw))
    (Ssym.basis (stateNeutralEven hsa htw)) hb
  note_app hUn := (@Palette.stateNeutralCut_unitNorm _ _ _ _ _ _ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) _
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) _ _ Kc hG char D₁ G)
    hK iR iI T' monodromy Ssym (extrasJ G T' hZ) (extrasJBraided G T' hZ)
    (G.paletteGrades.evenDagger T' paletteDagger) (daggerFibreOfUnitaryCoordinates (G.paletteGrades.evenDagger T' paletteDagger)
    (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀
      hrh₀ hW₀) Kc hG char)) (centralImage (extrasJ G T' hZ)) Ssym.fib
    Ssym.basis fibreAdjoint fibreTensor fibreUnit hA hU hT) passageUnitary (extrasτ G T' hZ)
    (extrasτ_monoidal G T' hZ) hτu N iN (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter
      T')) Ssym.fib))) (show _root_.Group (InvertibleLabel (Karoubi (Opened (centralImage
        (G.paletteGrades.evenCenter T')) Ssym.fib))) from inferInstance) S hr hlabel hsa htw
      (Ssym.dim (stateNeutralEven hsa htw))
    (Ssym.basis (stateNeutralEven hsa htw)) hb hC
  have Zb := Classical.choice (nonempty_evenBlocks (coordAlgebra hFr hUn))
  note_app hPP := (@Palette.stateNeutralCut_pointsPass _ _ _ _ _ _ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) _
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) _ _ Kc hG char D₁ G) iR iI T'
    monodromy Ssym hZ hsa htw (G.paletteGrades.evenDagger T' paletteDagger) (daggerFibreOfUnitaryCoordinates (G.paletteGrades.evenDagger T' paletteDagger)
    (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀
      hrh₀ hW₀) Kc hG char)) (centralImage (extrasJ G T' hZ)) Ssym.fib
    Ssym.basis fibreAdjoint fibreTensor fibreUnit hA hU hT) passageUnitary N iN
    (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))) (show _root_.Group
      (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))) from inferInstance) S
      (Ssym.dim (stateNeutralEven hsa htw)) (Ssym.basis (stateNeutralEven hsa htw)) hb
  have hPt := hPP (fun _ => rfl)
  have hv := Palette.statePalette_vacuum_one (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag
    scale frt hr₀ hrh₀ hW₀) Kc hG char D₁ G hK hlabel
  have hpz := Palette.stateNeutral_pzScale (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale
    frt hr₀ hrh₀ hW₀) Kc hG char G hlabel
  have hd := Palette.stateGrades_d (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀
    hrh₀ hW₀) Kc hG char G hlabel
  note_app hcup := (@Palette.stateCut_cupA_standard _ _ _ _ _ _ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) _
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) _ _ Kc hG char D₁ G) iR iI T' monodromy
    Ssym (extrasJ G T' hZ) (extrasJBraided G T' hZ) passageUnitary (extrasτ G T' hZ) (extrasτ_monoidal G T' hZ) hfib
    Ssym.dim Ssym.basis fibreAdjoint fibreTensor fibreUnit hA hU hT N iN S hpair letter fin hτu hpassF sq hS hL squares
  note_app hF := (@plainFacts_neutral _ _ _ _ _ _ _ _ _ _ _ _ _ Kc hG char D₁ G hK) iR iI T' monodromy Ssym
    (extrasJ G T' hZ) (extrasJBraided G T' hZ) (G.paletteGrades.evenDagger T' paletteDagger) (daggerFibreOfUnitaryCoordinates (G.paletteGrades.evenDagger T' paletteDagger)
    (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀
      hrh₀ hW₀) Kc hG char)) (centralImage (extrasJ G T' hZ)) Ssym.fib
    Ssym.basis fibreAdjoint fibreTensor fibreUnit hA hU hT)
    passageUnitary (extrasτ G T' hZ) (extrasτ_monoidal G T' hZ) hτu N iN S hr hlabel hv hpz hsa htw (Ssym.dim
      (stateNeutralEven hsa htw))
    (Ssym.basis (stateNeutralEven hsa htw)) hb hC Zb squares hd hPt
  kernel_exact_at_goal (And.intro (GivenCup.exists_coordinates hF) hcup)

end Opening

end SymPlGH.Paper.PlainCut

