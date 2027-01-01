module

public import SymPlGH.Paper.Section17PlainCutLemmas

/-!
# Lemma 17.20 (the edge), as printed

`sourceRight_offDiag_full`: Lemma 17.20 in both cases of Lemma 17.16(b), at every presentation with a nonzero moment at
an odd degree. In the plain case the coordinates of the plain case exist at the cut of every plain opening datum, and in
these coordinates, at every datum of the palette of the record at the cut, every record field, every odd letter and
every face label: the linear maps `φ` and `φ'` of the edge (the edge preceded by the right action of `x` is the edge
followed by the left action of `φ(x)`, and with the sides exchanged for `φ'`), preserving the parities, reversing
products with the sign of two odd elements, carrying the unit to the unit; for every summand `k` with unit `η_k`,
`x ↦ η_k φ(x)` an isomorphism from exactly one summand onto `k` reversing products and zero on the other summands,
likewise for `φ'`; `1 ⊗ φ` and `1 ⊗ φ'` maps of the calculus carrying the unit to the unit with
`φ ∇ = ∇ (φ ⊗ φ) P_{𝒜₀𝒜₀}`; and the right action in the coordinates. In the fermionic case, at every braided cut
fermion and every set of super points, the shared data of the records with these clauses at their fibres.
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


section Printed

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]

set_option hygiene false in
local notation "Pd" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "Wd" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

/-- **Lemma 17.20 (the edge), as printed, in both cases of Lemma 17.16(b).** In the plain case the coordinates of the
plain case exist at the cut of every plain opening datum (`PlainCoordsAtOpening`), and in these coordinates, at every
datum of the palette of the record at the cut, every record field, every odd letter and every face label, the maps `φ`
and `φ'` of the edge with their parity, unit and signed reversal of products, the clause on the summands, `1 ⊗ φ` and
`1 ⊗ φ'` in the calculus, and the right action in the coordinates (`EdgePlainAt`); in the fermionic case, at every
braided cut fermion and every set of super points, the shared data of the records with these clauses and the clause on
the summands at their fibres (`EdgeSummandsShared`). -/
theorem sourceRight_offDiag_full :
    PlainCoordsAtOpening Lf hdiag scale frt hr₀ hrh₀ hW₀ ∧
    (∀ {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q] [MonoidalPreadditive Q]
      [MonoidalLinear ℂ Q] {d : MonoidalDagger Q} (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
        (statePalette (Pd) (Wd))) [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
      {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab) {n : ℕ}
      (u : Fin n → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
        R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) (sN : ℂ)
      {Mp : Matrix (Fin n) (Fin n × Fin n) ℂ} {ev : Fin n → ℂ}
      (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
      (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = n) (Zb : (coordAlgebra laws hn).EvenBlocks) (K : ℕ),
      PlainFacts R Pl u sN laws hn Zb K →
      ∀ (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (_ : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
        {extra : Finset ℂ} (Rf : PhysRecordField P (physCover (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) extra))
        (o : Bool) (h : Palette.RoleParity (physRoleOf (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) Rf
          ((physRoles (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) Rf).coupon (.edge o)))) (y : Lab),
        EdgePlainAt pd R Pl o Rf h (Palette.stateVacPin (Pd) (Wd)) (plainCutPts pd R u) sN Zb y) ∧
    CutFermionSharedGU (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@SymPlGH.Paper.EdgeCut.EdgeSummandsShared q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) :=
  lemma_17_20_printed Lf hdiag scale frt hr₀ hrh₀ hW₀

end Printed

end SymPlGH.Paper.PlainCut
