module

public import SymPlGH.Paper.Section17PlainCutOpeningHolds
public import SymPlGH.Paper.Section17BlockSizeAtCut
public import SymPlGH.Paper.Section17EdgeAtCutUniform

/-!
# Lemmas 17.18, 17.19 and 17.20 as printed

Lemma 17.16(b): the kernel of the map of the simple wires onto the grading group is trivial (the plain case) or
`{1, ε₀}` (the fermionic case). `lemma_17_18_printed`, `lemma_17_19_printed`, `lemma_17_20_printed`: the plain case,
where the coordinates of the plain case exist at every plain opening datum (`plainCoordsAtOpening_holds`) and the
lemmas hold in them (`lemma_17_18_plain`, `lemma_17_19_plain`, `lemma_17_20_plain`), and the fermionic case at every
braided cut fermion (`adjoint_of_zero_algebra_at`, `block_size_uniform_at`, `edge_summands_uniform_at`).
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


/-! ## The lemmas as printed -/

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

/-- **Lemma 17.18 as printed, in both cases of Lemma 17.16(b).** At every presentation with a nonzero moment at an odd
degree: in the plain case (trivial kernel) the coordinates of the plain case exist at the cut of every plain opening
datum (`PlainCoordsAtOpening`), and in these coordinates, at every face label `a`, the clauses (i)–(iv) hold on the
coordinate space `𝒜₀^a` (`lemma_17_18_plain`); in the fermionic case (kernel `{1, ε₀}`), at every braided cut fermion
and every set of super points of the neutral sector, the shared data of the records exist with the clauses (i)–(iv)
at their fibres (`adjoint_of_zero_algebra_at`). -/
theorem lemma_17_18_printed :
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
      PlainFacts R Pl u sN laws hn Zb K → ∀ a : Lab,
        SymPlGH.Paper.Section17AdjointCut.AdjointClauses (R.regularFibre Pl) (Palette.stateMulA (Pd) (Wd))
            (Palette.stateUnitA (Pd) (Wd)) a ((R.regularFibre Pl).map (Palette.stateVacPin (Pd) (Wd)) a a) ∧
          ∀ v : (R.regularFibre Pl).Idx (.letter (some CompiledLetter.even)) a a → ℂ,
            (R.regularFibre Pl).map (Palette.stateVacPin (Pd) (Wd)) a a *ᵥ v = v →
            (R.regularFibre Pl).map (SymPlGH.Paper.Section17.closeRight (Palette.stateCupA (Pd) (Wd))
              (Palette.stateLetterCross (Pd) (Wd) (some CompiledLetter.even) (some CompiledLetter.even))) a a *ᵥ v =
              v) ∧
    CutFermionSharedG (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@SymPlGH.Paper.Section17AdjointCut.AtCut.AdjointShared q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) := by
  refine ⟨plainCoordsAtOpening_holds Lf hdiag scale frt hr₀ hrh₀ hW₀, ?_,
    SymPlGH.Paper.Section17AdjointCut.AtCut.adjoint_of_zero_algebra_at_core Lf hdiag scale frt hr₀ hrh₀ hW₀⟩
  intro Q _ _ _ _ _ _ d R _ Lab _ _ Pl n u sN Mp ev laws hn Zb K hF
  exact lemma_17_18_plain hF

/-- **Lemma 17.19 as printed, in both cases of Lemma 17.16(b).** In the plain case the coordinates of the plain case
exist at the cut of every plain opening datum, and in these coordinates the summands of `𝒜₀`, of one dimension `K`,
are matrix algebras with a diagonal parity or Clifford summands, with the inner product `n Tr(x* y)`, and the
projection `Π` onto the span of their units and the product restricted to its range are maps of the scalar calculus
(`lemma_17_19_plain`); in the fermionic case, at every braided cut fermion and every set of super points, the shared
data of the records with Lemma 17.19 at their fibres (`block_size_uniform_at`). -/
theorem lemma_17_19_printed :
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
    (∃ (μ' B : ℕ) (U : FinSuperStarAlgebra.SuperDiagonalUnits (coordAlgebra laws hn) Zb B), (μ' = 1 ∨ μ' = 2) ∧
      0 < B ∧ (∀ l, Zb.k l = μ' * B ^ 2) ∧
      (μ' = 1 → ∀ l p x, (coordAlgebra laws hn).γ *ᵥ x = -x →
        (coordAlgebra laws hn).mul ((coordAlgebra laws hn).mul (U.y l p) x) (U.y l p) = 0) ∧
      (μ' = 2 → ∃ c : Fin (coordAlgebra laws hn).N → ℂ, (coordAlgebra laws hn).γ *ᵥ c = -c ∧
        (coordAlgebra laws hn).Central c ∧ (coordAlgebra laws hn).mul c c = (coordAlgebra laws hn).u ∧
        (coordAlgebra laws hn).sstar c = c ∧
        ∀ l p x, (coordAlgebra laws hn).γ *ᵥ x = -x → ∃ ν : ℂ,
          (coordAlgebra laws hn).mul ((coordAlgebra laws hn).mul (U.y l p) x) (U.y l p) =
            ν • (coordAlgebra laws hn).mul (U.y l p) c)) ∧
    (∃ (n' : ℕ) (t sz : Fin Zb.r → ℕ)
        (S : ∀ l, Fin (t l) → SymPlGH.Paper.Section17.MatrixSummand (coordAlgebra laws hn) (sz l)),
      (∀ l, sz l = n') ∧ (∀ l, SymPlGH.Paper.Section17.BlockType (Zb.z l) (S l) K) ∧
      (∀ l, ∑ i, (S l i).unit = Zb.z l) ∧ ∑ l, ∑ i, (S l i).unit = (coordAlgebra laws hn).u ∧
      (∀ l i i', (coordAlgebra laws hn).mul (S l i).unit (S l i').unit = if i = i' then (S l i).unit else 0) ∧
      (∀ l i (X : Matrix (Fin (sz l)) (Fin (sz l)) ℂ),
        SymPlGH.Paper.EdgeCalculus.cupDagger (coordAlgebra laws hn) ((S l i).c *ᵥ matCoords X) =
          (S l i).c *ᵥ matCoords Xᴴ) ∧
      (∀ l i (X Y : Matrix (Fin (sz l)) (Fin (sz l)) ℂ),
        FinSuperStarAlgebra.inner ((S l i).c *ᵥ matCoords X) ((S l i).c *ᵥ matCoords Y) =
          (n' : ℂ) * (Xᴴ * Y).trace) ∧
      ∀ l i (X : Matrix (Fin (sz l)) (Fin (sz l)) ℂ),
        FinSuperStarAlgebra.inner (coordAlgebra laws hn).u ((S l i).c *ᵥ matCoords X) = (n' : ℂ) * X.trace) ∧
    (LinearMap.IsProj (Submodule.span ℂ (Set.range Zb.z)) (Matrix.toLin' (coordAlgebra laws hn).sep) ∧
      (coordAlgebra laws hn).sepᴴ = (coordAlgebra laws hn).sep) ∧
    (∀ a z, (R.regularFibre Pl).map (SymPlGH.Paper.BlockSizeCalculus.projHat sN (Palette.stateMulA (Pd) (Wd))
        (Palette.stateUnitA (Pd) (Wd)) (Palette.stateVacPin (Pd) (Wd))
        (Palette.stateLetterCross (Pd) (Wd) (some CompiledLetter.even) (some CompiledLetter.even))) a a *ᵥ
          plainComp Pl R u sN z a = plainComp Pl R u sN ((coordAlgebra laws hn).sep *ᵥ z) a) ∧
    (∀ a b, a ≠ b → (R.regularFibre Pl).map (SymPlGH.Paper.BlockSizeCalculus.projHat sN
        (Palette.stateMulA (Pd) (Wd)) (Palette.stateUnitA (Pd) (Wd)) (Palette.stateVacPin (Pd) (Wd))
        (Palette.stateLetterCross (Pd) (Wd) (some CompiledLetter.even) (some CompiledLetter.even))) a b = 0) ∧
    (∀ x y, (coordAlgebra laws hn).sep *ᵥ (coordAlgebra laws hn).mul ((coordAlgebra laws hn).sep *ᵥ x)
        ((coordAlgebra laws hn).sep *ᵥ y) =
      (coordAlgebra laws hn).mul ((coordAlgebra laws hn).sep *ᵥ x) ((coordAlgebra laws hn).sep *ᵥ y)) ∧
    (∀ a x y, (R.regularFibre Pl).map (SymPlGH.Paper.BlockSizeCalculus.prodHat sN (Palette.stateMulA (Pd) (Wd))
        (Palette.stateUnitA (Pd) (Wd)) (Palette.stateVacPin (Pd) (Wd))
        (Palette.stateLetterCross (Pd) (Wd) (some CompiledLetter.even) (some CompiledLetter.even))) a a *ᵥ
        ((R.regularFibre Pl).J _ _ a a *ᵥ relTensorVec a (plainComp Pl R u sN x a) (plainComp Pl R u sN y a)) =
      plainComp Pl R u sN ((coordAlgebra laws hn).mul ((coordAlgebra laws hn).sep *ᵥ x)
        ((coordAlgebra laws hn).sep *ᵥ y)) a)) ∧
    CutFermionSharedGU (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@SymPlGH.Paper.Section17BlockSizeCut.BlockSizeShared q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) := by
  refine ⟨plainCoordsAtOpening_holds Lf hdiag scale frt hr₀ hrh₀ hW₀, ?_,
    SymPlGH.Paper.Section17BlockSizeCut.block_size_uniform_at_core Lf hdiag scale frt hr₀ hrh₀ hW₀⟩
  intro Q _ _ _ _ _ _ d R _ Lab _ _ Pl n u sN Mp ev laws hn Zb K hF
  exact lemma_17_19_plain hF

/-- **Lemma 17.20 as printed, in both cases of Lemma 17.16(b).** In the plain case the coordinates of the plain case
exist at the cut of every plain opening datum, and in these coordinates, at every datum of the palette of the record
at the cut, every record field, every odd letter and every face label, the maps `φ` and `φ'` of the edge with the
clause on the summands, `1 ⊗ φ` and `1 ⊗ φ'` in the calculus and the right action in the coordinates
(`lemma_17_20_plain`); in the fermionic case, at every braided cut fermion and every set of super points, the shared
data of the records with Lemma 17.20 and its clause on the summands at their fibres (`edge_summands_uniform_at`). -/
theorem lemma_17_20_printed :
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
      (@SymPlGH.Paper.EdgeCut.EdgeSummandsShared q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) := by
  refine ⟨plainCoordsAtOpening_holds Lf hdiag scale frt hr₀ hrh₀ hW₀, ?_,
    SymPlGH.Paper.EdgeCut.edge_summands_uniform_at Lf hdiag scale frt hr₀ hrh₀ hW₀⟩
  intro Q _ _ _ _ _ _ d R _ Lab _ _ Pl n u sN Mp ev laws hn Zb K hF
  exact lemma_17_20_plain hF

end Printed

end SymPlGH.Paper.PlainCut
