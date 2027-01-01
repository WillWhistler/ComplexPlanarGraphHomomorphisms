module

public import SymPlGH.Paper.Section17PlainCutSel
public import SymPlGH.Paper.Section17PlainCutPoints
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordsAtOpening

/-!
# Lemmas 17.18, 17.19 and 17.20 in the coordinates of the plain case

Lemma 17.16(b): the kernel of the map of the simple wires onto the grading group is trivial (the plain case) or
`{1, ε₀}` (the fermionic case). In the plain case the coordinates of Lemma 17.16 are orthonormal points of the even
neutral sector at the cut, with the coordinate algebra of their product and unit, of trivial parity (`PlainFacts`).

* `lemma_17_18_plain`, `lemma_17_19_plain`, `lemma_17_20_plain`: the three lemmas in the coordinates of the plain case.
* `plainFacts_neutral`: the coordinates at the cut of the palette with the extras in the plain case.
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


/-! ## The coordinates of the plain case and the lemmas in them -/

section Facts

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
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  {n : ℕ} (u : Fin n → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) (sN : ℂ)
  {Mp : Matrix (Fin n) (Fin n × Fin n) ℂ} {ev : Fin n → ℂ}
  (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1) (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = n)
  (Zb : (coordAlgebra laws hn).EvenBlocks) (K : ℕ)

set_option hygiene false in
local notation "PD" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "PW" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "dK" => DaggerKaroubi.monoidalDagger d

/-- **The coordinates of Lemma 17.16 in the plain case**: orthonormal points `u` of the strand, of trivial parity,
carrying the product and the unit of the coordinate algebra `coordAlgebra laws hn` (the product `sN Mp`, the unit
`sN⁻¹ ev`), whose span is closed under the read product and contains the read unit, resolving the vacuum pin, passing
the crossings literally, a standard cup of the strand on the regular fibre over the labels, and the blocks of the
coordinate algebra (the summands of `𝒜₀`) of one nonzero dimension `K`. -/
def PlainFacts : Prop :=
  sN ≠ 0 ∧ Palette.PointsOrth R u ∧ Palette.MulCoords R u Mp ∧ Palette.UnitCoords R u ev ∧
    (pointsProj (dK) u ⊗ₘ pointsProj (dK) u) ≫ Palette.mulReadA (PD) (PW) R ≫ pointsProj (dK) u =
      (pointsProj (dK) u ⊗ₘ pointsProj (dK) u) ≫ Palette.mulReadA (PD) (PW) R ∧
    Palette.unitReadA (PD) (PW) R ≫ pointsProj (dK) u = Palette.unitReadA (PD) (PW) R ∧
    R.G (Palette.stateVacPin (PD) (PW)) = pointsProj (dK) u ∧ Palette.PointsPass R u ∧
    CupStandard (R.regularFibre Pl) (Palette.stateCupA (PD) (PW)) ∧ K ≠ 0 ∧ ∀ l, Zb.k l = K

variable {R Pl u sN laws hn Zb K}

theorem PlainFacts.prod (hF : PlainFacts R Pl u sN laws hn Zb K) (x y : Fin n → ℂ) :
    (λ_ (𝟙_ _)).inv ≫ (coordPt u (sN • x) ⊗ₘ coordPt u (sN • y)) ≫ R.pointMul (Palette.stateMulA (PD) (PW)) =
      coordPt u (sN • (coordAlgebra laws hn).mul x y) := by
  obtain ⟨-, horth, hmul, -, hNmul, -⟩ := hF
  have e := Palette.prodStates_coordPt horth hmul hNmul (sN • x) (sN • y)
  refine e.trans (congrArg (coordPt u) ?_)
  change Mp *ᵥ vecTensor (sN • x) (sN • y) = sN • ((sN • Mp) *ᵥ vecTensor x y)
  rw [vecTensor_smul_left, vecTensor_smul_right, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.smul_mulVec,
    smul_smul]

theorem PlainFacts.unit (hF : PlainFacts R Pl u sN laws hn Zb K) :
    R.e₀.inv ≫ R.G (Palette.stateUnitA (PD) (PW)) = coordPt u (sN • (coordAlgebra laws hn).u) := by
  obtain ⟨hsN, horth, -, hunit, -, hNunit, -⟩ := hF
  have e := Palette.unitReadA_eq_coordPt horth hunit hNunit
  refine e.trans (congrArg (coordPt u) ?_)
  change ev = sN • (sN⁻¹ • ev)
  rw [smul_smul, mul_inv_cancel₀ hsN, one_smul]

/-- **Lemma 17.18 in the coordinates of the plain case**: at every face label `a`, on `𝒜₀^a` (the range of the fibre
of the vacuum pin at `(a, a)`) with the product and the unit of the strand and the inner product of the coordinates,
the clauses (ii)–(iv) (`AdjointClauses`), and (i): the parity is trivial, and it is the coordinates of the passage of
the strand through itself closed on the right by the cup of the strand, a map of the scalar calculus. -/
theorem lemma_17_18_plain (hF : PlainFacts R Pl u sN laws hn Zb K) (a : Lab) :
    SymPlGH.Paper.Section17AdjointCut.AdjointClauses (R.regularFibre Pl) (Palette.stateMulA (PD) (PW))
        (Palette.stateUnitA (PD) (PW)) a ((R.regularFibre Pl).map (Palette.stateVacPin (PD) (PW)) a a) ∧
      ∀ v : (R.regularFibre Pl).Idx (.letter (some CompiledLetter.even)) a a → ℂ,
        (R.regularFibre Pl).map (Palette.stateVacPin (PD) (PW)) a a *ᵥ v = v →
        (R.regularFibre Pl).map (SymPlGH.Paper.Section17.closeRight (Palette.stateCupA (PD) (PW))
          (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some CompiledLetter.even))) a a *ᵥ v = v := by
  have hprod := hF.prod
  have hη := hF.unit
  obtain ⟨hsN, horth, -, -, -, -, hQ, hpass, hcup, -⟩ := hF
  exact adjoint_of_zero_algebra_plain (A := coordAlgebra laws hn) Pl R (Palette.stateMulA (PD) (PW))
    (Palette.stateUnitA (PD) (PW)) (Palette.stateVacPin (PD) (PW))
    (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some CompiledLetter.even))
    horth hQ hprod hη hsN (fun i => hpass (some CompiledLetter.even) i) _ hcup a

/-- **Lemma 17.19 in the coordinates of the plain case**: the summands of `𝒜₀` (the blocks of the coordinate algebra,
of the one dimension `K`) are matrix algebras with a diagonal parity, or Clifford summands, of one size; on the full
matrix algebras `Mat_n(ℂ)` into which they split, with `x ↦ x†` the adjoint of matrices, `⟨x, y⟩ = n Tr(x* y)` and
`⟨u, x⟩ = n Tr(x)`; the separability operator is the orthogonal projection `Π` onto the span of the units of the
summands, and `Π` and the product restricted to its range are maps of the scalar calculus (`projHat`, `prodHat`), with
the coordinates `Π` at every face label and zero between different face labels. -/
theorem lemma_17_19_plain (hF : PlainFacts R Pl u sN laws hn Zb K) :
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
    (∀ a z, (R.regularFibre Pl).map (SymPlGH.Paper.BlockSizeCalculus.projHat sN (Palette.stateMulA (PD) (PW))
        (Palette.stateUnitA (PD) (PW)) (Palette.stateVacPin (PD) (PW))
        (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some CompiledLetter.even))) a a *ᵥ
          plainComp Pl R u sN z a = plainComp Pl R u sN ((coordAlgebra laws hn).sep *ᵥ z) a) ∧
    (∀ a b, a ≠ b → (R.regularFibre Pl).map (SymPlGH.Paper.BlockSizeCalculus.projHat sN
        (Palette.stateMulA (PD) (PW)) (Palette.stateUnitA (PD) (PW)) (Palette.stateVacPin (PD) (PW))
        (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some CompiledLetter.even))) a b = 0) ∧
    (∀ x y, (coordAlgebra laws hn).sep *ᵥ (coordAlgebra laws hn).mul ((coordAlgebra laws hn).sep *ᵥ x)
        ((coordAlgebra laws hn).sep *ᵥ y) =
      (coordAlgebra laws hn).mul ((coordAlgebra laws hn).sep *ᵥ x) ((coordAlgebra laws hn).sep *ᵥ y)) ∧
    (∀ a x y, (R.regularFibre Pl).map (SymPlGH.Paper.BlockSizeCalculus.prodHat sN (Palette.stateMulA (PD) (PW))
        (Palette.stateUnitA (PD) (PW)) (Palette.stateVacPin (PD) (PW))
        (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some CompiledLetter.even))) a a *ᵥ
        ((R.regularFibre Pl).J _ _ a a *ᵥ relTensorVec a (plainComp Pl R u sN x a) (plainComp Pl R u sN y a)) =
      plainComp Pl R u sN ((coordAlgebra laws hn).mul ((coordAlgebra laws hn).sep *ᵥ x)
        ((coordAlgebra laws hn).sep *ᵥ y)) a) := by
  have hprod := hF.prod
  have hη := hF.unit
  obtain ⟨hsN, horth, -, -, -, -, hQ, hpass, -, -, hK⟩ := hF
  exact block_size_plain (A := coordAlgebra laws hn) Pl R (Palette.stateMulA (PD) (PW)) (Palette.stateUnitA (PD) (PW))
    (Palette.stateVacPin (PD) (PW))
    (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some CompiledLetter.even))
    horth hQ hprod hη hsN (fun i => hpass (some CompiledLetter.even) i) rfl (coordAlgebra_special laws hn) Zb hK

/-- **Lemma 17.20 in the coordinates of the plain case**: at every datum of the palette of the record at the cut
(with its read projections), every record field, every odd letter `o` and every face label `y`, in the coordinates
of the points read in the range of the strand (`plainCutPts`): the maps `φ` and `φ'` of the edge with their clause
on the summands, `1 ⊗ φ` and `1 ⊗ φ'` in the calculus, and the right action in the coordinates (`EdgePlainAt`). -/
theorem lemma_17_20_plain (hF : PlainFacts R Pl u sN laws hn Zb K)
    (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    {extra : Finset ℂ} (Rf : PhysRecordField P (physCover (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) extra))
    (o : Bool) (h : Palette.RoleParity (physRoleOf (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) Rf
      ((physRoles (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) Rf).coupon (.edge o)))) (y : Lab) :
    EdgePlainAt pd R Pl o Rf h (Palette.stateVacPin (PD) (PW)) (plainCutPts pd R u) sN Zb y := by
  obtain ⟨hsN, horth, hmul, hunit, hNmul, hNunit, hQ, hpass, -, -, hK⟩ := hF
  exact edge_plain (A := coordAlgebra laws hn) pd hRP R Pl o Rf h (Palette.stateVacPin (PD) (PW))
    (Palette.stateVacPin_host (PD) (PW)) (plainCutPts pd R u) sN
    (fun i j => plainCutPoints_orth pd horth i j) (plainCutPoints_proj pd _ hQ)
    (fun x y => plainCutPoints_mul pd laws hn Rf horth hmul hNmul x y)
    (plainCutPoints_unit pd laws hn Rf horth hunit hNunit hsN) hsN (plainCutPoints_γ laws hn)
    (fun i => plainCutPoints_passes pd hpass o i) (coordAlgebra_special laws hn) Zb hK
    (fun i => plainCutPoints_passesA pd hpass i) y

end Facts

section Given

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  {n : ℕ} (u : Fin n → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) (sN : ℂ)
  {Mp : Matrix (Fin n) (Fin n × Fin n) ℂ} {ev : Fin n → ℂ}
  (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1) (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = n)
  (Zb : (coordAlgebra laws hn).EvenBlocks) (K : ℕ)

/-- **The coordinates of the plain case at every standard cup**: for every finiteness of the Hom spaces and all
pointed labels over which the cup of the strand is standard, the points are the coordinates of the plain case. -/
abbrev GivenCup : Prop :=
  ∀ [F : ∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] {T : Type} [Fintype T]
    [DecidableEq T] (W : PointedLabels (DaggerKaroubi.monoidalDagger d) T),
    CupStandard (R.regularFibre W) (Palette.stateCupA (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)) → PlainFacts R W u sN laws hn Zb K

end Given

section Link

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Pd SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Wd

variable {Φ : TypedFamily (liftAlph Lf (Pd).hdiag (Pd).frt)} {Kin : SymPlGH.Evaluation.Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra Pd Wd) (t := lineExtraMat Pd Wd)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra Pd Wd) (lineExtraMat Pd Wd) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra Pd Wd) (lineExtraMat Pd Wd) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph Lf (Pd).hdiag (Pd).frt))

variable (G : Kc.OpenedGrades (stateDatum Pd Wd Kc hG char)) (hK : Kin.code = codePK (Pd).atoms)
  [RigidCategory (UnitPalette (stateDatum Pd Wd Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum Pd Wd Kc hG char))]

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

variable {T' : G.paletteGrades.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : UnitPalette (stateDatum Pd Wd Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
  (Ssym : SymmetryInput G.paletteGrades T' monodromy)

attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

variable {J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ (stateDatum Pd Wd Kc hG char))} [J'.Braided]
  {dE : MonoidalDagger (G.paletteGrades.Even T')}
  (Kf : DaggerFibre dE (paletteDagger₂ (stateDatum Pd Wd Kc hG char)) (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum Pd Wd Kc hG char)),
    (paletteDagger₂ (stateDatum Pd Wd Kc hG char)).adjoint (centralPassage J' X Y).hom =
      (centralPassage J' X Y).inv)
  (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙
    paletteInclusion (stateDatum Pd Wd Kc hG char)) [NatTrans.IsMonoidal τ.hom]
  (hτ : ∀ X, (paletteDagger₂ (stateDatum Pd Wd Kc hG char)).adjoint (τ.hom.app X) = τ.inv.app X)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]
  (S : CompletedOrbitSelection (completedProjectionNorm N)
    (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))))

variable (hr : Kin.reader = codeReader (Pd).atoms) (hlabel : Function.Surjective G.label)
  (hvac : (statePaletteReading Pd Wd Kc hG char D₁).e₀.inv ≫
      (statePaletteReading Pd Wd Kc hG char D₁).G (stateCodeVacuum Pd Wd) =
    (statePalettePoints Pd Wd Kc hG char D₁ hK).pt (gradeIdxOne (tagGrade_bijective Pd Wd Kc hG char G hlabel)))
  (hscale : Palette.pzScale Pd * ((((Real.sqrt G.d : ℝ) : ℂ))⁻¹) ^ 20 =
    (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ)) * star (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ)))
  (hsa : (Kc.componentDagger (stateDatum Pd Wd Kc hG char)).adjoint ((G.grades.projection 1).app
      ((toComponent (stateDatum Pd Wd Kc hG char)).obj Kc.openedStrand)) =
    (G.grades.projection 1).app ((toComponent (stateDatum Pd Wd Kc hG char)).obj Kc.openedStrand))
  (htw : T'.twist.app (stateNeutralObj Pd Wd Kc hG char G hsa) = 𝟙 _)
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj (stateNeutralEven hsa htw)))
  (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ (stateNeutralEven hsa htw) ((stateNeutralEven hsa htw)ᘁ))
    (Kf.vectors.conjugate (stateNeutralEven hsa htw) (b i)) (b j) = if i = j then 1 else 0)
  (hC : cupCoord (sectorNeutralMulCoord Kf b (stateNeutralEvenMul hsa htw))
      (sectorNeutralUnitCoord Kf b (stateNeutralEvenUnit hsa htw)) *
    (cupCoord (sectorNeutralMulCoord Kf b (stateNeutralEvenMul hsa htw))
      (sectorNeutralUnitCoord Kf b (stateNeutralEvenUnit hsa htw)))ᴴ = 1)
  (Zb : (coordAlgebra (Palette.stateNeutralCut_specialDaggerFrobeniusMatrix Pd Wd Kc hG char D₁ G hK Ssym Kf
    passageUnitary τ hτ N S hr hlabel hsa htw b hb)
    (Palette.stateNeutralCut_unitNorm Pd Wd Kc hG char D₁ G hK Ssym Kf passageUnitary τ hτ N S
      hr hlabel hsa htw b hb hC)).EvenBlocks)
  (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
    ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
      (centralImage J') (paletteInclusion (stateDatum Pd Wd Kc hG char)) τ Ssym.fib)).obj x.obj))
  (hS : StructuralPointedPalette Ssym)
  (plain : ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)),
    (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
      (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
      (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).labelGrade
        (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) a = 1 → a = 1)
  (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
    ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
      g ≫ (completedProjectionNorm N).dagger.adjoint g)
  (hpair : Φ.duals.pair () = Equiv.refl _)

attribute [local irreducible] paletteInclusion in
include hK hτ hr hvac hscale hb hC Zb squares in
set_option maxHeartbeats 1700000 in
set_option linter.unusedVariables false in
/-- **The coordinates of the plain case at the cut of the palette with the extras**: when the grades have the rank of
the atoms and the points of the even neutral sector pass the crossings literally at the cut, with a standard read cup
of the strand over the roster, the points of the sector at the cut, with the coordinate algebra of their product and
unit, are the coordinates of the plain case (`PlainFacts`), the blocks having one nonzero dimension. -/
theorem plainFacts_neutral (hd : G.d = (Pd).atoms.d)
    (hpass : Palette.PointsPass (stateCutReading Pd Wd Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
        (statePaletteReading_unitDetects Pd Wd Kc hG char D₁))
      (stateCutNeutralPt Pd Wd Ssym Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
        (statePaletteReading_unitDetects Pd Wd Kc hG char D₁) (stateNeutralι D₁ τ hsa htw) b))
    :
    ∃ K : ℕ, GivenCup (stateCutReading Pd Wd Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
        (statePaletteReading_unitDetects Pd Wd Kc hG char D₁))
      (stateCutNeutralPt Pd Wd Ssym Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
        (statePaletteReading_unitDetects Pd Wd Kc hG char D₁) (stateNeutralι D₁ τ hsa htw) b)
      (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ))
      (Palette.stateNeutralCut_specialDaggerFrobeniusMatrix Pd Wd Kc hG char D₁ G hK Ssym Kf passageUnitary τ hτ N S
        hr hlabel hsa htw b hb)
      (Palette.stateNeutralCut_unitNorm Pd Wd Kc hG char D₁ G hK Ssym Kf passageUnitary τ hτ N S hr hlabel hsa htw b
        hb hC) Zb K := by
  have hpin := Palette.stateNeutralι_adjoint_comp_pin (P := Pd) (words := Wd) (Kc := Kc) (hG := hG) (char := char)
    (D₁ := D₁) (G := G) (hK := hK) (τ := τ) (hτ := hτ) (hr := hr) (hlabel := hlabel) (hsa := hsa) (htw := htw)
  have hgrL := graded_of_eq hpin.symm (Palette.stateNeutralPin_graded Pd Wd Kc hG char D₁ G hK hr hlabel)
  have hηP := unit_fixed_of_eq hpin.symm (Palette.statePalette_unitNeutral Pd Wd Kc hG char D₁ G hK hr hlabel)
  have hs₀r := Palette.star_sqrt_grades_d Pd Wd Kc hG char G
  have hs₀d : ((Real.sqrt G.d : ℝ) : ℂ) = ((Real.sqrt (Pd).atoms.d : ℝ) : ℂ) := by
    rw [hd]
  have e1 := Palette.stateNeutralι_comp_adjoint D₁ τ hτ hsa htw
  have e2 := Palette.sqrt_grades_d_ne_zero Pd Wd Kc hG char G
  have e3 := Palette.stateNeutralι_mulReadA D₁ τ hτ hsa htw
  have e4 := Palette.stateNeutralι_unitReadA D₁ τ hτ hsa htw
  have e5 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hC
  have hsN : ((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ) ≠ 0 := Palette.sqrt_card_grades_ne_zero (G := G)
  obtain ⟨horth, hQ, -, -⟩ := plainCut_sel_data (Ssym := Ssym) (Kf := Kf) (passageUnitary := passageUnitary) (N := N)
    (Sel := S) (R := statePaletteReading Pd Wd Kc hG char D₁) (hR := statePaletteReading_unitDetects Pd Wd Kc hG char D₁)
    (O := statePalettePoints Pd Wd Kc hG char D₁ hK) (squares := squares) (ιN := stateNeutralι D₁ τ hsa htw) (b := b)
    (hb := hb) (hι := e1) (hvac := hvac) (hpinP := hpin) (m₀ := stateNeutralEvenMul hsa htw) (hμ := e3)
    (η₀ := stateNeutralEvenUnit hsa htw) (hη := e4)
    (laws := Palette.stateNeutralCut_specialDaggerFrobeniusMatrix Pd Wd Kc hG char D₁ G hK Ssym Kf passageUnitary τ hτ
      N S hr hlabel hsa htw b hb)
    (hn := Palette.stateNeutralCut_unitNorm Pd Wd Kc hG char D₁ G hK Ssym Kf passageUnitary τ hτ N S hr hlabel hsa htw
      b hb hC) hgrL hηP hs₀d hsN
  obtain ⟨hmul, hunit, hNmul, hNunit⟩ := plainCut_sel_closed (Ssym := Ssym) (Kf := Kf)
    (passageUnitary := passageUnitary) (N := N) (Sel := S) (R := statePaletteReading Pd Wd Kc hG char D₁)
    (hR := statePaletteReading_unitDetects Pd Wd Kc hG char D₁) (squares := squares)
    (ιN := stateNeutralι D₁ τ hsa htw) (b := b) (hb := hb) (hι := e1) (m₀ := stateNeutralEvenMul hsa htw) (hμ := e3)
    (η₀ := stateNeutralEvenUnit hsa htw) (hη := e4) hgrL hηP
  obtain ⟨K, hK0, hK⟩ := Palette.stateCut_blockDim Pd Wd Ssym Kf passageUnitary N S
    (statePaletteReading Pd Wd Kc hG char D₁) (statePaletteReading_unitDetects Pd Wd Kc hG char D₁)
    (statePalettePoints Pd Wd Kc hG char D₁ hK) (stateNeutralι D₁ τ hsa htw) b hb e1 hvac e2 hs₀r hpin
    (stateNeutralEvenMul hsa htw) e3 (stateNeutralEvenUnit hsa htw) e4 e5 _ _ Zb hscale
    (Palette.crossFlips_of_pass hpass) hsN
  refine ⟨K, ?_⟩
  intro F T _ _ W hcup
  exact ⟨hsN, horth, hmul, hunit, hNmul, hNunit, hQ, hpass, hcup, hK0, hK⟩

end Link

end SymPlGH.Paper.PlainCut
