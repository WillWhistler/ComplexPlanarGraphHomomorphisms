module

public import SymPlGH.Paper.Section17ReaderAdjOpened
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreAtDatum

/-! # The actual compressed odd reader is Hermitian. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading cutReadProj statePalette
  recordZReadA recordZReadA_real recordZReadVac recordZReadVac_real readANorm recordZPointsA recordZPointsOf PointsOrth
  MulCoords UnitCoords GradeTagsA GradedMulR statePinA unitReadA productPoints stateCodeVacuum GradeFactorsA)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
variable {D m : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
    (R.w (Word.letter (none : PLetter Lf.period))) D)
  (z : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
  (zr : ∀ i, z i ≫ R.G pd.Z.proj = z i)
  (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G pd.Z.proj)

open scoped Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 4000000 in
/-- The two odd readers are positive compressions, and the line reader has
real scalar components. These statements pass to the palette used at the cut. -/
theorem cutOpenedAdj_of_psd
    (cA cX : ℂ) {t₀ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum _ _) = O₀.pt t₀) {cZ : ℂ} (hcZ : cZ ≠ 0)
    (hzu : ∀ i, unitReadA _ _ R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = cZ • 𝟙 _)
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z cA cX (cZ * cZ * ((m : ℂ) * m))⁻¹
      ((compiledLetterIdx Lf.period).symm x))
    (hodd : ∀ (o : Bool) (w : Fin (D * (m * m))) (a b : Lab),
      (codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsOf pd.Z R O₀ z zr zo zs)
        (barePlain _)) (Palette.recordZReadXH _ _ pd.Z o cX) a b w).PosSemidef) :
    CutOpenedAdj pd R Pl (recordZPointsOf pd.Z R O₀ z zr zo zs) := by
  let O := recordZPointsOf pd.Z R O₀ z zr zo zs
  let cV := (cZ * cZ * ((m : ℂ) * m))⁻¹
  have ht : ∀ (y : CompiledLetter Lf.period), y ≠ .even →
      ∀ (hB : cutRQc _ _ pd.Z cA cX cV y ∈ (cutPalB pd).homSpan (.letter (some y))
        (.tensor (.letter none) (.letter (some y)))) (w : Fin (D * (m * m))) (a b : Lab),
      (codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b w)ᴴ = codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b w := by
    intro y hy hB w a b
    rw [cutCodeFibre_comp_record pd R Pl O (barePlain _) _ hB
      (cutRQc_real _ _ pd.Z cA cX cV y).mem a b w]
    cases y with
    | even => exact absurd rfl hy
    | odd o => exact (hodd o w a b).isHermitian.eq
    | line r s =>
      have hh := Palette.recordZReadVac_pinned pd.Z R O₀ z (.line r s) zr zo zs hvac hcZ hzu w
      rw [GeneratedReading.codeCompOf_openedCodeFibre]
      change ((recordZReading pd.Z R).fibreMor Pl
        ((recordZReading pd.Z R).pinned O (Palette.recordZReadVacH _ _ pd.Z (.line r s) cV) w) a b)ᴴ = _
      erw [hh, GeneratedReading.fibreMor_smul, GeneratedReading.fibreMor_id]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      split_ifs <;> simp
  intro x hx v a b
  have hB := pd.RQ_memB x
  rw [h_rq] at hB
  have e : (⟨pd.RQ x, pd.RQ_memB x⟩ : (cutPalB pd).homSpan _ _) = ⟨_, hB⟩ := Subtype.ext (h_rq _)
  rw [e]
  exact ht _ (fun h => hx (((compiledLetterIdx Lf.period).apply_symm_apply x).symm.trans
    (congrArg (compiledLetterIdx Lf.period) h))) hB v a b

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
