module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRQAtChart
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreBlocksB

/-!
# The controlled projectors of the records assembly at a chart, at block data

See Lemmas 17.27 and 17.16. At a chart of the record code
letter at the centre projection with algebraic entries, and block data of the neutral part (`CentreBlockData`), the
maps read by the assembly at the cut with the scales of the components on a typed `X` and on its dual carry the fields
of the controlled projectors without the label support of the odd components (`cutRQ_fields_at_chart_ofB`): the scales
come from the copy of the code maps of the record (`cutScales_exist_of_ops`), the fields from the block states
(`cutRQ_fields_of_blocks_ofB`).
-/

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
  recordZReadA recordZReadA_real recordZReadVac recordZReadVac_real recordZPointsOf CentreBlockData PointsOrth
  MulCoords UnitCoords GradedMulR statePinA unitReadA productPoints stateCodeVacuum GradeFactorsA)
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
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)

open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum)

section Chart

variable (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
  (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
  (hZproj : Z.proj = Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))

variable {D : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
    (R.w (Word.letter (none : PLetter Lf.period))) D)
  {k : ℕ} {u : Fin k → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ} {cg : ℂ}
  (horth : PointsOrth R u) (hmul : MulCoords R u Mp) (hunit : UnitCoords R u ev)
  (HF : GradeFactorsA _ _ R (fun t => cg • statePinA _ _ R O₀ t))
  {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
  {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
  (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) u (cg • statePinA _ _ R O₀ t₀) (Palette.mulReadA _ _ R))
  (hNunit : unitReadA _ _ R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u = unitReadA _ _ R)
  {r : ℕ} {bs zp : Fin r → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))} {cb : ℂ}
  (Bd : CentreBlockData _ _ R u bs zp cb)
  (zr : ∀ i, zp i ≫ R.G Z.proj = zp i)
  (zo : ∀ i j, zp j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zp i) = if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zp i) ≫ zp i = R.G Z.proj)

include horth hmul hunit HF hgm hl hr hP0 hNunit Bd in
/-- **The fields of the records assembly at the cut concerning the controlled projectors at a chart, at block data**,
with the maps read at the chart and the scales of the copy of the code maps of the record Lemma 17.27. -/
theorem cutRQ_fields_at_chart_ofB (hcb : cb ≠ 0) (hpu : Palette.PointsPass R u)
    (hcomm : ∀ g h, mulIdx g h = mulIdx h g) (hassoc : ∀ g h k, mulIdx (mulIdx g h) k = mulIdx g (mulIdx h k))
    (hcancel : ∀ g h k, mulIdx g k = mulIdx h k → g = h)
    (hpassA : Palette.PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even))
      (Palette.stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ} (hc : c ≠ 0) (hadd : Palette.AddPassLiteral _ _ R O₀ c mulIdx) {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    (hpin : ∀ g, R.pinned O₀ (Palette.stateReadA _ _) g = a • gr g) (htotal : ∑ g, gr g = 𝟙 _)
    {t₁ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum _ _) = O₀.pt t₁) {cZ : ℂ} (hcZ : cZ ≠ 0)
    (hzu : ∀ i, unitReadA _ _ R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zp i) = cZ • 𝟙 _)
    (hm : r ≠ 0)
    (Q₀ : (statePalette _ _).homSpan (Word.letter (some CompiledLetter.even : PLetter Lf.period))
      (Word.letter (some CompiledLetter.even : PLetter Lf.period)))
    (hQ : Palette.hostA _ _ Q₀ = (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).atoms.P
      (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).atoms.vac)
    (hQ₀ : R.G Q₀ = cg • statePinA _ _ R O₀ t₀)
    {B : ℕ} (f : Fin r → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (y : Fin r → Fin B → Fin B → Fin k → ℂ) (hf : ∀ i p q, f i p q = coordPt u (y i p q))
    (hblk : ∀ l, ∑ p, f l p p = bs l)
    (hgr : ∀ g g', gr g ≫ gr g' = if g = g' then gr g else 0)
    (hadj : ∀ g, (DaggerKaroubi.monoidalDagger d).adjoint (gr g) = gr g)
    (hidem : (Palette.statePZ _ _).1 * (Palette.statePZ _ _).1 =
      (Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).1)
    {cCopy cC : ℂ} (cCounit : ℂ) (hcc : cCopy * (cC * cC) = 1) (hcCopy : cCopy ∈ algNum)
    (hKK : Palette.CodePassLiteral _ _ R O₀)
    (hlet : ∀ y, Palette.PassLiteral _ _ R O₀ (.letter (some y)) (Palette.stateCodePassage _ _ (.letter (some y))))
    (hcopy : Palette.CopyPassLiteral _ _ R O₀)
    (zc : ∀ i, zp i ≫ (DaggerKaroubi.monoidalDagger d).adjoint (R.G (Palette.stateMulA _ _)) ≫
      (R.e (Word.letter (some CompiledLetter.even)) (Word.letter (some CompiledLetter.even))).hom ≫
      (R.G Z.proj ⊗ₘ R.G Z.proj) ≫
      (R.e (Word.letter (some CompiledLetter.even)) (Word.letter (some CompiledLetter.even))).inv =
        cC • R.tensorPoint (zp i) (zp i))
    (hcA : Palette.readBNorm cg cb ∈ algNum) (hcX : Palette.readXNorm c a cb ∈ algNum)
    (hcV : (cZ * cZ * ((r : ℂ) * r))⁻¹ ∈ algNum) :
    ∃ sT sF : ℂ, sT ≠ 0 ∧ sF ≠ 0 ∧ IsAlgebraic ℚ sT ∧ IsAlgebraic ℚ sF ∧
      CutRQFieldsB (Dp := D * (r * r))
        (cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZproj cCopy cCounit (Palette.readBNorm cg cb)
          (Palette.readXNorm c a cb) (cZ * cZ * ((r : ℂ) * r))⁻¹
          (cutScaleOf sT sF)) R Pl (recordZPointsOf Z R O₀ zp zr zo zs) f
        (fun v : Fin (D * (r * r)) => finProdFinEquiv.symm (finProdFinEquiv.symm v).2) := by
  have hbx : ∀ i, bs i ≫ (cg • statePinA _ _ R O₀ t₀) = bs i := fun i => by
    obtain ⟨x, hx⟩ := Bd.coord i
    rw [hx]
    exact hP0.coordPt x
  have hbp : ∀ i (o : Bool), R.PointPasses (bs i)
      (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some (CompiledLetter.odd o)))) := fun i o => by
    obtain ⟨x, hx⟩ := Bd.coord i
    rw [hx]
    exact Palette.coordPt_passes hpu x _
  have hzx : ∀ i, ∃ x : Fin k → ℂ, zp i = coordPt u x := fun i => by
    obtain ⟨x, hx⟩ := Bd.coord i
    refine ⟨cb⁻¹ • x, ?_⟩
    rw [map_smul, ← hx, Bd.smul i, smul_smul, inv_mul_cancel₀ hcb, one_smul]
  have hzp : ∀ b i, R.PointPasses (zp i) (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) b)) :=
    fun b i => by
      obtain ⟨x, hx⟩ := hzx i
      rw [hx]
      exact Palette.coordPt_passes hpu x _
  have hacts := fun
      (o : Bool) k i => Palette.pinned_readX_comm_acts_ofF _ _ R O₀ HF hgm hcomm hassoc hl hcancel hpassA hc
    hadd Q₀ hQ hQ₀ (bs i) (hbx i) (hbp i) o k
  obtain ⟨sT, sF, hT, hF, hTa, hFa, hs⟩ := cutScales_exist_of_ops (cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg
      hZproj cCopy cCounit (Palette.readBNorm cg cb) (Palette.readXNorm c a cb) (cZ * cZ * ((r : ℂ) * r))⁻¹
      fun _ => 0) R Pl O₀ zp zr zo zs
    hidem hZproj cCounit hcc hcCopy hKK hlet hcopy hzp zc hcb bs Bd.smul Bd.mul Bd.fixR Bd.fixL hpassA hc hadd ha
    hpin hgr hadj (fun o k i => (hacts o k i).1) (fun o k i => (hacts o k i).2) hcX
  exact ⟨sT, sF, hT, hF, hTa, hFa, cutRQ_fields_of_blocks_ofB (cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZproj
      cCopy cCounit (Palette.readBNorm cg cb) (Palette.readXNorm c a cb) (cZ * cZ * ((r : ℂ) * r))⁻¹
      (cutScaleOf sT sF)) R Pl O₀ horth hmul hunit HF hgm hl hr hP0 hNunit Bd zr zo zs (fun j => hzp _ j) hpu hcb
    hcomm hassoc hcancel hpassA hc hadd ha hpin htotal hvac hcZ hzu hm Q₀ hQ hQ₀ f y hf
    hblk hT hF hTa hFa hs hcA hcX hcV (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩

end Chart

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
