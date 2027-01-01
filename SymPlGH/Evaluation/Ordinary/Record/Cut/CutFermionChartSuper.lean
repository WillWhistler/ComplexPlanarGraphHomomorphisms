module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFieldsChart
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionChartBridges
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionTagRankPair
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionRQXPair
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutXActFrob
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionEvenUnitsP
public import SymPlGH.Evaluation.Symmetric.PairLabelSupportPin
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The laws at the fermionic cut not produced from the chart, from their producers

Lemmas 17.16 and 17.19 and Theorem 17.23. The laws of the inputs at the fermionic cut that the chart
does not give (`CutFermionChartLaws`) come from
their producers (`CutFermionChartLaws.ofProducers`): the code maps are literal when they are literal on the record
palette (`cutOpsR_literal`); the tags have rank at most `B² μ` over a pair when the corners of their diagonal units are
spanned (`cutFermion_htArank_of_corners`) and the pair supports of their grades (`tagA_pairSupport`); the strand, the
actions and the exchanges satisfy their laws on the reading (`cutStrandLaws_of`, `cutXActLaws_of`, `cutSwapLaws_of`);
a coordinate of an odd letter moves the pair by a grade (`cutX_shiftR`); the tags slide through the cup of `A`
(`cutFermion_hC3R`); the caps are the adjoints of the cups (`cutFermion_hC2F`); the components of the controlled
projectors of the odd letters have the pair supports of the grades of their tags (`cutRQX_pairSupport`,
`cutRQXR_of_pairSupport`, `pairLabelSupport_of_pin`); the opened points of the code lie at the first labels of the
pairs, so they are even (`cutCodeFibreF_pv_even`); and the tags read block by block commute with the grading
(`cutTagF_par_comm`). The multiplicity, the code letter of the loop average and the loop average are the remaining
data.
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
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading cutReadProj statePalette
  recordZPointsOf CentreBlockData PointsOrth MulCoords UnitCoords GradeFactorsA GradedMulR statePinA unitReadA
  RoleParity gradeOf)
open OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

/-! ## The gradings of the opened points and of the tags over the pairs -/

/-- **The opened points of the code letter over the pairs are even**: they lie at the first labels of the pairs. -/
theorem cutCodeFibreF_pv_even {Dp : ℕ}
    (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp) (a : J₀)
    (i : Fin Dp) :
    gradingOp ((cutFermionFibre pd R Mv).pairPar codeLetter a a) *ᵥ (cutCodeFibreF pd R Mv O).pv a i =
      (cutCodeFibreF pd R Mv O).pv a i := by
  funext p
  rw [gradingOp, Matrix.mulVec_diagonal]
  obtain ⟨s, k⟩ := p
  cases s
  · simp [RegularFermionFibre.pairPar, SymPlGH.Algebra.Super.sgn]
  · simp [cutCodeFibreF, pairCodeFibre]

/-- **The tags read block by block commute with the grading over the pairs.** -/
theorem cutTagF_par_comm {nT : ℕ} (tA : Fin nT → (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (g : cutGy nT (cutL .even)) (l m : J₀) :
    (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl tA (cutL .even) g) l m *
        gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL .even)) l m) =
      gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL .even)) l m) *
        (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl tA (cutL .even) g) l m := by
  rw [RegularFermionFibre.gradingOp_pairPar]
  exact ((cutFermionFibre pd R Mv).fermionParity_liftPair_comm _ l m).symm


/-! ## The laws not produced from the chart -/

section Laws

variable {D : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
    (R.w (Word.letter (none : PLetter Lf.period))) D)
  {r : ℕ} (bs zp : Fin r → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) (cg : ℂ)
  (zr : ∀ i, zp i ≫ R.G pd.Z.proj = zp i)
  (zo : ∀ i j, zp j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zp i) = if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zp i) ≫ zp i = R.G pd.Z.proj)
  {Gl : Type} [CommGroup Gl] [Fintype Gl] [DecidableEq Gl] [MulAction Gl J₀] (gtr : Fin D → Gl)
  (hgtr : Function.Bijective gtr)

open scoped Notation.Tu Notation.Oz_3

variable {pd R O₀ bs zp cg zr zo zs gtr hgtr} {k : ℕ}
  {uN : Fin k → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}

/-- **The laws at the fermionic cut not produced from the chart, from their producers**
(Lemmas 17.16, 17.19 and 17.27 and Theorem 17.23): from the literal code maps of the record palette,
the spanned corners of the tags, the
pair supports of the grade factors and of the pinned readers, the reading of the read projections and the
standard cups, with the multiplicity, the letter of the loop average and the loop average. -/
def CutFermionChartLaws.ofProducers (horth : PointsOrth R uN)
    (HF : GradeFactorsA _ _ R (fun t => cg • statePinA _ _ R O₀ t))
    {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
    {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
    (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) uN (cg • statePinA _ _ R O₀ t₀) (Palette.mulReadA _ _ R))
    (hNunit : unitReadA _ _ R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) uN = unitReadA _ _ R)
    {cb : ℂ} (Bd : CentreBlockData _ _ R uN bs zp cb) (hcb : cb ≠ 0)
    (hgr : Pl.PairGradeSupport (fun t => cg • statePinA _ _ R O₀ t) gtr)
    (htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t)
    (hOps : OpsLiteral ((recordZReading pd.Z R).openedCodeFibre Pl Oz
      (barePlain ((recordZReading pd.Z R).regularFibre Pl)))
      (Palette.recordZCodeOps _ _ pd.Z pd.cCopy pd.cCounit))
    {B : ℕ} {f : Fin r → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    (hblk : ∀ l, ∑ p, f l p p = bs l) (μ : ℕ) [NeZero μ] (hμ12 : μ = 1 ∨ μ = 2)
    (hcorner : ∀ (w : Fin (D * (r * r))) (a c : J₀) (pq : Fin B × Fin B), ∃ n₀ n₁ : ℕ, n₀ + n₁ ≤ μ ∧
      StrandSpan R Pl ((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        Palette.lmulA _ _ R (f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 pq.1 pq.1) ≫
          Palette.rmulA _ _ R (f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 pq.2 pq.2))
        (a, false) (c, false) n₀ ∧
      StrandSpan R Pl ((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        Palette.lmulA _ _ R (f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 pq.1 pq.1) ≫
          Palette.rmulA _ _ R (f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 pq.2 pq.2))
        (a, false) (c, true) n₁)
    (hRP : ∀ x, pd.RP x = cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    {cA cX cV : ℂ} (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z cA cX cV ((compiledLetterIdx Lf.period).symm x))
    {c a : ℂ} (hcX : cX = Palette.readXNorm c a cb) (hc : c ≠ 0)
    (hpassA : Palette.PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even))
      (Palette.stateCodePassage _ _ (.letter (some .even))))
    (hadd : Palette.AddPassLiteral _ _ R O₀ c mulIdx)
    {gr : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    (hgrP : Pl.PairGradeSupport gr gtr) (hpin : ∀ g, R.pinned O₀ (Palette.stateReadA _ _) g = a • gr g)
    (hpassZ : ∀ (j : Fin r) (b : Option (CompiledLetter Lf.period)), R.PointPasses (zp j)
      (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) b)))
    (hA : CupStandard (R.regularFibre Pl) (Palette.stateCupA (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    (hAw : pd.Aw = .letter (some CompiledLetter.even))
    (x₀ : J₀) (Y : Type) (y : J₀ → Y) {qw : ℂ} (hqw : qw ≠ 0)
    (hdepR : ∀ (m : ℕ) (N : Mat (cutPalB pd).dim (kWord (ι := CompiledLetter Lf.period) m) .empty)
        (_ : RReal (F := cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ pd.Z) N)
      (hN : N ∈ (cutPalB pd).homSpan (kWord (ι := CompiledLetter Lf.period) m) .empty)
      (w : PIdx (D * (r * r)) (kWord (ι := CompiledLetter Lf.period) m)),
      ∃ g : Y → ℂ, ∀ b : J₀ × Bool, rval (cutCodeFibreR pd R Pl Oz) b N hN w = g (y b.1))
    (hwtR : ∀ g : Y → ℂ, ∑ b : J₀ × Bool,
        loopWeight (cutPlainR pd R Pl).fibre pd.ω pd.ω_memB (x₀, false) b * g (y b.1) =
      qw * ((Fintype.card (J₀ × Bool) : ℂ)⁻¹ * ∑ x : J₀ × Bool, g (y x.1))) :
    CutFermionChartLaws pd R Mv O₀ bs zp cg zr zo zs gtr hgtr where
  hOpsR := cutOpsR_literal pd R Pl Oz hOps
  mT := B * B * μ
  htArank := cutFermion_htArank_of_corners (pd := pd) (R := R) (Pl := Pl) (O₀ := O₀) (bs := bs) hblk μ hcorner
  htAsupp := tagA_pairSupport (R := R) (Pl := Pl) (O₀ := O₀) (bs := bs) (gtr := gtr) hgr
  μ := μ
  hμ12 := hμ12
  hstrand := fun Rf hc hr hw₁ hw₂ hv₀ hv₁ => cutStrandLaws_of pd _ Rf R hc hr hw₁ hw₂ hv₀ hv₁
  hactX := fun Rf o hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ hc hr hw₁ hw₂ hv₀ hv₁ =>
    cutXActLaws_of pd R _ Rf hRP o hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ hc hr hw₁ hw₂ hv₀ hv₁
  hswap := fun Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂ hc hr hw₁ hw₂ hv₀ hv₁ =>
    cutSwapLaws_of pd _ Rf R ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂ hc hr hw₁ hw₂ hv₀ hv₁
  hxShiftR := cutX_shiftR (pd := pd) (R := R) (Pl := Pl) (O₀ := O₀) (HF := HF) (gtr := gtr) hgr
  hC3R := cutFermion_hC3R (pd := pd) (R := R) (Pl := Pl) (O₀ := O₀) horth HF hgm hl hr hP0 hNunit
    (gtr := gtr) (hgtr := hgtr) Bd htm
  hC2F := cutFermion_hC2F pd R Pl Mv hA
  hRQXR := cutRQXR_of_pairSupport pd R Pl Oz (fun v => gtr (finProdFinEquiv.symm v).1) h_rq
    (fun o y hy hB v b b' s hne => by
      subst hy
      subst hcX
      exact cutRQX_pairSupport pd R Pl O₀ zp zr zo zs o (fun j => hpassZ j _) hcb bs Bd.smul hpassA hc hadd a
        (fun g h => by rw [htm, mul_comm]) (PointedLabels.pairLabelSupport_of_pin hgrP hpin) hB v b b' false s hne)
  hpvEvenF := cutCodeFibreF_pv_even pd R Mv Oz
  hTfParF := cutTagF_par_comm pd R Mv _
  hAw := hAw
  x₀ := x₀
  Y := Y
  y := y
  qw := qw
  hqw := hqw
  hdepR := hdepR
  hwtR := hwtR

end Laws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
