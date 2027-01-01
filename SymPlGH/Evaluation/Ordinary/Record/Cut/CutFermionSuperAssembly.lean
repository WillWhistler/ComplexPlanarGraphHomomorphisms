module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFieldsSuper
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionChartSuper
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperUnitCoords
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The regular facts and the even units at the fermionic cut from their producers

Lemmas 17.16 and 17.19. At the graded blocks of the neutral algebra the coordinates of the even matrix units have a
two-sided inverse (`evenUnitCoords_inverse`), and the laws not produced from the chart come from their producers
(`CutFermionChartLaws.ofProducers`), so the regular facts and the even units over the pairs exist from the data of
the blocks, the chart, the grade pins and the remaining laws (`exists_evenUnitsFP_superAt`).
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
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart cutReadProj statePalette recordZPointsOf CentreBlockData
  PointsOrth MulCoords UnitCoords GradeFactorsA GradedMulR statePinA unitReadA PointsPass superBlockState
  evenBlockCoord stateCodeVacuum StateMatrixUnits)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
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

open scoped Notation.PD_PW Notation.dK SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA


/-! ## The regular facts and the even units -/

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

section Fields

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

open scoped Notation.zpS_2 Notation.cbS_cCS_etc Notation.pdS

/-- **The regular facts and the even units at the fermionic cut at the graded blocks, with the laws from their
producers** Lemmas 17.16 and 17.19: `exists_evenUnitsFP_super` with the
coordinate inverse of the units (`evenUnitCoords_inverse`) and the laws not produced from the chart from their
producers (`CutFermionChartLaws.ofProducers`), the multiplicity, the spanned corners of the tags, the literal code
maps and the loop average remaining; the regular facts have multiplicity `μ`. -/
theorem exists_evenUnitsFP_superAt
    (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
    (hZproj : Z.proj = Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    {D : ℕ} [NeZero D] (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
      (R.w (Word.letter (none : PLetter Lf.period))) D)
    -- the graded blocks at orthonormal even points
    {m m' : ℕ} {U : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)}
    (horth : PointsOrth R U) {Mp : Matrix (Fin m) (Fin m × Fin m) ℂ} (hmul : MulCoords R U Mp)
    {ev : Fin m → ℂ} (hunit : UnitCoords R U ev)
    (hNmul : (pointsProj dK U ⊗ₘ pointsProj dK U) ≫ Palette.mulReadA _ _ R ≫ pointsProj dK U =
      (pointsProj dK U ⊗ₘ pointsProj dK U) ≫ Palette.mulReadA _ _ R)
    (hNunit : unitReadA _ _ R ≫ pointsProj dK U = unitReadA _ _ R)
    {A : FinSuperStarAlgebra} (hsp : A.m * A.mᴴ = 1) (Zb : A.EvenBlocks) (e : Fin m ⊕ Fin m' ≃ Fin A.N)
    (hodd : ∀ l j, Zb.z l (e (.inr j)) = 0) {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk) (hD : Dk ≠ 0) {s : ℂ} (hs : s ≠ 0)
    (hMp : ∀ n a b, s • Mp n (a, b) = A.m (e (.inl n)) (e (.inl a), e (.inl b)))
    (hev : ∀ n, s⁻¹ • ev n = A.u (e (.inl n)))
    (hfixL : ∀ l, Palette.starState _ _ R (superBlockState Zb e U s l) = superBlockState Zb e U s l)
    (hfixR : ∀ l, Palette.starStateR _ _ R (superBlockState Zb e U s l) = superBlockState Zb e U s l)
    (hPZ : R.G (Palette.statePZ (PD) (PW)) = pointsProj dK fun l => centrePt U (evenBlockCoord Zb e l) Dk)
    (hpu : PointsPass R U) (hm : Zb.r ≠ 0)
    -- the grade pins of the palette at the opened points of the code
    (cg : ℂ) (HF : GradeFactorsA _ _ R (fun t => cg • statePinA _ _ R O₀ t))
    {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
    {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
    (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) U (cg • statePinA _ _ R O₀ t₀) (Palette.mulReadA _ _ R))
    (hcomm : ∀ g h, mulIdx g h = mulIdx h g) (hassoc : ∀ g h k, mulIdx (mulIdx g h) k = mulIdx g (mulIdx h k))
    (hcancel : ∀ g h k, mulIdx g k = mulIdx h k → g = h)
    {Gl : Type} [CommGroup Gl] [Fintype Gl] [DecidableEq Gl] [MulAction Gl J₀] (gtr : Fin D → Gl)
    (hgtr : Function.Bijective gtr) (htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t) (ht₀ : gtr t₀ = 1)
    (hA : CupStandard (R.regularFibre Pl) (Palette.stateCupA (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    -- the passages of the opened points of the code and the readers of the grades
    (hpassA : Palette.PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even))
      (Palette.stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ} (hc : c ≠ 0) (hadd : Palette.AddPassLiteral _ _ R O₀ c mulIdx) {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w αA ⟶ R.w αA)} (hpin : ∀ g, R.pinned O₀ (Palette.stateReadA _ _) g = a • gr g)
    (htotal : ∑ g, gr g = 𝟙 _)
    {t₁ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum _ _) = O₀.pt t₁)
    (Q₀ : (statePalette _ _).homSpan αA αA)
    (hQ : Palette.hostA _ _ Q₀ = (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).atoms.P
      (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).atoms.vac)
    (hQ₀ : R.G Q₀ = cg • statePinA _ _ R O₀ t₀)
    (hgr : ∀ g g', gr g ≫ gr g' = if g = g' then gr g else 0)
    (hadj : ∀ g, (DaggerKaroubi.monoidalDagger d).adjoint (gr g) = gr g)
    (hidem : (Palette.statePZ _ _).1 * (Palette.statePZ _ _).1 =
      (Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).1)
    (hKK : Palette.CodePassLiteral _ _ R O₀)
    (hlet : ∀ y, Palette.PassLiteral _ _ R O₀ (.letter (some y)) (Palette.stateCodePassage _ _ (.letter (some y))))
    (hcopy : Palette.CopyPassLiteral _ _ R O₀)
    -- the matrix units of the blocks
    {B : ℕ} [NeZero B] (cc : Fin Zb.r × Fin B × Fin B → Fin m → ℂ)
    (hfu : StateMatrixUnits _ _ R fun i p q => coordPt U (cc (i, p, q)))
    (hblk : ∀ l, ∑ p, coordPt U (cc (l, p, p)) = superBlockState Zb e U s l)
    (hvp : ∀ a : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter
    Lf.period)),
      a ≫ R.G (Palette.stateVacPin (PD) (PW)) = a ≫ pointsProj dK U)
    -- the constants of the record
    (cCounit : ℂ) (hcCopy : (cCS * cCS)⁻¹ ∈ algNum) (hcA : Palette.readBNorm cg cbS ∈ algNum)
    (hcX : Palette.readXNorm c a cbS ∈ algNum) (hcV : (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹ ∈ algNum)
    -- the laws not produced from the chart
    (hcard : Fintype.card (Fin Zb.r × Fin B × Fin B) = m)
    (hgrS : Pl.PairGradeSupport (fun t => cg • statePinA _ _ R O₀ t) gtr) (hgrP : Pl.PairGradeSupport gr gtr)
    (μ : ℕ) [NeZero μ] (hμ12 : μ = 1 ∨ μ = 2)
    (hcorner : ∀ (w : Fin (D * (Zb.r * Zb.r))) (a c : J₀) (pq : Fin B × Fin B), ∃ n₀ n₁ : ℕ, n₀ + n₁ ≤ μ ∧
      StrandSpan R Pl ((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        Palette.lmulA _ _ R (coordPt U (cc ((finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1, pq.1, pq.1))) ≫
          Palette.rmulA _ _ R (coordPt U (cc ((finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2, pq.2, pq.2))))
        (a, false) (c, false) n₀ ∧
      StrandSpan R Pl ((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        Palette.lmulA _ _ R (coordPt U (cc ((finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1, pq.1, pq.1))) ≫
          Palette.rmulA _ _ R (coordPt U (cc ((finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2, pq.2, pq.2))))
        (a, false) (c, true) n₁)
    (hOps : ∀ (sT sF : ℂ) (zr : ∀ i, zpS i ≫ R.G Z.proj = zpS i)
      (zo : ∀ i j, zpS j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) = if i = j then 𝟙 _ else 0)
      (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) ≫ zpS i = R.G Z.proj),
      OpsLiteral ((Palette.recordZReading Z R).openedCodeFibre Pl
        (cutFermionPoints (pdS (cutScaleOf sT sF)) R O₀ zpS zr zo zs)
        (barePlain ((Palette.recordZReading Z R).regularFibre Pl)))
      (Palette.recordZCodeOps _ _ Z (cCS * cCS)⁻¹ cCounit))
    (x₀ : J₀) (Y : Type) (yL : J₀ → Y) {qw : ℂ} (hqw : qw ≠ 0)
    (hdepR : ∀ (sT sF : ℂ) (zr : ∀ i, zpS i ≫ R.G Z.proj = zpS i)
      (zo : ∀ i j, zpS j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) = if i = j then 𝟙 _ else 0)
      (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) ≫ zpS i = R.G Z.proj)
      (n : ℕ) (N : Mat (cutPalB (pdS (cutScaleOf sT sF))).dim (kWord (ι := CompiledLetter Lf.period) n) .empty)
      (_ : RReal (F := cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ Z) N)
      (hN : N ∈ (cutPalB (pdS (cutScaleOf sT sF))).homSpan (kWord (ι := CompiledLetter Lf.period) n) .empty)
      (w : PIdx (D * (Zb.r * Zb.r)) (kWord (ι := CompiledLetter Lf.period) n)),
      ∃ g : Y → ℂ, ∀ b : J₀ × Bool,
        rval (cutCodeFibreR (pdS (cutScaleOf sT sF)) R Pl (cutFermionPoints (pdS (cutScaleOf sT sF)) R O₀ zpS zr zo zs))
          b N hN w = g (yL b.1))
    (hwtR : ∀ (sT sF : ℂ) (g : Y → ℂ), ∑ b : J₀ × Bool,
        loopWeight (cutPlainR (pdS (cutScaleOf sT sF)) R Pl).fibre (pdS (cutScaleOf sT sF)).ω
          (pdS (cutScaleOf sT sF)).ω_memB (x₀, false) b * g (yL b.1) =
      qw * ((Fintype.card (J₀ × Bool) : ℂ)⁻¹ * ∑ x : J₀ × Bool, g (yL x.1))) :
    ∃ (sT sF : ℂ) (zr : ∀ i, zpS i ≫ R.G Z.proj = zpS i)
      (zo : ∀ i j, zpS j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) = if i = j then 𝟙 _ else 0)
      (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) ≫ zpS i = R.G Z.proj)
      (F : CutFieldsFP (pdS (cutScaleOf sT sF)) R Mv (cutFermionPoints (pdS (cutScaleOf sT sF)) R O₀ zpS zr zo zs)),
      (F.μ = μ ∧ F.gt F.t₀ = cg • statePinA _ _ R O₀ t₀ ∧ ∀ t', F.tagTr₀ t' = 1 → t' = F.t₀) ∧
      Nonempty (EvenUnitsFP (pdS (cutScaleOf sT sF)) R Mv (cutFermionPoints (pdS (cutScaleOf sT sF)) R O₀ zpS zr zo zs)
        B (fun i p q => coordPt U (cc (i, p, q))) F)  := by
  have hsD : ((Real.sqrt Dk : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast Nat.pos_of_ne_zero hD
  obtain ⟨Dc, hMD, hDM⟩ := Palette.evenUnitCoords_inverse horth Zb e hodd hs hfu hblk hcard
  have Bd := CentreBlockData.ofSuperBlocks horth hmul hunit hNmul hNunit Zb e hodd hMp hs hev hD hfixL hfixR
  exact exists_evenUnitsFP_super R Mv Z hZalg hZproj O₀ horth hmul hunit hNmul hNunit hsp Zb e hodd hk hD hs hMp hev
    hfixL hfixR hPZ hpu hm cg HF hgm hl hr hP0 hcomm hassoc hcancel gtr hgtr htm ht₀ hA hpassA hc hadd ha hpin htotal
    hvac Q₀ hQ hQ₀ hgr hadj hidem hKK hlet hcopy cc hMD hDM hfu hblk hvp cCounit hcCopy hcA hcX hcV
    (fun sT sF zr zo zs => CutFermionChartLaws.ofProducers (pd := pdS (cutScaleOf sT sF)) (R := R) (O₀ := O₀)
      (bs := superBlockState Zb e U s) (zp := zpS) (cg := cg) (zr := zr) (zo := zo) (zs := zs) (gtr := gtr)
      (hgtr := hgtr) (cA := Palette.readBNorm cg cbS) (cX := Palette.readXNorm c a cbS)
      (cV := (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹) (c := c) (a := a) (B := B)
      (f := fun i p q => coordPt U (cc (i, p, q))) Mv horth HF hgm hl hr hP0 hNunit Bd (mul_ne_zero hs hsD)
      hgrS htm (hOps sT sF zr zo zs) hblk μ hμ12 hcorner (fun _ => rfl) (fun _ => rfl) rfl hc hpassA hadd hgrP hpin
      (fun j b => Palette.coordPt_passes hpu _ b) hA rfl x₀ Y yL hqw (hdepR sT sF zr zo zs)
      (hwtR sT sF))
    (fun _ _ _ _ _ => rfl)

end Fields

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
