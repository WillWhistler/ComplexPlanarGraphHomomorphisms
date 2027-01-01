module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFieldsChart
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRQAtChartB
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperBlockData
public import SymPlGH.Evaluation.Symmetric.SuperCentrePoints
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperTagBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitsRQ
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionEvenUnitsCoords
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The regular facts at the fermionic cut at the graded blocks of the neutral algebra

Lemmas 17.16 and 17.19,
Lemma 17.19. Let the neutral algebra be a graded star algebra with even blocks of one dimension `D`
and no odd coordinates,
read at orthonormal even points `U` of the strand, and let the centre projection be the projection onto the normalized
graded block points `z_l = D^(-1/2) Σ_n z_l(n) U_n`. Then the normalized block points are orthonormal and fixed by the
centre projection (`super_zo`, `super_zs`, `super_zr`), the adjoint unit on them is a multiple of the vacuum
(`unitReadA_superCentrePt`), and the adjoint product followed by the tensor square of the centre projection is a
multiple of their tensor square (`super_zc`). The graded blocks give block data (`CentreBlockData.ofSuperBlocks`) when
the two involutions of the strand fix the block states. At a chart of the record code letter at the centre projection,
the controlled projectors have their fields at the scales of the copy of the code maps (`cutRQ_fields_at_chart_ofB`),
and with the laws not produced from the chart the regular facts at the fermionic cut exist (`CutFieldsFP.ofChart`).
For matrix units of the blocks with coordinates in the even points, the even units over the pairs exist with them
(`EvenUnitsFP.ofCoords`; `exists_evenUnitsFP_super`): the tags are the grade readers between the sums of the
diagonal units of their blocks (`pinLR_blocks`), and the controlled projectors lie under the block units and commute
with the units (`cutRQX_blkR_of`, `cutRQ_allComm_of`).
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

/-! ## The normalized graded block points -/

section Points

variable {R} {m m' : ℕ} {U : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)}
  (horth : PointsOrth R U) {A : FinSuperStarAlgebra} (hsp : A.m * A.mᴴ = 1) (Zb : A.EvenBlocks)
  (e : Fin m ⊕ Fin m' ≃ Fin A.N) (hodd : ∀ l j, Zb.z l (e (.inr j)) = 0) {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk)
  (hD : Dk ≠ 0)
  (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
  (hZproj : Z.proj = Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
  (hPZ : R.G (Palette.statePZ (PD) (PW)) = pointsProj dK fun l => centrePt U (evenBlockCoord Zb e l) Dk)

include horth hsp hodd hk hD in
/-- **The normalized graded block points are orthonormal.** -/
theorem super_zo (i j : Fin Zb.r) :
    centrePt U (evenBlockCoord Zb e j) Dk ≫ (dK).adjoint (centrePt U (evenBlockCoord Zb e i) Dk) =
      if i = j then 𝟙 _ else 0 :=
  superCentrePt_orth horth hsp Zb e hodd hk hD i j

include hZproj hPZ in
/-- **The centre projection is the sum of the projections onto the normalized graded block points.** -/
theorem super_zs : ∑ i, (dK).adjoint (centrePt U (evenBlockCoord Zb e i) Dk) ≫ centrePt U (evenBlockCoord Zb e i) Dk =
    R.G Z.proj := by
  rw [hZproj, hPZ]
  rfl

include horth hsp hodd hk hD hZproj hPZ in
/-- **The centre projection fixes the normalized graded block points.** -/
theorem super_zr (i : Fin Zb.r) :
    centrePt U (evenBlockCoord Zb e i) Dk ≫ R.G Z.proj = centrePt U (evenBlockCoord Zb e i) Dk :=
  fix_of_sum_orth _ (super_zo horth hsp Zb e hodd hk hD) (super_zs Zb e Z hZproj hPZ) i

include hsp hodd hk in
/-- **The read unit against a normalized graded block point** is `star (s̄ D^(-1/2) D)`. -/
theorem unitReadA_superCentrePt {ev : Fin m → ℂ} (hunit : UnitCoords R U ev) {s : ℂ}
    (hev : ∀ n, s⁻¹ • ev n = A.u (e (.inl n))) (hs : s ≠ 0) (i : Fin Zb.r) :
    unitReadA _ _ R ≫ (dK).adjoint (centrePt U (evenBlockCoord Zb e i) Dk) =
      star (star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ))) • 𝟙 _ := by
  have h := Palette.superCentrePt_counit hsp Zb e hodd hk hunit hev hs i
  have hU : (dK).adjoint (unitReadA _ _ R) = (dK).adjoint (R.G (Palette.stateUnitA (PD) (PW))) ≫ R.e₀.hom := by
    rw [unitReadA, (dK).adjoint_comp, ← R.e₀_unitary, (dK).adjoint_adjoint]
  rw [← (dK).adjoint_adjoint (unitReadA _ _ R), ← (dK).adjoint_comp, hU, ← Category.assoc, h, Linear.smul_comp,
    Iso.inv_hom_id, adjoint_smul_eq, (dK).adjoint_id, starRingEnd_apply]

include hsp hodd hk hZproj hPZ in
/-- **The adjoint product followed by the tensor square of the centre projection on a normalized graded block point**
is `D^(-1/2) s̄⁻¹` times its tensor square. -/
theorem super_zc {Mp : Matrix (Fin m) (Fin m × Fin m) ℂ} (hmul : MulCoords R U Mp) {s : ℂ}
    (hMp : ∀ n a b, s • Mp n (a, b) = A.m (e (.inl n)) (e (.inl a), e (.inl b))) (hs : s ≠ 0) (hD : Dk ≠ 0)
    (i : Fin Zb.r) :
    centrePt U (evenBlockCoord Zb e i) Dk ≫ (dK).adjoint (R.G (Palette.stateMulA (PD) (PW))) ≫
        (R.e αA αA).hom ≫ (R.G Z.proj ⊗ₘ R.G Z.proj) ≫ (R.e αA αA).inv =
      ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star s)⁻¹) •
        R.tensorPoint (centrePt U (evenBlockCoord Zb e i) Dk) (centrePt U (evenBlockCoord Zb e i) Dk) := by
  rw [hZproj]
  exact Palette.superCentrePt_coproduct hsp Zb e hodd hk hmul hMp hs hD hPZ i

end Points

/-! ## The regular facts at the fermionic cut -/

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

section Fields

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

open scoped Notation.zpS_2 Notation.cbS_cCS_etc Notation.pdS

/-- **The regular facts and the even units at the fermionic cut at the graded blocks of the neutral
algebra** Lemmas 17.16 and 17.19: at a chart of the record code letter at the centre projection,
the centre projection being the projection onto the normalized graded block points of orthonormal even points, with
block states fixed by the two involutions of the strand, matrix units of the blocks with coordinates in the even
points, the grade pins of the palette and the passages of the opened points of the code, there are scales of the copy
of the code maps at which the regular facts at the fermionic cut and the even units over the pairs exist, when the
laws not produced from the chart hold; the regular facts have the multiplicity of the laws, the scaled pin of the
unit grade at the unit and a grade map whose unit is the unit grade only. -/
theorem exists_evenUnitsFP_super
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
    {B : ℕ} [NeZero B] (cc : Fin Zb.r × Fin B × Fin B → Fin m → ℂ) {Dc : Fin m → Fin Zb.r × Fin B × Fin B → ℂ}
    (hMD : ∀ t w, ∑ n, cc t n * Dc n w = if t = w then 1 else 0)
    (hDM : ∀ l n, ∑ t, Dc l t * cc t n = if l = n then 1 else 0)
    (hfu : StateMatrixUnits _ _ R fun i p q => coordPt U (cc (i, p, q)))
    (hblk : ∀ l, ∑ p, coordPt U (cc (l, p, p)) = superBlockState Zb e U s l)
    (hvp : ∀ a : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter
    Lf.period)),
      a ≫ R.G (Palette.stateVacPin (PD) (PW)) = a ≫ pointsProj dK U)
    -- the constants of the record
    (cCounit : ℂ) (hcCopy : (cCS * cCS)⁻¹ ∈ algNum) (hcA : Palette.readBNorm cg cbS ∈ algNum)
    (hcX : Palette.readXNorm c a cbS ∈ algNum) (hcV : (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹ ∈ algNum)
    -- the laws not produced from the chart
    (hL : ∀ (sT sF : ℂ) (zr : ∀ i, zpS i ≫ R.G Z.proj = zpS i)
      (zo : ∀ i j, zpS j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) = if i = j then 𝟙 _ else 0)
      (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) ≫ zpS i = R.G Z.proj),
      CutFermionChartLaws (pdS (cutScaleOf sT sF)) R Mv O₀ (superBlockState Zb e U s) zpS cg zr zo zs gtr hgtr)
    (hMA : ∀ sT sF zr zo zs, (hL sT sF zr zo zs).mT = B * B * (hL sT sF zr zo zs).μ) :
    ∃ (sT sF : ℂ) (zr : ∀ i, zpS i ≫ R.G Z.proj = zpS i)
      (zo : ∀ i j, zpS j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) = if i = j then 𝟙 _ else 0)
      (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) ≫ zpS i = R.G Z.proj)
      (F : CutFieldsFP (pdS (cutScaleOf sT sF)) R Mv (cutFermionPoints (pdS (cutScaleOf sT sF)) R O₀ zpS zr zo zs)),
      (F.μ = (hL sT sF zr zo zs).μ ∧ F.gt F.t₀ = cg • statePinA _ _ R O₀ t₀ ∧
        ∀ t', F.tagTr₀ t' = 1 → t' = F.t₀) ∧
      Nonempty (EvenUnitsFP (pdS (cutScaleOf sT sF)) R Mv (cutFermionPoints (pdS (cutScaleOf sT sF)) R O₀ zpS zr zo zs)
        B (fun i p q => coordPt U (cc (i, p, q))) F) := by
  have zo := super_zo horth hsp Zb e hodd hk hD
  have zs := super_zs Zb e Z hZproj hPZ
  have zr := super_zr horth hsp Zb e hodd hk hD Z hZproj hPZ
  have Bd := CentreBlockData.ofSuperBlocks horth hmul hunit hNmul hNunit Zb e hodd hMp hs hev hD hfixL hfixR
  have hsD : ((Real.sqrt Dk : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast Nat.pos_of_ne_zero hD
  have hcb : cbS ≠ 0 := mul_ne_zero hs hsD
  have hcC : cCS ≠ 0 := mul_ne_zero (inv_ne_zero hsD) (inv_ne_zero (star_ne_zero.mpr hs))
  have hcZ : cZS ≠ 0 :=
    star_ne_zero.mpr (mul_ne_zero (star_ne_zero.mpr hs) (mul_ne_zero (inv_ne_zero hsD) (Nat.cast_ne_zero.mpr hD)))
  have hpassZ : ∀ j, R.PointPasses (zpS j)
      (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some CompiledLetter.even))) := fun j =>
    Palette.coordPt_passes hpu _ _
  obtain ⟨sT, sF, -, -, -, -, rq⟩ := cutRQ_fields_at_chart_ofB R Pl Z hZalg hZproj O₀ horth hmul hunit HF hgm hl hr
    hP0 hNunit Bd zr zo zs hcb hpu hcomm hassoc hcancel hpassA hc hadd ha hpin htotal hvac hcZ
    (unitReadA_superCentrePt hsp Zb e hodd hk hunit hev hs) hm Q₀ hQ hQ₀ (fun i p q => coordPt U (cc (i, p, q)))
    (fun i p q => cc (i, p, q)) (fun _ _ _ => rfl) hblk
    hgr hadj hidem cCounit
    (inv_mul_cancel₀ (mul_ne_zero hcC hcC)) hcCopy hKK hlet hcopy
    (super_zc hsp Zb e hodd hk Z hZproj hPZ hmul hMp hs hD) hcA hcX hcV
  refine ⟨sT, sF, zr, zo, zs, CutFieldsFP.ofChart horth hmul hunit HF hgm hl hr hP0 hNunit hpassZ Bd hm
    (sc := cutScaleOf sT sF) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) htm ht₀ hA rq (hL sT sF zr zo zs),
    ⟨rfl, rfl, fun t' h => hgtr.1 (h.trans ht₀.symm)⟩, ⟨?_⟩⟩
  exact EvenUnitsFP.ofCoords _ R Mv _ B horth hMD hDM hpu hvp (x := Palette.stateVacPin (PD) (PW)) (c₀ := 1)
    one_ne_zero (fun a => (hvp a).trans (one_smul ℂ _).symm) (hMA sT sF zr zo zs) hfu hl hr
    (fun i p q => hP0.coordPt _) (cutBlkOf Zb.r) (cutBlkOf_iotaA gtr hgtr Zb.r)
    (fun g => (Palette.pinLR_blocks (P := PD) (words := PW) (R := R) (O := O₀) (bs := superBlockState Zb e U s)
      (cg := cg) gtr hgtr.injective (fun i p q => coordPt U (cc (i, p, q))) hblk (cutGyA _ g)).trans (by
        rw [cutGrOfF_even]; rfl))
    _ (cutRQX_blkR_of _ R Pl _ _ _ rq.hRQXblk) (cutRQ_allComm_of _ R Pl _ _ (fun _ => rfl) rq.hRQm)

end Fields

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
