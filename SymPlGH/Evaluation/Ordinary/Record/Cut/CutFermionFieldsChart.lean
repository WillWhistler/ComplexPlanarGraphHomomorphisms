module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFieldsP
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitBlkX
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreTags
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreTagFamilies
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreLines
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreCups
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreAtDatum
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreBlocksB
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The regular facts at the fermionic cut from a chart of the record

Lemmas 17.27 and 17.16. At a reading of the
palette with field lines on states, with points of a neutral sector, block data of the neutral part (block states and
normalized block points resolving the centre projection, `CentreBlockData`), and grade factors, over the labels of the
pairs (`J₀ × Bool`), the regular facts of the inputs at the fermionic cut (`CutFieldsFP`) hold at the product points
of the opened points of the code and the block points: the tags of `A` are the refined tags `tagB` with their grades
and partners (`tagB_adjoint`, `tagB_comp`, `tagB_sum`, `cutTagB_gradeSum`), the components of the controlled
projector of `A` are the fibres of the tags (`cutTagB_fibre`), the lines are the permutations of the regular fibre
(`cutLineR`), the cups are standard (`cutCup_standard`), and the sums, absorptions, squares and scales of the
controlled projectors are those of the chart (`CutRQFieldsB`). The laws not produced there are `CutFermionChartLaws`
(`CutFieldsFP.ofChart`).
-/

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
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open SymPlGH.Algebra.Super (gradingOp sgn)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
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
  {D : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
    (R.w (Word.letter (none : PLetter Lf.period))) D)
  {r : ℕ} (bs zp : Fin r → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) (cg : ℂ)
  (zr : ∀ i, zp i ≫ R.G pd.Z.proj = zp i)
  (zo : ∀ i j, zp j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zp i) = if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zp i) ≫ zp i = R.G pd.Z.proj)
  {Gl : Type} [CommGroup Gl] [Fintype Gl] [DecidableEq Gl] [MulAction Gl J₀] (gtr : Fin D → Gl)
  (hgtr : Function.Bijective gtr)

/-- **The opened points of the code letter at the fermionic cut**: the product points of the opened points of the code
and the normalized block points, read in the range of the letters of the record. -/
def cutFermionPoints :
    OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) (D * (r * r)) :=
  recordZPointsOf pd.Z R O₀ zp zr zo zs

open scoped Notation.Tu SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA Notation.Oz_3
set_option hygiene false in
local notation "Dp" => (D * (r * r))
set_option hygiene false in
local notation "nTc" => (D * (r * r))
set_option hygiene false in
local notation "tAc" => (fun w : Fin (D * (r * r)) => Palette.tagB R O₀ bs cg w)
set_option hygiene false in
local notation "gtagc" => (fun w : Fin (D * (r * r)) => gtr (finProdFinEquiv.symm w).1)
set_option hygiene false in
local notation "tagTrc" => cutTagTr gtr r
set_option hygiene false in
local notation "ιAc" => cutIotaA gtr hgtr r
open scoped Notation.RgR_PpR
set_option hygiene false in
local notation "CR" => cutCodeFibreR pd R Pl Oz
open scoped Notation.RgF Notation.PpF_parF
set_option hygiene false in
local notation "TfF" => fun (y : PLetter Lf.period) (g : cutGy nTc y) =>
  (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl tAc y g)

/-- **The laws of the inputs at the fermionic cut not produced from the chart** (Lemmas 17.27 and 17.16): the
code maps, the ranks and pair supports of the tags, the multiplicity and the odd central involution, the strand,
action and exchange laws, the shift of the odd letters, the cups sliding the tags, the caps over the pairs, the
support of the controlled projectors of `X`, the parities and the loop average. -/
structure CutFermionChartLaws : Type 1 where
  hOpsR : OpsLiteral CR (cutOpsB pd)
  mT : ℕ
  htArank : ∀ w (a c : J₀),
    ((cutReadingB pd R).fibreMor Pl (strandConj pd R (tAc w)) (a, false) (c, false)).rank +
      ((cutReadingB pd R).fibreMor Pl (strandConj pd R (tAc w)) (a, false) (c, true)).rank ≤ mT
  htAsupp : ∀ w, Pl.PairSupport (tAc w) fun a => gtagc w • a
  μ : ℕ
  [nμ : NeZero μ]
  hμ12 : μ = 1 ∨ μ = 2
  hstrand : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hv₀ : cutSigIn Tu Rf .root = []) (hv₁ : cutSigOut Tu Rf .root = [(physRoles Tu Rf).letter .even]),
    StrandLaws pd (cutMulG pd Tu Rf hc hw₁ hw₂) (cutUnitG pd Tu Rf hr hv₀ hv₁)
  hactX : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (hs : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.split o))))
    (hs₁ : cutSigIn Tu Rf (.split o) = [(physRoles Tu Rf).letter (.odd o)])
    (hs₂ : cutSigOut Tu Rf (.split o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter .even])
    (hcu : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o))))
    (hca : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cap (!o)))))
    (h₁ : cutSigIn Tu Rf (.cup o) = [(physRoles Tu Rf).letter .even])
    (h₂ : cutSigOut Tu Rf (.cup o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter (.odd (!o))])
    (h₃ : cutSigIn Tu Rf (.cap (!o)) = [(physRoles Tu Rf).letter (.odd (!o)), (physRoles Tu Rf).letter (.odd o)])
    (h₄ : cutSigOut Tu Rf (.cap (!o)) = [])
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hv₀ : cutSigIn Tu Rf .root = []) (hv₁ : cutSigOut Tu Rf .root = [(physRoles Tu Rf).letter .even]),
    LeftActLaws pd (cutActLXG pd Tu Rf o hcu hca h₁ h₂ h₃ h₄) (pd.RP (compiledLetterIdx Lf.period (.odd o)))
        (cutMulG pd Tu Rf hc hw₁ hw₂) (cutUnitG pd Tu Rf hr hv₀ hv₁) ∧
      RightActLaws pd (cutActRXG pd Tu Rf o hs hs₁ hs₂) (pd.RP (compiledLetterIdx Lf.period (.odd o)))
        (cutMulG pd Tu Rf hc hw₁ hw₂) (cutUnitG pd Tu Rf hr hv₀ hv₁)
  hswap : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (ℓ : LineLetter Lf.period) (o : Bool)
    (hcu : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o))))
    (he : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ o))))
    (hf : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ (!o)))))
    (hc₁ : cutSigIn Tu Rf (.cup o) = [(physRoles Tu Rf).letter .even])
    (hc₂ : cutSigOut Tu Rf (.cup o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter (.odd (!o))])
    (he₁ : cutSigIn Tu Rf (.exch ℓ o) = [(physRoles Tu Rf).letter (.line ℓ.1 ℓ.2), (physRoles Tu Rf).letter (.odd o)])
    (he₂ : cutSigOut Tu Rf (.exch ℓ o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter (.line ℓ.1 ℓ.2)])
    (hf₁ : cutSigIn Tu Rf (.exch ℓ (!o)) =
      [(physRoles Tu Rf).letter (.line ℓ.1 ℓ.2), (physRoles Tu Rf).letter (.odd (!o))])
    (hf₂ : cutSigOut Tu Rf (.exch ℓ (!o)) =
      [(physRoles Tu Rf).letter (.odd (!o)), (physRoles Tu Rf).letter (.line ℓ.1 ℓ.2)])
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hv₀ : cutSigIn Tu Rf .root = []) (hv₁ : cutSigOut Tu Rf .root = [(physRoles Tu Rf).letter .even]),
    SwapLaws (cutSwapG pd Tu Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂)
      (cutMulG pd Tu Rf hc hw₁ hw₂) (cutUnitG pd Tu Rf hr hv₀ hv₁)
  hxShiftR : ∀ (b : Bool) (l l' : J₀) (s : Bool), (RgR).Idx (.letter (cutL (.odd b))) (l, false) (l', s) →
    ∃ g : Gl, g • l = l'
  hC3R : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (g : cutGy nTc (cutA Tu Rf))
    (l m : J₀ × Bool),
    cutTagFibT pd R Pl tAc _ g l m * cupKBA (physRoles Tu Rf) (PpR).fibre (physLetterT Tu Rf) (cutLB Tu Rf) l m =
      cupKBA (physRoles Tu Rf) (PpR).fibre (physLetterT Tu Rf) (cutLB Tu Rf) l m *
        (cutTagFibT pd R Pl tAc _ (ιAc _ g) m l)ᵀ
  hC2F : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (x : CompiledLetter Lf.period) (l m : J₀),
    capKB (physRoles Tu Rf) (PpF).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x m l =
      (cupKB (physRoles Tu Rf) (PpF).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x l m)ᴴ
  hRQXR : ∀ (o : Bool) (v : Fin Dp) (b c : J₀), c ≠ tagTrc v • b → ∀ s : Bool,
    codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ (b, false) (c, s) v = 0
  hpvEvenF : ∀ (a : J₀) (i : Fin Dp), gradingOp (parF codeLetter a a) *ᵥ (cutCodeFibreF pd R Mv Oz).pv a i =
      (cutCodeFibreF pd R Mv Oz).pv a i
  hTfParF : ∀ g (l m : J₀), TfF (cutL .even) g l m * gradingOp (parF (.letter (cutL .even)) l m) =
    gradingOp (parF (.letter (cutL .even)) l m) * TfF (cutL .even) g l m
  hAw : pd.Aw = .letter (some CompiledLetter.even)
  x₀ : J₀
  Y : Type
  y : J₀ → Y
  qw : ℂ
  hqw : qw ≠ 0
  hdepR : ∀ (m : ℕ) (N : Mat (cutPalB pd).dim (kWord (ι := CompiledLetter Lf.period) m) .empty)
      (_ : RReal (F := cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ pd.Z) N)
    (hN : N ∈ (cutPalB pd).homSpan (kWord (ι := CompiledLetter Lf.period) m) .empty)
    (w : PIdx Dp (kWord (ι := CompiledLetter Lf.period) m)),
    ∃ g : Y → ℂ, ∀ b : J₀ × Bool, rval CR b N hN w = g (y b.1)
  hwtR : ∀ g : Y → ℂ, ∑ b : J₀ × Bool, loopWeight (PpR).fibre pd.ω pd.ω_memB (x₀, false) b * g (y b.1) =
    qw * ((Fintype.card (J₀ × Bool) : ℂ)⁻¹ * ∑ x : J₀ × Bool, g (y x.1))


variable {pd R Mv O₀ bs zp cg zr zo zs gtr hgtr} {k : ℕ}
  {uN : Fin k → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}
  (horth : PointsOrth R uN) (hmul : MulCoords R uN Mp) (hunit : UnitCoords R uN ev)
  (HF : GradeFactorsA _ _ R (fun t => cg • statePinA _ _ R O₀ t))
  {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
  {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
  (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) uN (cg • statePinA _ _ R O₀ t₀) (Palette.mulReadA _ _ R))
  (hNunit : unitReadA _ _ R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) uN = unitReadA _ _ R)
  (hpassZ : ∀ j, R.PointPasses (zp j)
    (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some CompiledLetter.even))))
  {cb : ℂ} (Bd : CentreBlockData _ _ R uN bs zp cb)

include horth hmul hunit HF hgm hl hr hP0 hNunit hpassZ Bd in
/-- **The regular facts at the fermionic cut from a chart of the record** (Lemmas 17.27 and 17.16): at the
product points of the opened points of the code and the normalized block points, with the refined tags of the
strand, the permutations of the lines, the standard cups, the controlled projectors of the chart and the laws not
produced there. -/
def CutFieldsFP.ofChart [NeZero D] (hm : r ≠ 0) {cX cV : ℂ}
    {sc : CompiledLetter Lf.period → ℂ}
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z (Palette.readBNorm cg cb) cX cV ((compiledLetterIdx Lf.period).symm x))
    (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (hsc : ∀ x, pd.rqScale x = sc ((compiledLetterIdx Lf.period).symm x))
    (htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t) (ht₀ : gtr t₀ = 1)
    (hA : CupStandard (R.regularFibre Pl) (Palette.stateCupA (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    {f : Blk → Fin B → Fin B → (𝟙_ _ ⟶ R.w αA)} {blk : Fin Dp → Blk × Blk}
    (rq : CutRQFieldsB pd R Pl Oz f blk)
    (L : CutFermionChartLaws pd R Mv O₀ bs zp cg zr zo zs gtr hgtr) :
    CutFieldsFP pd R Mv Oz :=
  haveI : NeZero (D * (r * r)) := ⟨Nat.mul_ne_zero (NeZero.ne D) (Nat.mul_ne_zero hm hm)⟩
  { Gl := Gl
    tagTr := tagTrc
    hOpsR := L.hOpsR
    lineR := cutLineR pd R Pl
    hlinesR := cutLineR_card pd R Pl
    hLdualR := cutLineR_dual pd R Pl
    nT := nTc
    tA := tAc
    gtag := gtagc
    mT := L.mT
    htAadj := fun w => Palette.tagB_adjoint horth HF hgm hl hr hP0 Bd w
    htAcomp := fun w w' => Palette.tagB_comp horth HF hgm hl hr hP0 Bd w w'
    htAsum := Palette.tagB_sum HF Bd
    htArank := L.htArank
    htAsupp := L.htAsupp
    μ := L.μ
    nμ := L.nμ
    hμ12 := L.hμ12
    hstrand := L.hstrand
    hactX := L.hactX
    hswap := L.hswap
    tagIx := cutTagIx _
    htagIx := cutTagIx_injective _
    htagGrade := fun v => by rw [cutGrOfF_even, cutTagIx_even, Equiv.apply_symm_apply]
    hxShiftR := L.hxShiftR
    ιA := ιAc
    hιA := cutIotaA_involutive gtr hgtr r
    hιg := fun g => by
      have h := cutGrOf_iotaA gtr hgtr r g
      rw [cutGrOf_even, cutGrOf_even] at h
      rw [cutGrOfF_even, cutGrOfF_even]
      exact h
    hcupStdR := cutCup_standard pd R Pl hA
    hC3R := L.hC3R
    hC2F := L.hC2F
    hRQalg := rq.hRQalg
    hRQAR := fun v b c => by
      rw [cutTagFibT_even, cutTagIx_even, Equiv.apply_symm_apply, cutCodeFibre_comp_eq]
      exact cutTagB_fibre pd R Pl O₀ horth hmul hunit HF hgm hl hr hP0 hNunit Bd zr zo zs hpassZ h_rq v b c
    hRQXR := L.hRQXR
    cA := Palette.readBNorm cg cb
    cX := cX
    cV := cV
    sc := sc
    h_rq := h_rq
    hRP := hRP
    hsc := hsc
    hallSum := fun c hB hP a b => by
      obtain ⟨x, rfl⟩ := (compiledLetterIdx Lf.period).symm.surjective c
      have e1 : (⟨_, hB⟩ : (cutPalB pd).homSpan _ _) = ⟨pd.RQ x, pd.RQ_memB x⟩ := Subtype.ext (h_rq x).symm
      have e2 : (⟨_, hP⟩ : (cutPalB pd).homSpan _ _) = ⟨pd.RP x, pd.RP_memB x⟩ := Subtype.ext (hRP x).symm
      rw [e1, e2]
      exact rq.hRQsum x a b
    hallProj := fun c hB hP t a b => by
      obtain ⟨x, rfl⟩ := (compiledLetterIdx Lf.period).symm.surjective c
      have e1 : (⟨_, hB⟩ : (cutPalB pd).homSpan _ _) = ⟨pd.RQ x, pd.RQ_memB x⟩ := Subtype.ext (h_rq x).symm
      have e2 : (⟨_, hP⟩ : (cutPalB pd).homSpan _ _) = ⟨pd.RP x, pd.RP_memB x⟩ := Subtype.ext (hRP x).symm
      rw [e1, e2]
      exact rq.hRQP x t a b
    hScale := rq.hScale
    hScaleA := rq.hScaleA
    hallSq := fun o c hc hB t a b => by
      subst hc
      have key : ∀ c' (e : (compiledLetterIdx Lf.period).symm (compiledLetterIdx Lf.period (.odd o)) = c')
          (hB' : cutRQc _ _ pd.Z (Palette.readBNorm cg cb) cX cV c' ∈ (cutPalB pd).homSpan (.letter (some c'))
            (.tensor (.letter none) (.letter (some c')))),
          codeCompOf (cutCodeFibre pd R Pl Oz) ⟨_, hB'⟩ a b t * codeCompOf (cutCodeFibre pd R Pl Oz) ⟨_, hB'⟩ a b t =
            sc c' • codeCompOf (cutCodeFibre pd R Pl Oz) ⟨_, hB'⟩ a b t := by
        intro c' e hB'
        subst e
        have e1 : (⟨_, hB'⟩ : (cutPalB pd).homSpan _ _) =
            ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ := Subtype.ext (h_rq _).symm
        rw [e1, ← hsc]
        exact rq.hRQsq o t a b
      exact key _ (Equiv.symm_apply_apply _ _) hB
    hScaleAlg := rq.hScaleAlg
    D₀ := D
    gt := fun t => cg • statePinA _ _ R O₀ t
    HG := HF
    tagTr₀ := gtr
    mulIdx := mulIdx
    hgm := hgm
    htm := htm
    hT2 := fun h => (Finset.sum_equiv
        (t := Finset.univ.filter fun w : Fin (D * (r * r)) => gtr (finProdFinEquiv.symm w).1 = h)
        (cutGyA _) (fun g => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, cutGrOfF_even])
        (fun g _ => rfl)).trans
      (cutTagB_gradeSum pd R O₀ horth hmul hunit HF hgm hl hr hP0 hNunit Bd zr zo zs hpassZ gtr h)
    t₀ := t₀
    hP := hP0.of_proj hNunit
    ht₀ := ht₀
    hpvEvenF := L.hpvEvenF
    hTfParF := L.hTfParF
    hAw := L.hAw
    x₀ := L.x₀
    Y := L.Y
    y := L.y
    qw := L.qw
    hqw := L.hqw
    hdepR := L.hdepR
    hwtR := L.hwtR }

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
