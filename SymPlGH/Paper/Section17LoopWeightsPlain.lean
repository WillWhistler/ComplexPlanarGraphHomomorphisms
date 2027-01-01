module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordsAtOpening
public import SymPlGH.Paper.Section17ReaderAdjPlainPred
public import SymPlGH.Paper.Section17ReaderAdjPlain

/-!
# Loop weights and opened reader adjoints in the plain case (Lemmas 17.24 and 17.29)

The inputs of the records assembly at the cut of the palette with the extras in the plain case
(`stateNeutralCut_cutRecordAt`, Lemmas 17.10, 17.16, 17.19 and 17.15) carry the weights of the cup of the
loop at one label. The weights of the standard read cup over the roster average every function of the left unit point
at every label of the roster. The adjoints are taken at the same chart and follow the weights through each step:

* `cutFields_plain_weightsAll`: the inputs by their producers in the plain case, with the weights at every label when
  the loop average holds at every label;
* `cutRecordAt_of_centre_weightsAll`: the inputs at a presentation from the normalized block points of a neutral sector,
  with the weights at every label when the cup weights of the record cup average at every label;
* `selCut_cutRecordAt_weightsAll`: the same at a selected orbit;
* `stateNeutralCut_cutRecordAt_weightsAll`: the inputs at the cut of the palette with the extras in the plain case with
  the weights of the loop at every label (Lemma 17.24).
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
  recordZReadA recordZReadA_real recordZReadVac recordZReadVac_real readANorm recordZPointsA recordZPointsOf
  PointsOrth MulCoords UnitCoords GradeTagsA GradedMulR statePinA unitReadA productPoints
  stateCodeVacuum)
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

section Tags


variable {D : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
    (R.w (Word.letter (none : PLetter Lf.period))) D)
  {k : ℕ} {u : Fin k → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (Zb : (coordAlgebra laws hn).EvenBlocks) {cg : ℂ}
  (horth : PointsOrth R u) (hmul : MulCoords R u Mp) (hunit : UnitCoords R u ev)
  {shift : Fin D → Lab → Lab} (HG : GradeTagsA _ _ R Pl (fun t => cg • statePinA _ _ R O₀ t) shift)
  {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
  {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
  (hP0 : pointsProj (DaggerKaroubi.monoidalDagger d) u = cg • statePinA _ _ R O₀ t₀)
  (hNunit : unitReadA _ _ R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u = unitReadA _ _ R)
  {Dk : ℕ}
  (zr : ∀ i, centrePt u (Zb.z i) Dk ≫ R.G pd.Z.proj = centrePt u (Zb.z i) Dk)
  (zo : ∀ i j, centrePt u (Zb.z j) Dk ≫ (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) =
    if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) ≫ centrePt u (Zb.z i) Dk =
    R.G pd.Z.proj)
  (hpassZ : ∀ j, R.PointPasses (centrePt u (Zb.z j) Dk)
    (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some CompiledLetter.even))))


open scoped Notation.Tu Notation.Rg_Pp Notation.mL_mR SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

open scoped Notation.Oz_Cf

open SymPlGH.Evaluation.Ordinary.Palette (RoleParity StateMatrixUnits)

include horth hmul hunit HG hgm hl hr hP0 hNunit hpassZ in
/-- **The inputs of the records assembly at the cut in the plain case** (Lemma 17.27): at the product points of the
opened points of the code and the normalized block points, with the refined tags of the strand, no multiplicity, the
permutations of the lines, the controlled projectors of the chart and the laws of the code maps, the cups, the unit
laws and the loop average; with the loop average at every label, the inputs have the weights of the loop at every
label. -/
theorem cutFields_plain_weightsAll (hsN : sN ≠ 0) (hD : Dk ≠ 0) [NeZero D] (hm : Zb.r ≠ 0) {cX cV : ℂ}
    {sc : CompiledLetter Lf.period → ℂ}
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z (readANorm cg sN Dk) cX cV ((compiledLetterIdx Lf.period).symm x))
    (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (hsc : ∀ x, pd.rqScale x = sc ((compiledLetterIdx Lf.period).symm x))
    {Gl : Type} [CommGroup Gl] [Fintype Gl] [DecidableEq Gl] [MulAction Gl Lab] (gtr : Fin D → Gl)
    (hgtr : Function.Bijective gtr) (hshift : ∀ t a, shift t a = gtr t • a)
    (htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t) (ht₀ : gtr t₀ = 1)
    {B : ℕ} [NeZero B] (f : Fin Zb.r → Fin B → Fin B → (𝟙_ _ ⟶ R.w αA)) (hf : StateMatrixUnits _ _ R f)
    (hblk : ∀ l, ∑ p, f l p p = Palette.centreBlockState u laws hn Zb l)
    (hfu : ∀ l p q, ∃ x, f l p q = coordPt u x) (hk : ∀ l, Zb.k l = B ^ 2) (hdual : ∀ c, Pl.HasDual c)
    (hA : CupStandard (R.regularFibre Pl) (Palette.stateCupA (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    (rq : CutRQFields pd R Pl Oz f (fun v => finProdFinEquiv.symm (finProdFinEquiv.symm v).2)
      (fun v a => gtr (finProdFinEquiv.symm v).1 • a))
    (L : CutPlainLaws pd R Pl O₀ laws hn Zb zr zo zs f gtr hgtr)
    (hwtAll : ∀ (x₀ : Lab) (g : L.Y → ℂ), ∑ b, loopWeight (Pp).fibre pd.ω pd.ω_memB x₀ b * g (L.y b) =
      L.qw * ((Fintype.card Lab : ℂ)⁻¹ * ∑ x, g (L.y x))) :
    ∃ F : CutFields pd R Pl Oz B f, SymPlGH.Paper.Section17.cutFieldsWeightsAll F := by
  have : NeZero (D * (Zb.r * Zb.r)) := ⟨Nat.mul_ne_zero (NeZero.ne D) (Nat.mul_ne_zero hm hm)⟩
  obtain ⟨hinvl, hinvr, huniq⟩ := gradeIdxInv_mulIdx gtr hgtr htm hl
  have hP0N := (Palette.neutralPin_of_eq (horth := horth) (hgm := hgm) (hl := hl) (hpin := hP0))
  have hrank := cutTagA_rank (pd := pd) (R := R) (Pl := Pl) (O₀ := O₀) (laws := laws) (hn := hn) (Zb := Zb)
    (horth := horth) (HG := HG) (hgm := hgm) (hl := hl) (hr := hr) (hP0 := hP0N) (hNunit := hNunit) hsN hdual
    hinvl hinvr huniq hf hblk hfu hk
  have TF := cutTagFamilies pd R Pl O₀ laws hn Zb horth hmul hunit HG hgm hl hr hP0N hNunit zr zo zs hpassZ hsN hD h_rq
    gtr hshift hrank
  exact ⟨{
    cA := readANorm cg sN Dk
    cX := cX
    cV := cV
    sc := sc
    h_rq := h_rq
    hRP := hRP
    hsc := hsc
    Gl := Gl
    tagTr := cutTagTr gtr Zb.r
    hOps := L.hOps
    lineR := cutLineR pd R Pl
    hlines := cutLineR_card pd R Pl
    hLdual := cutLineR_dual pd R Pl
    Gy := cutGy (D * (Zb.r * Zb.r))
    Tf := cutTagFib pd R Pl Oz
    M := cutM pd R Pl B
    grOf := cutGrOf gtr Zb.r
    TF := TF
    μ := 1
    hMA := by rw [cutM_even, Nat.mul_one]
    hμ1 := rfl
    hone := fun y hy g a b => cutTagFib_ne pd R Pl Oz hy g a b
    hsub := fun y hy => cutGy_subsingleton _ hy
    hM := fun y hy l l' => cutM_ne pd R Pl B hy l l'
    tagIx := cutTagIx _
    htagIx := cutTagIx_injective _
    htagGrade := cutGrOf_tagIx gtr Zb.r
    hxShift := fun o l l' i => cutX_shift (pd := pd) (R := R) (Pl := Pl) (O₀ := O₀) (HG := HG) gtr hshift o l l' i
    ιA := cutIotaA gtr hgtr Zb.r
    hιA := cutIotaA_involutive gtr hgtr Zb.r
    hιg := cutGrOf_iotaA gtr hgtr Zb.r
    blkOf := cutBlkOf Zb.r
    hιblk := cutBlkOf_iotaA gtr hgtr Zb.r
    blkXv := fun _ v => finProdFinEquiv.symm (finProdFinEquiv.symm v).2
    hRQXblk := rq.hRQXblk
    impl := L.impl
    hstrand := L.hstrand
    hactX := L.hactX
    hswap := L.hswap
    hcupStd := cutCup_standard pd R Pl hA
    hC2 := fun Rf x l m => cutCap_adjoint pd R Pl hA _ Rf x l m
    hC3 := L.hC3
    hf := hf
    hRQalg := rq.hRQalg
    hRQA := fun v b c => by rw [cutTagFib_even, cutTagIx_even, Equiv.apply_symm_apply]
    hRQX := rq.hRQX
    hScale := rq.hScale
    hScaleA := rq.hScaleA
    hScaleAlg := rq.hScaleAlg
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
    hallSq := fun o c hc hB t a b => by
      subst hc
      have key : ∀ c' (e : (compiledLetterIdx Lf.period).symm (compiledLetterIdx Lf.period (.odd o)) = c')
          (hB' : cutRQc _ _ pd.Z (readANorm cg sN Dk) cX cV c' ∈ (cutPalB pd).homSpan (.letter (some c'))
            (.tensor (.letter none) (.letter (some c')))),
          codeCompOf Cf ⟨_, hB'⟩ a b t * codeCompOf Cf ⟨_, hB'⟩ a b t = sc c' • codeCompOf Cf ⟨_, hB'⟩ a b t := by
        intro c' e hB'
        subst e
        have e1 : (⟨_, hB'⟩ : (cutPalB pd).homSpan _ _) =
            ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ := Subtype.ext (h_rq _).symm
        rw [e1, ← hsc]
        exact rq.hRQsq o t a b
      exact key _ (Equiv.symm_apply_apply _ _) hB
    hallComm := fun c hc hB t i p q a b => by
      have key : ∀ c' (e : (compiledLetterIdx Lf.period).symm (compiledLetterIdx Lf.period c) = c')
          (hB' : cutRQc _ _ pd.Z (readANorm cg sN Dk) cX cV c' ∈ (cutPalB pd).homSpan (.letter (some c'))
            (.tensor (.letter none) (.letter (some c')))),
          codeCompOf Cf ⟨_, hB'⟩ a b t * mL (some c') i p q a b =
              mL (some c') i p q a b * codeCompOf Cf ⟨_, hB'⟩ a b t ∧
            codeCompOf Cf ⟨_, hB'⟩ a b t * mR (some c') i p q a b =
              mR (some c') i p q a b * codeCompOf Cf ⟨_, hB'⟩ a b t := by
        intro c' e hB'
        subst e
        have e1 : (⟨_, hB'⟩ : (cutPalB pd).homSpan _ _) =
            ⟨pd.RQ (compiledLetterIdx Lf.period c), pd.RQ_memB _⟩ := Subtype.ext (h_rq _).symm
        rw [e1]
        exact rq.hRQm c hc t i p q a b
      exact key _ (Equiv.symm_apply_apply _ _) hB
    D₀ := D
    gt := fun t => cg • statePinA _ _ R O₀ t
    shift := shift
    HG := HG
    tagTr₀ := gtr
    mulIdx := mulIdx
    hgm := hgm
    htm := htm
    tA := fun g => Palette.tagA R O₀ u laws hn Zb cg (cutGyA _ g)
    hT1 := fun g a b => (cutTagFib_even pd R Pl Oz g a b).trans
      (cutTagA_fibre pd R Pl O₀ laws hn Zb horth hmul hunit HG hgm hl hr hP0N hNunit zr zo zs hpassZ hsN hD h_rq _ a b)
    hT2 := fun h => (Finset.sum_equiv
        (t := Finset.univ.filter fun w : Fin (D * (Zb.r * Zb.r)) => gtr (finProdFinEquiv.symm w).1 = h)
        (cutGyA _) (fun g => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, cutGrOf_even])
        (fun g _ => rfl)).trans
      (cutTagA_gradeSum (R := R) (O₀ := O₀) (laws := laws) (hn := hn) (Zb := Zb) (horth := horth)
        (hunit := hunit) (hNunit := hNunit) hsN gtr h)
    t₀ := t₀
    hP := by rw [← hP0]; exact hNunit
    ht₀ := ht₀
    hl := hl
    hr := hr
    hz := fun i p q' => by
      obtain ⟨x, hx⟩ := hfu i p q'
      rw [hx, ← hP0]
      exact coordPt_comp_pointsProj horth _
    hT4 := fun g => by
      rw [cutTagA_blocks (R := R) (O₀ := O₀) (laws := laws) (hn := hn) (Zb := Zb) gtr hgtr.1 f hblk, cutGrOf_even]
      rfl
    hmSplit := L.hmSplit
    hmCup := L.hmCup
    hmCap := L.hmCap
    hmEdge := L.hmEdge
    hmEvenField := L.hmEvenField
    hmOddField := L.hmOddField
    hmOddLeaf := L.hmOddLeaf
    hmExch := L.hmExch
    hmBlock := L.hmBlock
    hmBend := L.hmBend
    hAw := L.hAw
    x₀ := L.x₀
    Y := L.Y
    y := L.y
    qw := L.qw
    hqw := L.hqw
    hdep := L.hdep
    hwt := L.hwt }, hwtAll⟩

end Tags

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading cutReadProj statePalette
  recordZReadA recordZReadA_real recordZReadVac recordZReadVac_real readANorm recordZPointsA recordZPointsOf
  PointsOrth MulCoords UnitCoords GradeTagsA GradedMulR statePinA unitReadA productPoints
  stateCodeVacuum)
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
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)

section Centre

open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open SymPlGH.Evaluation.Ordinary.Palette (StateMatrixUnits)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA Notation.dK
set_option hygiene false in
local notation "cZc" => ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star sN)⁻¹)
set_option hygiene false in
local notation "cUc" => (star sN * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ)))
set_option hygiene false in
local notation "pdc" => cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZ (cZc * cZc)⁻¹ (cUc * cUc)⁻¹ cA cX cV sc
set_option hygiene false in
local notation "pdz" => cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZ (cZc * cZc)⁻¹ (cUc * cUc)⁻¹
  (readANorm cg sN Dk) (Palette.readXNorm c cg⁻¹ (sN * ((Real.sqrt Dk : ℝ) : ℂ)))
  (star cUc * star cUc * ((Zb.r : ℂ) * Zb.r))⁻¹ (cutScaleOf sT sF)

set_option linter.unusedVariables false in
/-- **The inputs of the records assembly at the cut from the normalized block points of a neutral sector** Lemmas
17.19 and 17.16: at orthonormal points `u` of a neutral sector of the strand passing the crossings literally, with
product and unit coordinates, pin scale `c'`, a unitary matrix of cup coordinates and a coordinate algebra with even
blocks of one nonzero dimension `D`, at a chart `Z` of the record code letter at the centre projection with algebraic
entries, with matrix units of the blocks of size `B`, the scaled pins `c_g P_t` of the palette at the opened points of
the code an orthogonal self-adjoint family adding up to the identity, grading the read product, absorbing the read
unit at the neutral point and with label supports their shifts by a bijective grading, the opened points of the code
passing the code maps and adding along the products of the grades, and a standard read cup of the strand, the inputs
at the cut by their producers (`CutRecordAt`) exist when the scalars of the closed scalars at the labels factor
through `y` and the cup weights of the record cup average every function of `y` over the labels at every label; the
inputs have the weights of the loop at every label. -/
theorem cutRecordAt_of_centre_weightsAll {D : ℕ} [NeZero D]
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {k : ℕ} {u : Fin k → (𝟙_ _ ⟶ R.w αA)} {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}
    {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
    (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (Zb : (coordAlgebra laws hn).EvenBlocks)
    (horth : PointsOrth R u) (hmul : MulCoords R u Mp) (hunit : UnitCoords R u ev)
    {c' : ℂ} (hpin : Palette.PinScales R u c') (hc' : star c' = c') (hpass : Palette.PointsPass R u)
    (hC : (cupCoord Mp ev)ᴴ * cupCoord Mp ev = 1)
    (hscale : Palette.pzScale (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) * c' ^ 20 = sN * star sN)
    {mN : ℕ} (hsNe : sN = ((Real.sqrt mN : ℝ) : ℂ)) (hsN : sN ≠ 0) (hm : Zb.r ≠ 0)
    {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk) (hD : Dk ≠ 0)
    (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
    (hZ : Z.proj = Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    {cg : ℂ} (hcg : cg ≠ 0)
    (hcgd : cg = ((Real.sqrt (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).atoms.d : ℝ) : ℂ))
    {t₀ : Fin D} (hV : CutVacuumPin R O₀ u cg t₀) {mulIdx : Fin D → Fin D → Fin D}
    (hM : CutPinMul R O₀ cg t₀ mulIdx) {c : ℂ} (hF : CutPinFamily R O₀ cg c)
    (hadd : Palette.AddPassLiteral _ _ R O₀ c mulIdx)
    (hKK : Palette.CodePassLiteral _ _ R O₀)
    (hlet : ∀ y, Palette.PassLiteral _ _ R O₀ (.letter (some y)) (Palette.stateCodePassage _ _ (.letter (some y))))
    (hcopy : Palette.CopyPassLiteral _ _ R O₀) (hcounit : Palette.CounitPassLiteral _ _ R O₀)
    {B : ℕ} [NeZero B] (f : Fin Zb.r → Fin B → Fin B → (𝟙_ _ ⟶ R.w αA)) (hf : StateMatrixUnits _ _ R f)
    (hkB : ∀ l, Zb.k l = B ^ 2) (hblk : ∀ l, ∑ p, f l p p = Palette.centreBlockState u laws hn Zb l)
    (cc : Fin Zb.r → Fin B → Fin B → Fin k → ℂ) (hfc : ∀ l p q, f l p q = sN • coordPt u (cc l p q))
    {Gl : Type} [CommGroup Gl] [Fintype Gl] [DecidableEq Gl] [MulAction Gl Lab] (gtr : Fin D → Gl)
    (hgtr : Function.Bijective gtr) (htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t) (ht₀ : gtr t₀ = 1)
    {shift : Fin D → Lab → Lab} (hT : CutPinTags R Pl O₀ cg gtr shift) (hdual : ∀ c, Pl.HasDual c)
    (hcup : CupStandard (R.regularFibre Pl) (Palette.stateCupA (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    (x₀ : Lab) (Y : Type) (y : Lab → Y) {qw : ℂ} (hqw : qw ≠ 0)
    (hdepY : CutCoeffDep Pl y) (hwtZ : ∀ x, CutCupAvg R Pl Z x y qw) :
    ∃ A : CutRecordAt.{0, 0} Lf hdiag scale frt hr₀ hrh₀ hW₀, SymPlGH.Paper.Section17.cutRecordAtReadsAll A := by
  unfold CutVacuumPin at hV
  unfold CutPinMul at hM
  unfold CutPinFamily at hF
  unfold CutPinTags at hT
  obtain ⟨hvac, hP0⟩ := hV
  obtain ⟨hNunit, hgm, hl, hr, hcomm, hassoc, hcancel⟩ := hM
  obtain ⟨hcomp, htot, hadj, hc, hca⟩ := hF
  obtain ⟨HG, hshift, hA⟩ := hT
  have hcross := Palette.crossFlips_of_pass hpass
  have zr := fun i => Palette.centre_zr Z R horth hpin hc' hmul hunit hcross hC laws hn Zb hk hscale hZ i
  have zo := Palette.centre_zo R horth laws hn Zb hk
  have zs := Palette.centre_zs Z R horth hpin hc' hmul hunit hcross hC laws hn Zb hk hscale hZ
  have hNunit' : unitReadA _ _ R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u = unitReadA _ _ R :=
    (congrArg (unitReadA _ _ R ≫ ·) hP0).trans hNunit
  have hN0 := Palette.neutralPin_of_eq horth hgm hl hP0
  have hsD : ((Real.sqrt Dk : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast Nat.pos_of_ne_zero hD
  have hcZ' : cZc ≠ 0 := mul_ne_zero (inv_ne_zero hsD) (inv_ne_zero (star_ne_zero.mpr hsN))
  have hcU : star cUc ≠ 0 :=
    star_ne_zero.mpr (mul_ne_zero (star_ne_zero.mpr hsN) (mul_ne_zero (inv_ne_zero hsD) (Nat.cast_ne_zero.mpr hD)))
  obtain ⟨hcopyA, hcZa⟩ := cutCentreConsts_mem_algNum hsNe Dk
  have hcga : cg ∈ algNum := by rw [hcgd]; exact Palette.sqrtNat_mem_algNum _
  have hsNa : sN ∈ algNum := by rw [hsNe]; exact Palette.sqrtNat_mem_algNum _
  have hQ₀ : R.G (Palette.stateVacPin _ _) = cg • statePinA _ _ R O₀ t₀ := by
    rw [hcgd]; exact Palette.stateVacPin_read _ _ R O₀ hvac
  have hA' : ∀ t, Pl.LabelSupport (R.pinned O₀ (Palette.stateReadA _ _) t) (fun a => gtr t • a) :=
    fun t => (funext (hshift t)) ▸ hA t
  have hsA : ∀ g h, (fun a => gtr (mulIdx g h) • a) = (fun a => gtr h • a) ∘ (fun a : Lab => gtr g • a) :=
    fun g h => funext fun a => by
      change gtr (mulIdx g h) • a = gtr h • gtr g • a
      rw [htm, mul_comm, SemigroupAction.mul_smul]
  obtain ⟨sT, sF, -, -, -, -, rq, hAdj⟩ := cutRQ_fields_at_chart_adj R Pl Z hZalg hZ O₀ laws hn Zb horth hmul hunit HG hgm hl
    hr hN0 hNunit' zr zo zs hsN hD hpass hcomm hassoc hcancel (hlet .even) hc hadd (inv_ne_zero hcg)
    (fun g => Palette.pinned_eq_smul_pin R O₀ hcg g) htot hvac hcU
    (fun i => Palette.unitReadA_centrePt R hunit laws hn Zb hk hsN i) hm (Palette.stateVacPin _ _)
    (Palette.stateVacPin_host _ _) hQ₀ f (fun i p q => sN • cc i p q)
    (fun i p q => (hfc i p q).trans (map_smul (coordPt u) sN (cc i p q)).symm) hblk hsA hA' hcomp hadj
    (Palette.statePZ_mul_self_of_centre horth hpin hc' hmul hunit hcross hC laws hn Zb hk hscale)
    (cUc * cUc)⁻¹ (inv_mul_cancel₀ (mul_ne_zero hcZ' hcZ')) hcopyA hKK hlet hcopy
    (fun i => by
      rw [hZ]
      exact Palette.centrePt_coproduct horth hpin hc' hmul hunit hcross hC laws hn Zb hk hscale hsN hD i)
    hcga hsNa hca (inv_mem hcga) hcZa
  have hOps := Palette.recordZ_opsLiteral_of_centre Z R O₀ horth hpin hc' hmul hunit hC laws hn Zb hk hscale Pl
    (barePlain ((recordZReading Z R).regularFibre Pl)) hKK hlet hcopy hcounit hZ hpass hsN hD
  have hvp : ∀ a : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA,
      a ≫ R.G (Palette.stateVacPin _ _) = a ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u := fun a => by
    rw [hQ₀.trans hP0.symm]
  obtain ⟨Dc, -, hDM⟩ := matrixUnitCoords_inverse R laws hn Zb horth hf hkB hblk hfc hsN
  have hfc' : ∀ i p q, f i p q =
      coordPt u ((fun t : Fin Zb.r × Fin B × Fin B => sN • cc t.1 t.2.1 t.2.2) (i, p, q)) :=
    fun i p q => (hfc i p q).trans (map_smul (coordPt u) sN (cc i p q)).symm
  obtain ⟨eΨ, eΦ, hE⟩ := exists_cutPlain_edgeLaws (pd := pdz) (Pl := Pl)
    (T := PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) hf (fun _ => rfl) (Nat.pos_of_ne_zero (NeZero.ne B))
    (cutEdgeSourceP_of_coords (cc := fun t : Fin Zb.r × Fin B × Fin B => sN • cc t.1 t.2.1 t.2.2) horth hDM hpass
      hvp (fun _ => rfl) hfc')
    (edgeLetter_val_eq (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀))
  obtain ⟨Lr⟩ := cutPlainRest_of_edge pdz R Pl laws hn Zb horth hf hkB hblk hfc hsN one_ne_zero
    (fun a => (hvp a).trans (one_smul ℂ _).symm) hE
  have hinv := gradeIdxInv_iff gtr hgtr htm hl
  let L := CutPlainRest.toLaws _ _ _ _ _ _ _ zr zo zs Lr hf rfl (fun _ => rfl)
    (fun Rf g l m => cutCup_tagSlide _ R Pl _ Rf
      (cutTagFib _ R Pl (cutProductPoints _ R O₀ laws hn Zb zr zo zs) _)
      (cutIotaA gtr hgtr Zb.r _) (fun g => Palette.tagA R O₀ u laws hn Zb cg (cutGyA _ g))
      (fun g a b => (cutTagFib_even _ R Pl _ g a b).trans (cutTagA_fibre _ R Pl O₀ laws hn Zb horth hmul hunit HG hgm
        hl hr hN0 hNunit' zr zo zs (fun j => Palette.centrePt_passes laws hn Zb hpass _ j) hsN hD (fun _ => rfl) _ a b))
      (fun g => Palette.tagA_cup_slide laws hn Zb horth hmul hunit HG hgm hl hr hN0 hNunit' hsN
        (Palette.gradeIdxInv hgtr) hinv (gradeIdxInv_involutive gtr hgtr) (cutGyA _ g)
        (cutGyA _ (cutIotaA gtr hgtr Zb.r _ g))
        ((congrArg (fun w => (finProdFinEquiv.symm w).1) ((congrArg (cutGyA _) (cutIotaA_even gtr hgtr Zb.r g)).trans
          (Equiv.apply_symm_apply _ _))).trans (tagSwap_fst gtr hgtr Zb.r _))
        ((congrArg (fun w => finProdFinEquiv.symm (finProdFinEquiv.symm w).2)
          ((congrArg (cutGyA _) (cutIotaA_even gtr hgtr Zb.r g)).trans (Equiv.apply_symm_apply _ _))).trans
          (tagSwap_blocks gtr hgtr Zb.r _)))
      g l m)
    hOps x₀ Y y qw hqw
    (fun m N _ hN w => cutCode_rval_dep _ R Pl hdepY (cutProductPoints _ R O₀ laws hn Zb zr zo zs) N hN w)
    (fun g => (Finset.sum_congr rfl fun b _ => congrArg (· * g (y b))
      (cutLoopWeight_record _ R Pl _ _ (Palette.recordZCupA Z).2 x₀ b)).trans (hwtZ x₀ g))
  obtain ⟨F, hF⟩ := cutFields_plain_weightsAll _ R Pl O₀ laws hn Zb horth hmul hunit HG hgm hl hr hP0 hNunit' zr zo zs
    (fun j => Palette.centrePt_passes laws hn Zb hpass _ j) hsN hD hm
    (cX := Palette.readXNorm c cg⁻¹ (sN * ((Real.sqrt Dk : ℝ) : ℂ)))
    (cV := (star cUc * star cUc * ((Zb.r : ℂ) * Zb.r))⁻¹) (sc := cutScaleOf sT sF) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)
    gtr hgtr hshift htm ht₀ f hf hblk (fun l p q => ⟨_, (hfc l p q).trans (map_smul (coordPt u) sN _).symm⟩) hkB
    hdual hcup rq L (fun x g => (Finset.sum_congr rfl fun b _ => congrArg (· * g (y b))
      (cutLoopWeight_record _ R Pl _ _ (Palette.recordZCupA Z).2 x b)).trans (hwtZ x g))
  exact ⟨{
    pd := _
    Q := Q
    d := d
    R := R
    Lab := Lab
    Pl := Pl
    Dp := D * (Zb.r * Zb.r)
    O := cutProductPoints _ R O₀ laws hn Zb zr zo zs
    Blk := Fin Zb.r
    B := B
    f := f
    F := F }, hF, hAdj⟩

end Centre

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading statePalette
  readANorm recordZPointsA PointsOrth MulCoords UnitCoords GradeTagsA GradedMulR statePinA unitReadA
  stateCodeVacuum stateCutReading stateCutPoints stateCutNeutralPt mulReadA PinScales PointsPass)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)

section SelCut


without_info_trees
open scoped Notation.Pd

without_info_trees
open scoped Notation.Wd

without_info_trees
open scoped Notation.OCd

without_info_trees
open scoped Notation.SR

without_info_trees
open scoped Notation.SO

without_info_trees
open scoped Notation.u0

without_info_trees
open scoped Notation.Plr

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "shr" => fun t => (letI := Sel.finiteLabels
  letI := completedUnitAction (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
    Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso
  rosterShift Sel (τ t))

without_info_trees
variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (Ssym : SymmetryInput G T monodromy)
  {Pc : Type} [Category.{0} Pc] [Preadditive Pc] [Linear ℂ Pc] [MonoidalCategory Pc]
  [MonoidalPreadditive Pc] [MonoidalLinear ℂ Pc] {paletteDagger : MonoidalDagger Pc}
  {J' : G.Even T ⥤ Center Pc} [J'.Braided] {dE : MonoidalDagger (G.Even T)}
  (Kf : DaggerFibre dE paletteDagger (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.Even T) (Y : Pc), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

without_info_trees
variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

without_info_trees
variable {Ag : Type} [_root_.Group Ag] (Sel : CompletedOrbitSelection (completedProjectionNorm N) Ag)

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] Palette.paletteOrbitCut_additive Palette.paletteOrbitCut_linear

without_info_trees
variable (R : GeneratedReading paletteDagger (statePalette Pd Wd)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)
  (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
    ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
      g ≫ (completedProjectionNorm N).dagger.adjoint g)
  {A : G.Even T}
  (ιN : (centralImage J').obj A ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj A))
  (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ A (Aᘁ)) (Kf.vectors.conjugate A (b i)) (b j) = if i = j then 1 else 0)
  (hι : ιN ≫ paletteDagger.adjoint ιN = 𝟙 _) {t₀ : Fin D}
  (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum Pd Wd) = O.pt t₀) {s₀ : ℂ} (hs₀ : s₀ ≠ 0) (hs₀r : star s₀ = s₀)
  (hpinP : paletteDagger.adjoint ιN ≫ ιN = s₀ • statePinA Pd Wd R O t₀)
  (m₀ : A ⊗ A ⟶ A) (hμ : (ιN ⊗ₘ ιN) ≫ mulReadA Pd Wd R ≫ paletteDagger.adjoint ιN =
    Functor.LaxMonoidal.μ (centralImage J') A A ≫ (centralImage J').map m₀)
  (η₀ : 𝟙_ (G.Even T) ⟶ A) (hη : unitReadA Pd Wd R ≫ paletteDagger.adjoint ιN =
    Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map η₀)
  (hC : (cupCoord (sectorNeutralMulCoord Kf b m₀) (sectorNeutralUnitCoord Kf b η₀))ᴴ *
    cupCoord (sectorNeutralMulCoord Kf b m₀) (sectorNeutralUnitCoord Kf b η₀) = 1)
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • sectorNeutralMulCoord Kf b m₀)
    (colOf (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀)) 1)
  (hn : star (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀) ⬝ᵥ (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀) = n)
  (Zb : (coordAlgebra laws hn).EvenBlocks) (hscale : Palette.pzScale Pd * s₀⁻¹ ^ 20 = sN * star sN)

include hb hι hvac hs₀ hs₀r hpinP hμ hη hC hscale squares laws hn Zb in
/-- **The inputs of the records assembly at the cut in the plain case at a selected orbit**
(Lemmas 17.27 and 17.19, Lemma 17.16): at the pointed cut category of a selected orbit, for points
of a neutral sector passing the
crossings literally whose range projection is the scaled pin of the vacuum grade, grades the read product and fixes
the read unit, the inputs at the cut by their producers (`CutRecordAt`) exist. The blocks of the coordinate algebra
have one nonzero dimension (`stateCut_blockDim`), the centre projection has a chart with algebraic entries
(`stateCut_exists_zChart`), the blocks have matrix units (`stateCut_stateMatrixUnits`), the scaled pins at the cut are
the grade tags of the roster (`stateCut_gradeTagsA_of_pins`), the closed scalars act at a roster label as their
reading at its left unit point (`selCut_coeffDep`), and the cup weights of the record cup average over the left unit
points (`recordZCut_cupWeight_average_of`) at every label of the roster; the rest is
`cutRecordAt_of_centre_weightsAll`, and the inputs have the weights of the loop at every label. -/
theorem selCut_cutRecordAt_weightsAll (hpass : PointsPass (SR) (u0)) {mN : ℕ} (hsNe : sN = ((Real.sqrt mN : ℝ) : ℂ))
    (hsN : sN ≠ 0) (hs₀d : s₀ = ((Real.sqrt (Pd).atoms.d : ℝ) : ℂ))
    (hgrL : ((paletteDagger.adjoint ιN ≫ ιN) ▷ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))) ≫
        mulReadA Pd Wd R ≫ (paletteDagger.adjoint ιN ≫ ιN) =
      ((paletteDagger.adjoint ιN ≫ ιN) ⊗ₘ (paletteDagger.adjoint ιN ≫ ιN)) ≫ mulReadA Pd Wd R)
    (hgrR : (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ◁ (paletteDagger.adjoint ιN ≫ ιN)) ≫
        mulReadA Pd Wd R ≫ (paletteDagger.adjoint ιN ≫ ιN) =
      ((paletteDagger.adjoint ιN ≫ ιN) ⊗ₘ (paletteDagger.adjoint ιN ≫ ιN)) ≫ mulReadA Pd Wd R)
    (hηP : unitReadA Pd Wd R ≫ (paletteDagger.adjoint ιN ≫ ιN) = unitReadA Pd Wd R)
    {mulIdx : Fin D → Fin D → Fin D}
    (hgm₀ : GradedMulR Pd Wd R (fun t => s₀ • statePinA Pd Wd R O t) mulIdx)
    (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
    (hcomm : ∀ g h, mulIdx g h = mulIdx h g) (hassoc : ∀ g h k, mulIdx (mulIdx g h) k = mulIdx g (mulIdx h k))
    (hcancel : ∀ g h k, mulIdx g k = mulIdx h k → g = h)
    (hunit₀ : unitReadA Pd Wd R ≫ (s₀ • statePinA Pd Wd R O t₀) = unitReadA Pd Wd R)
    (hcomp₀ : ∀ g g', (s₀ • statePinA Pd Wd R O g) ≫ (s₀ • statePinA Pd Wd R O g') =
      if g = g' then s₀ • statePinA Pd Wd R O g else 0)
    (htot₀ : ∑ g, s₀ • statePinA Pd Wd R O g = 𝟙 _)
    (hadj₀ : ∀ g, paletteDagger.adjoint (s₀ • statePinA Pd Wd R O g) = s₀ • statePinA Pd Wd R O g)
    {c : ℂ} (hc : c ≠ 0) (hca : c ∈ algNum) (hadd₀ : Palette.AddPassLiteral Pd Wd R O c mulIdx)
    (hKK : Palette.CodePassLiteral Pd Wd R O)
    (hlet : ∀ y, Palette.PassLiteral Pd Wd R O (.letter (some y)) (Palette.stateCodePassage Pd Wd (.letter (some y))))
    (hcopy : Palette.CopyPassLiteral Pd Wd R O) (hcounit : Palette.CounitPassLiteral Pd Wd R O)
    (τ : Fin D → Ag) (hτ : Function.Bijective τ)
    (hA : haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
      ∀ t, (Plr).LabelSupport ((SR).pinned (SO) (Palette.stateReadA Pd Wd) t) ((shr) t))
    {Gl : Type} [CommGroup Gl] [Fintype Gl] [DecidableEq Gl] [MulAction Gl (OrbitRoster Sel)]
    (gtr : Fin D → Gl) (hgtr : Function.Bijective gtr) (hshift : ∀ t (a : OrbitRoster Sel), (shr) t a = gtr t • a)
    (htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t) (ht₀ : gtr t₀ = 1)
    (hcup : haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
      CupStandard ((SR).regularFibre (Plr)) (Palette.stateCupA Pd Wd))
    {z : ℂ} (hz : z ≠ 0)
    (hpal : ∀ t, (R.e₀.inv ≫ R.G (Palette.stateCupA Pd Wd)) ≫
      ((R.e (Word.letter (some CompiledLetter.even : PLetter Lf.period))
          (Word.letter (some CompiledLetter.even : PLetter Lf.period))).hom ≫
        ((s₀ • statePinA Pd Wd R O t) ▷ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))) ≫
          (R.e (Word.letter (some CompiledLetter.even : PLetter Lf.period))
            (Word.letter (some CompiledLetter.even : PLetter Lf.period))).inv) ≫
        paletteDagger.adjoint (R.e₀.inv ≫ R.G (Palette.stateCupA Pd Wd)) = z • 𝟙 _) :
    ∃ A : CutRecordAt.{0, 0} Lf hdiag scale frt hr₀ hrh₀ hW₀, SymPlGH.Paper.Section17.cutRecordAtReadsAll A := by
  have := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
  have hcross := Palette.crossFlips_of_pass hpass
  have horth := Palette.stateCut_pointsOrth Pd Wd Ssym Kf passageUnitary N Sel R hR ιN b hb hι
  have hpin := Palette.stateCut_pinScales Pd Wd Ssym Kf passageUnitary N Sel R hR O ιN b hb hvac hs₀ hpinP
  have hc' : star s₀⁻¹ = s₀⁻¹ := by rw [star_inv₀, hs₀r]
  have hmul := Palette.stateCut_mulCoords Pd Wd Ssym Kf passageUnitary N Sel R hR ιN b m₀ hμ
  have hunit := Palette.stateCut_unitCoords Pd Wd Ssym Kf passageUnitary N Sel R hR ιN b η₀ hη
  have hsNr : star sN = sN := by rw [hsNe, Complex.star_def, Complex.conj_ofReal]
  have hm := selCut_blocks_ne_zero Ssym Kf passageUnitary N Sel R hR O squares ιN b hb hvac hs₀ hpinP m₀ η₀ laws hn Zb
  have hD0 : NeZero D := ⟨(Fin.pos t₀).ne'⟩
  obtain ⟨Dk, hD, hk⟩ := Palette.stateCut_blockDim Pd Wd Ssym Kf passageUnitary N Sel R hR O ιN b hb hι hvac hs₀ hs₀r
    hpinP m₀ hμ η₀ hη hC laws hn Zb hscale hcross hsN
  obtain ⟨Z, hZ, hZalg⟩ := Palette.stateCut_exists_zChart Pd Wd Ssym Kf passageUnitary N Sel R hR O ιN b hb hι hvac
    hs₀ hs₀r hpinP m₀ hμ η₀ hη hC laws hn Zb hscale hcross hk
  obtain ⟨cc, f, hf, hkB, hblk, hfc, -⟩ := Palette.stateCut_stateMatrixUnits Pd Wd Ssym Kf passageUnitary N Sel R hR
    ιN b hb hι m₀ hμ η₀ hη hgrL hgrR hηP laws hn hsNr hsN Zb hk
  have hB : NeZero (Nat.sqrt Dk) := ⟨fun h0 => hD (by
    have e := (hk ⟨0, Nat.pos_of_ne_zero hm⟩).symm.trans (hkB ⟨0, Nat.pos_of_ne_zero hm⟩)
    rw [e, h0]
    rfl)⟩
  have HG' := Palette.stateCut_gradeTagsA_of_pins Pd Wd Ssym Kf passageUnitary N Sel R hR O squares s₀ (shr)
    (fun t => (hcomp₀ t t).trans (ite_eq_left rfl)) (fun t s h => (hcomp₀ t s).trans (ite_eq_right h)) hadj₀ htot₀
    (fun t => Palette.stateCut_mapPin_labelSupport Pd Wd Ssym Kf passageUnitary N Sel R hR O squares t (hA t))
  have HG := Eq.mp (congrArg (fun x => GradeTagsA Pd Wd (SR) (Plr) x (shr))
    (funext (Palette.stateCut_gradeOf_eq Pd Wd Ssym Kf passageUnitary N Sel R hR O s₀))) HG'
  have hqw : ((Fintype.card (Fin D) : ℕ) : ℂ) * z ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by rw [Fintype.card_fin]; exact (Fin.pos t₀).ne')) hz
  have a1 := Palette.stateCut_vacuum Pd Wd Ssym Kf passageUnitary N Sel R hR O hvac
  have a2 := Palette.stateCut_neutralPt_proj Pd Wd Ssym Kf passageUnitary N Sel R hR O ιN b hb hpinP
  have a3 := Palette.stateCut_pins_unitNeutral Pd Wd Ssym Kf passageUnitary N Sel R hR O s₀ hunit₀
  have a4 := Palette.stateCut_pins_gradedMulR Pd Wd Ssym Kf passageUnitary N Sel R hR O s₀ hgm₀
  have a5 := Palette.stateCut_pins_comp Pd Wd Ssym Kf passageUnitary N Sel R hR O s₀ hcomp₀
  have a6 := Palette.stateCut_pins_total Pd Wd Ssym Kf passageUnitary N Sel R hR O s₀ htot₀
  have a7 := Palette.stateCut_pins_adj Pd Wd Ssym Kf passageUnitary N Sel R hR O s₀ hadj₀
  have a8 := Palette.stateCutPoints_add Pd Wd Kf passageUnitary N Sel R hR O hadd₀
  have a9 := Palette.stateCutPoints_codePass Pd Wd Kf passageUnitary N Sel R hR O hKK
  have a10 := fun y => Palette.stateCutPoints_pass Pd Wd Kf passageUnitary N Sel R hR O (hlet y)
  have a11 := Palette.stateCutPoints_copy Pd Wd Kf passageUnitary N Sel R hR O hcopy
  have a12 := Palette.stateCutPoints_counit Pd Wd Kf passageUnitary N Sel R hR O hcounit
  have a13 := orbitRosterPointed_hasDual Sel squares
  have a14 := selCut_coeffDep Ssym Kf passageUnitary N Sel squares
  have a15 := fun x => selCut_cupAvg Ssym Kf passageUnitary N Sel R hR O squares Z s₀ z τ hτ HG' hpal x
  have pV := selCut_vacuumPin_of Ssym Kf passageUnitary N Sel R hR (SO) (u0) s₀ t₀ a1 a2
  have pM := selCut_pinMul_of Ssym Kf passageUnitary N Sel R hR (SO) s₀ t₀ mulIdx a3 a4 hl hr hcomm hassoc hcancel
  have pF := selCut_pinFamily_of Ssym Kf passageUnitary N Sel R hR (SO) s₀ c a5 a6 a7 hc hca
  have pT := selCut_pinTags_of Ssym Kf passageUnitary N Sel R hR squares (SO) s₀ gtr (shr) HG hshift hA
  have A := cutRecordAt_of_centre_weightsAll (SR) (Plr) (SO) laws hn Zb horth hmul hunit hpin hc' hpass hC hscale hsNe hsN hm hk
    hD Z hZalg hZ hs₀ hs₀d pV pM pF a8 a9 a10 a11 a12 f hf hkB hblk cc hfc gtr hgtr htm ht₀ pT a13 hcup
    (Classical.choice (orbitRoster_nonempty Ssym Kf passageUnitary N Sel)) (Palette.OrbitPoint Sel)
    (Palette.rosterLeftPoint Sel) hqw a14 a15
  exact A

end SelCut

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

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

section Link

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]

open scoped Notation.Pd Notation.Wd

variable {Φ : TypedFamily (liftAlph Lf (Pd).hdiag (Pd).frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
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

open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

attribute [local irreducible] paletteInclusion in
include hτ hr hvac hscale hb hC Zb hL hS plain hpair in
/-- **The inputs of the records assembly at the cut of the palette with the extras in the plain
case** (Lemmas 17.27, 17.19 and 17.16): when the grades have the rank of the atoms and the opened points of the code
pass the code maps, the letters, the copies and the counits literally, then with an even neutral part whose points pass
the crossings literally at the cut, a unitary matrix of cup coordinates and a standard read cup of the strand over the
roster, the inputs at the cut by their producers exist with the weights of the loop at every label (Lemma 17.24;
`selCut_cutRecordAt_weightsAll`). -/
theorem _root_.SymPlGH.Paper.Section17.stateNeutralCut_cutRecordAt_weightsAll (hd : G.d = (Pd).atoms.d)
    (hKK : Palette.CodePassLiteral Pd Wd (statePaletteReading Pd Wd Kc hG char D₁)
      (statePalettePoints Pd Wd Kc hG char D₁ hK))
    (hlet : ∀ y, Palette.PassLiteral Pd Wd (statePaletteReading Pd Wd Kc hG char D₁)
      (statePalettePoints Pd Wd Kc hG char D₁ hK) (.letter (some y))
      (Palette.stateCodePassage Pd Wd (.letter (some y))))
    (hcopy : Palette.CopyPassLiteral Pd Wd (statePaletteReading Pd Wd Kc hG char D₁)
      (statePalettePoints Pd Wd Kc hG char D₁ hK))
    (hcounit : Palette.CounitPassLiteral Pd Wd (statePaletteReading Pd Wd Kc hG char D₁)
      (statePalettePoints Pd Wd Kc hG char D₁ hK))
    (hpass : Palette.PointsPass (stateCutReading Pd Wd Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
        (statePaletteReading_unitDetects Pd Wd Kc hG char D₁))
      (stateCutNeutralPt Pd Wd Ssym Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
        (statePaletteReading_unitDetects Pd Wd Kc hG char D₁) (stateNeutralι D₁ τ hsa htw) b))
    (hcup : CupStandard (orbitCutRegularFibre S squares (stateCutReading Pd Wd Kf passageUnitary N S
      (statePaletteReading Pd Wd Kc hG char D₁) (statePaletteReading_unitDetects Pd Wd Kc hG char D₁)))
        (Palette.stateCupA Pd Wd)) :
    ∃ A : CutRecordAt.{0, 0} Lf hdiag scale frt hr₀ hrh₀ hW₀, SymPlGH.Paper.Section17.cutRecordAtReadsAll A := by
  let := Palette.stateCutAction Pd Wd Kc hG char G Ssym Kf passageUnitary N S hS plain squares
  have hpin := Palette.stateNeutralι_adjoint_comp_pin (P := Pd) (words := Wd) (Kc := Kc) (hG := hG) (char := char)
    (D₁ := D₁) (G := G) (hK := hK) (τ := τ) (hτ := hτ) (hr := hr) (hlabel := hlabel) (hsa := hsa) (htw := htw)
  have hgrL := graded_of_eq hpin.symm (Palette.stateNeutralPin_graded Pd Wd Kc hG char D₁ G hK hr hlabel)
  have hgrR := Palette.graded_right_of_eq _ hpin.symm
    (Palette.stateNeutralPin_graded_right Pd Wd Kc hG char D₁ G hK hr hlabel)
  have hηP := unit_fixed_of_eq hpin.symm
    (Palette.statePalette_unitNeutral Pd Wd Kc hG char D₁ G hK hr hlabel)
  have hs₀r := Palette.star_sqrt_grades_d Pd Wd Kc hG char G
  have hs₀d : ((Real.sqrt G.d : ℝ) : ℂ) = ((Real.sqrt (Pd).atoms.d : ℝ) : ℂ) := by
    rw [hd]
  have hcomp₀ := comp_eq_ite_of_idem_orth _
    (fun g => Palette.statePalette_pinA_idem Pd Wd Kc hG char D₁ hK G hr hlabel g)
    (fun g g' h => Palette.statePalette_pinA_orth Pd Wd Kc hG char D₁ hK G hr hlabel g g' h)
  have hc : (((Real.sqrt G.d : ℝ) : ℂ) * (Fintype.card G.Γ : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (Palette.sqrt_grades_d_ne_zero Pd Wd Kc hG char G)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  have hca : (((Real.sqrt G.d : ℝ) : ℂ) * (Fintype.card G.Γ : ℂ))⁻¹ ∈
      SymPlGH.Evaluation.Odd.Overlap.ShiftClock.algNum :=
    inv_mem (mul_mem (Palette.sqrtNat_mem_algNum _) (natCast_mem_algNum _))
  have e1 := Palette.stateNeutralι_comp_adjoint D₁ τ hτ hsa htw
  have e2 := Palette.sqrt_grades_d_ne_zero Pd Wd Kc hG char G
  have e3 := Palette.stateNeutralι_mulReadA D₁ τ hτ hsa htw
  have e4 := Palette.stateNeutralι_unitReadA D₁ τ hτ hsa htw
  have e5 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hC
  have e6 := Palette.statePalette_gradedMulR Pd Wd Kc hG char D₁ G hK hr hlabel
  have e7 := Palette.statePalette_unitNeutral Pd Wd Kc hG char D₁ G hK hr hlabel
  have e8 := Palette.statePalette_pinA_total Pd Wd Kc hG char D₁ hK G hr hlabel
  have e9 := Palette.statePalette_pinA_adj Pd Wd Kc hG char D₁ hK G hr hlabel
  have e10 := Palette.statePalette_addPassLiteral Pd Wd Kc hG char D₁ G hK hr hlabel (hlet .even)
  have e15 := Palette.stateCut_tagLabel_bijective Pd Wd Kc hG char G Ssym hS plain hlabel
  have e16 := fun t => Palette.orbitRosterPointed_labelSupport Kf passageUnitary N S squares
    (Palette.statePaletteCut_gradeLabel Pd Wd Kc hG char D₁ hK G Ssym Kf passageUnitary τ N S hr hL hS plain
      hlabel squares t)
  have e17 := Palette.statePalette_cupClosure Pd Wd Kc hG char D₁ G hK hr hlabel hpair
  have hb' := tagGrade_bijective Pd Wd Kc hG char G hlabel
  have e18 := fun t a => (rosterAction_smul S squares (gradeLabelOf Ssym hS) (gradeLabelOf_mul Ssym hS plain)
    (tagGrade Pd Wd Kc hG char G hlabel t) a).symm
  exact SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.selCut_cutRecordAt_weightsAll Ssym Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
    (statePaletteReading_unitDetects Pd Wd Kc hG char D₁) (statePalettePoints Pd Wd Kc hG char D₁ hK) squares
    (stateNeutralι D₁ τ hsa htw) b hb e1 hvac e2 hs₀r hpin (stateNeutralEvenMul hsa htw) e3
    (stateNeutralEvenUnit hsa htw) e4 e5 _ _ Zb hscale hpass rfl (Palette.sqrt_card_grades_ne_zero (G := G)) hs₀d
    hgrL hgrR hηP e6 (Palette.gradeIdxMul_one_left hb') (Palette.gradeIdxMul_one_right hb')
    (Palette.gradeIdxMul_comm hb') (Palette.gradeIdxMul_assoc hb')
    (fun g h k e => Palette.gradeIdxMul_right_cancel hb' k e) e7 hcomp₀ e8 e9 hc hca e10 hKK hlet hcopy hcounit
    (fun t => gradeLabelOf Ssym hS (tagGrade Pd Wd Kc hG char G hlabel t)) e15 e16
    (tagGrade Pd Wd Kc hG char G hlabel) hb' e18 (Palette.gradeIdxMul_apply hb')
    (Palette.gradeIdxOne_apply hb') hcup (Nat.cast_ne_zero.mpr G.d_pos.ne') e17

end Link

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
