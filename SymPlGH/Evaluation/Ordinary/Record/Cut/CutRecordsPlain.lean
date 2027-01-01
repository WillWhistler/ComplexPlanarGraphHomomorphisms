module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRQAtChart
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreTags
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreTagFamilies
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreLines
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreCups
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The inputs of the records assembly at the cut in the plain case

See Lemma 17.16. At a reading of the palette with field lines
on states with points of a neutral sector, a coordinate algebra with even blocks, normalized block points resolving the
centre projection at a chart of the record code letter, grade factors with label shifts by a bijective grading, and
matrix units of the blocks, the opened points of the code letter at the cut are the product points of the opened
points of the code and the normalized block points (`cutProductPoints`). The inputs of the records assembly at the cut
by their producers (`CutFields`) exist there when the maps read by the assembly have the controlled projectors of the
chart (`CutRQFields`), the read cup of the strand is standard, and the code maps, the cups sliding the tags, the unit
laws of the coupon maps and the loop average have their laws (`CutPlainLaws`; `cutFields_plain`): the tags of the
strand are the refined tags `(t, (i, j))` with their grades, partners and blocks, of rank at most `B²`
(`cutTagFamilies`, `cutTagA_rank`, `cutTagA_gradeSum`, `cutTagA_blocks`), there is no multiplicity
(`multResolution_one`), the cups of the letters are standard with adjoint caps (`cutCup_standard`, `cutCap_adjoint`),
and the lines are the permutations of the fibre (`cutLineR`).
-/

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

/-- **The opened points of the code letter at the cut**: the product points of the opened points of the code and the
normalized block points, read in the range of the letters of the record. -/
def cutProductPoints :
    OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) (D * (Zb.r * Zb.r)) :=
  recordZPointsA pd.Z O₀ laws hn Zb zr zo zs

open scoped Notation.Oz_Cf

open SymPlGH.Evaluation.Ordinary.Palette (RoleParity StateMatrixUnits)

/-- **The laws of the coupon maps, the cups sliding the tags and the loop average at the cut in the plain case**
(Lemma 17.27): the data and laws of the inputs of the records assembly at the cut not produced from the tags, the
controlled projectors and the lines. -/
structure CutPlainLaws {B : ℕ} (f : Fin Zb.r → Fin B → Fin B → (𝟙_ _ ⟶ R.w αA)) {Gl : Type}
    [CommGroup Gl] [MulAction Gl Lab] (gtr : Fin D → Gl) (hgtr : Function.Bijective gtr) : Type 1 where
  hAw : pd.Aw = αA
  impl : GateImpls (Fin Zb.r) B Lf.period Lab
  x₀ : Lab
  Y : Type
  y : Lab → Y
  qw : ℂ
  hqw : qw ≠ 0
  hOps : OpsLiteral ((Palette.recordZReading pd.Z R).openedCodeFibre Pl Oz
      (barePlain ((Palette.recordZReading pd.Z R).regularFibre Pl)))
    (Palette.recordZCodeOps _ _ pd.Z pd.cCopy pd.cCounit)
  hC3 : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
      (g : cutGy (D * (Zb.r * Zb.r)) (cutA Tu Rf))
      (l m : Lab),
    cutTagFib pd R Pl Oz (cutA Tu Rf) g l m *
        cupKBA (physRoles Tu Rf) (Pp).fibre (physLetterT Tu Rf) (cutLB Tu Rf) l m =
      cupKBA (physRoles Tu Rf) (Pp).fibre (physLetterT Tu Rf) (cutLB Tu Rf) l m *
        (cutTagFib pd R Pl Oz (cutA Tu Rf) (cutIotaA gtr hgtr Zb.r (cutA Tu Rf) g) m l)ᵀ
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
    LeftActLaws pd (cutActLXG pd Tu Rf o hcu hca h₁ h₂ h₃ h₄)
      (pd.RP (compiledLetterIdx Lf.period (.odd o))) (cutMulG pd Tu Rf hc hw₁ hw₂)
        (cutUnitG pd Tu Rf hr hv₀ hv₁) ∧
      RightActLaws pd (cutActRXG pd Tu Rf o hs hs₁ hs₂)
        (pd.RP (compiledLetterIdx Lf.period (.odd o))) (cutMulG pd Tu Rf hc hw₁ hw₂)
        (cutUnitG pd Tu Rf hr hv₀ hv₁)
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
  hmSplit : UnitLawSplit Tu Pp mL mR
  hmCup : UnitLawCup Tu Pp mL mR
  hmCap : UnitLawCap Tu Pp mL mR
  hmEdge : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) i p q (a c : Lab),
    cutShape Tu Rf Pp (unitConjF (impl.edgeΨ o a c) mL) (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.edge o) h a c =
      cutRoleF Tu Rf Pp (.edge o) h a c * cutShape Tu Rf Pp mR (cutSigIn Tu Rf (.edge o)) 0 i q p a c ∧
    cutShape Tu Rf Pp (unitConjF (impl.edgeΦ o a c) mR) (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.edge o) h a c =
      cutRoleF Tu Rf Pp (.edge o) h a c * cutShape Tu Rf Pp mL (cutSigIn Tu Rf (.edge o)) 0 i q p a c
  hmEvenField : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.evenField r)))) i p q (a c : Lab),
    cutShape Tu Rf Pp (unitConjF (impl.evenFieldL r a c) mL) (cutSigOut Tu Rf (.evenField r)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.evenField r) h a c =
      cutRoleF Tu Rf Pp (.evenField r) h a c * cutShape Tu Rf Pp mL (cutSigIn Tu Rf (.evenField r)) 1 i p q a c ∧
    cutShape Tu Rf Pp (unitConjF (impl.evenFieldR r a c) mR) (cutSigOut Tu Rf (.evenField r)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.evenField r) h a c =
      cutRoleF Tu Rf Pp (.evenField r) h a c * cutShape Tu Rf Pp mR (cutSigIn Tu Rf (.evenField r)) 1 i p q a c
  hmOddField : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.oddField r o)))) i p q (a c : Lab),
    cutShape Tu Rf Pp (unitConjF (impl.oddFieldL r o a c) mL) (cutSigOut Tu Rf (.oddField r o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.oddField r o) h a c =
      cutRoleF Tu Rf Pp (.oddField r o) h a c * cutShape Tu Rf Pp mL (cutSigIn Tu Rf (.oddField r o)) 1 i p q a c ∧
    cutShape Tu Rf Pp (unitConjF (impl.oddFieldR r o a c) mR) (cutSigOut Tu Rf (.oddField r o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.oddField r o) h a c =
      cutRoleF Tu Rf Pp (.oddField r o) h a c * cutShape Tu Rf Pp mR (cutSigIn Tu Rf (.oddField r o)) 1 i p q a c
  hmOddLeaf : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.oddLeaf r o)))) i p q (a c : Lab),
    cutRoleF Tu Rf Pp (.oddLeaf r o) h a c *
        cutShape Tu Rf Pp (unitConjF (impl.oddLeaf r o a c) mL) (cutSigIn Tu Rf (.oddLeaf r o)) 1 i p q a c =
      cutRoleF Tu Rf Pp (.oddLeaf r o) h a c * cutShape Tu Rf Pp mR (cutSigIn Tu Rf (.oddLeaf r o)) 1 i p q a c
  hmExch : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (ℓ : LineLetter Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ o)))) i p q (a c : Lab),
    cutShape Tu Rf Pp (unitConjF (impl.exchL ℓ o a c) mL) (cutSigOut Tu Rf (.exch ℓ o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.exch ℓ o) h a c =
      cutRoleF Tu Rf Pp (.exch ℓ o) h a c * cutShape Tu Rf Pp mL (cutSigIn Tu Rf (.exch ℓ o)) 1 i p q a c ∧
    cutShape Tu Rf Pp (unitConjF (impl.exchR ℓ o a c) mR) (cutSigOut Tu Rf (.exch ℓ o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.exch ℓ o) h a c =
      cutRoleF Tu Rf Pp (.exch ℓ o) h a c * cutShape Tu Rf Pp mR (cutSigIn Tu Rf (.exch ℓ o)) 1 i p q a c
  hmBlock : UnitLawBlock Tu Pp mL mR
  hmBend : UnitLawBend Tu Pp mL mR
  hdep : ∀ (m : ℕ) (N : Mat (cutPalB pd).dim (kWord (ι := CompiledLetter Lf.period) m) .empty)
      (_ : RReal (F := cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ pd.Z) N)
    (hN : N ∈ (cutPalB pd).homSpan (kWord (ι := CompiledLetter Lf.period) m) .empty)
    (w : PIdx (D * (Zb.r * Zb.r)) (kWord (ι := CompiledLetter Lf.period) m)),
    ∃ g : Y → ℂ, ∀ b, rval Cf b N hN w = g (y b)
  hwt : ∀ g : Y → ℂ, ∑ b, loopWeight (Pp).fibre pd.ω pd.ω_memB x₀ b * g (y b) =
    qw * ((Fintype.card Lab : ℂ)⁻¹ * ∑ x, g (y x))

include horth hmul hunit HG hgm hl hr hP0 hNunit hpassZ in
/-- **The inputs of the records assembly at the cut in the plain case** (Lemma 17.27): at the product points of the
opened points of the code and the normalized block points, with the refined tags of the strand, no multiplicity, the
permutations of the lines, the controlled projectors of the chart and the laws of the code maps, the cups, the unit
laws and the loop average. -/
theorem cutFields_plain (hsN : sN ≠ 0) (hD : Dk ≠ 0) [NeZero D] (hm : Zb.r ≠ 0) {cX cV : ℂ}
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
    (L : CutPlainLaws pd R Pl O₀ laws hn Zb zr zo zs f gtr hgtr) :
    Nonempty (CutFields pd R Pl Oz B f) := by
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
    hwt := L.hwt }⟩

end Tags

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
