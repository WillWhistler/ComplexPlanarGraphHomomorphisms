module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionCore
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionTagsMove
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGradeProducer
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCouponReads
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutReadProjRoles
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreSums
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The regular facts of the inputs at the cut on the fermionic fibre from their producers

Lemmas 17.16 and 17.19. The regular facts of the
inputs of the records assembly at the cut outside the plain case (`CutFieldsF`) come from the producers of the
records assembly on the regular fibre over the labels `(c, s)` of the pairs, with the grades acting on the pairs
(`CutFieldsFP`, `CutFieldsFP.fields`): the tags of the letters are the fibres of a complete family of orthogonal
self-adjoint idempotents of the strand with the pair support of their grades (`cutTagFibT`), the sums, absorptions and
squares of the controlled projectors are read from the components at the compiled letters (`cutRQ_sum_field`,
`cutRQ_projR_field`, `cutRQ_sq_field`, `cutReadProj_fibre_idem`), and the grade laws of the copy, the counit and the
root from the grade factors of the tags (`cutCore_hGRcopy_of_pins` and its companions).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity StateMatrixUnits GradeFactorsA GradedMulR
  gradeOf unitReadA)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open scoped Matrix

universe u v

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
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)

open scoped Notation.Tu Notation.RgR_PpR Notation.CR Notation.RgF Notation.PpF_parF
set_option hygiene false in
local notation "TfF" => fun (y : PLetter Lf.period) (g : cutGy nT y) =>
  (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl tA y g)
open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

section Grades

variable {nT : ℕ}

/-- **The grades of the tags over the pairs**: the grade of a tag on `A`, the unit elsewhere. -/
def cutGrOfF {Gl : Type} [One Gl] (gtag : Fin nT → Gl) : ∀ y : PLetter Lf.period, cutGy nT y → Gl :=
  fun y g => if hy : y = cutL .even then gtag (cutGyAt nT hy g) else 1

/-- The grade of a strand tag at the fermionic cut is `gtag` applied to its decoded index. -/
theorem cutGrOfF_even {Gl : Type} [One Gl] (gtag : Fin nT → Gl) (g : cutGy (Lf := Lf) nT (cutL .even)) :
    cutGrOfF gtag (cutL .even) g = gtag (cutGyA nT g) :=
  dite_eq_left rfl

/-- **A tag of `A` over the pairs moves the pairs by its grade** when its idempotent has the pair support of the
grade. -/
theorem cutTagFibT_shiftF {Gl : Type} [_root_.Group Gl] [MulAction Gl J₀] (gtag : Fin nT → Gl)
    (T : Fin nT → (R.w αA ⟶ R.w αA)) (hsupp : ∀ w, Pl.PairSupport (T w) fun a => gtag w • a)
    (y : PLetter Lf.period) (hy : y = cutL .even) (g : cutGy nT y) (a c : J₀) (s : Bool)
    (hne : cutTagFibT pd R Pl T y g (a, false) (c, s) ≠ 0) : c = cutGrOfF gtag y g • a := by
  subst hy
  rw [cutGrOfF_even]
  by_contra hb
  apply hne
  rw [cutTagFibT_even]
  exact GeneratedReading.fibreMor_eq_zero_of_pairSupport (cutReadingB pd R) Pl
    (strandConj_pairSupport pd R Pl (hsupp _)) s hb

end Grades

/-- **The regular facts of the inputs of the records assembly at the cut on the fermionic fibre, by their
producers** (Lemmas 17.27 and 17.16): the data of `CutFieldsF` with the tags of `A` given by a complete family
of orthogonal self-adjoint idempotents of the strand with the pair support of their grades and a bound of the ranks
of their fibres over the pairs, the controlled projectors given by their components at the compiled letters, and the
grade laws by grade factors of the tags. -/
structure CutFieldsFP where
  -- grades acting on the pairs
  Gl : Type
  [gG : CommGroup Gl]
  [fG : Fintype Gl]
  [dG : DecidableEq Gl]
  [aG : MulAction Gl J₀]
  [nD : NeZero Dp]
  tagTr : Fin Dp → Gl
  -- the code maps are literal on the regular fibre
  hOpsR : OpsLiteral CR (cutOpsB pd)
  -- the lines on the regular fibre
  lineR : LineLetter Lf.period → Equiv.Perm (J₀ × Bool)
  hlinesR : ∀ (ℓ : LineLetter Lf.period) (b c : J₀ × Bool),
    Fintype.card ((RgR).Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) b c) = if c = lineR ℓ b then 1 else 0
  hLdualR : ∀ (r : Fin Lf.period) (b : Bool) (m : J₀ × Bool), lineR (-r, !b) (lineR (r, b) m) = m
  -- the tags of the letters on the regular fibre, commuting with the move, the grades moving the pairs
  nT : ℕ
  tA : Fin nT → (R.w αA ⟶ R.w αA)
  gtag : Fin nT → Gl
  mT : ℕ
  htAadj : ∀ w, (DaggerKaroubi.monoidalDagger d).adjoint (tA w) = tA w
  htAcomp : ∀ w w', tA w ≫ tA w' = if w = w' then tA w else 0
  htAsum : ∑ w, tA w = 𝟙 _
  htArank : ∀ w (a c : J₀),
    ((cutReadingB pd R).fibreMor Pl (strandConj pd R (tA w)) (a, false) (c, false)).rank +
      ((cutReadingB pd R).fibreMor Pl (strandConj pd R (tA w)) (a, false) (c, true)).rank ≤ mT
  htAsupp : ∀ w, Pl.PairSupport (tA w) fun a => gtag w • a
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
  tagIx : ∀ x : Fin (Fintype.card (CompiledLetter Lf.period)), Fin Dp →
    cutGy nT (some ((compiledLetterIdx Lf.period).symm x))
  htagIx : Function.Injective (tagIx (compiledLetterIdx Lf.period .even))
  htagGrade : ∀ v, cutGrOfF gtag (cutL .even) (tagIx (compiledLetterIdx Lf.period .even) v) = tagTr v
  hxShiftR : ∀ (b : Bool) (l l' : J₀) (s : Bool), (RgR).Idx (.letter (cutL (.odd b))) (l, false) (l', s) →
    ∃ g : Gl, g • l = l'
  ιA : ∀ y, cutGy nT y → cutGy nT y
  hιA : Function.Involutive (ιA (cutL .even))
  hιg : ∀ g, cutGrOfF gtag (cutL .even) (ιA (cutL .even) g) = (cutGrOfF gtag (cutL .even) g)⁻¹
  -- the cups of the letters
  hcupStdR : ∀ x : CompiledLetter Lf.period,
    CupStandard RgR ⟨(cutPalB pd).read' (.gen ⟨.cup x, rfl, rfl⟩), (cutPalB pd).read_mem _⟩
  hC3R : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (g : cutGy nT (cutA Tu Rf))
    (l m : J₀ × Bool),
    cutTagFibT pd R Pl tA _ g l m * cupKBA (physRoles Tu Rf) (PpR).fibre (physLetterT Tu Rf) (cutLB Tu Rf) l m =
      cupKBA (physRoles Tu Rf) (PpR).fibre (physLetterT Tu Rf) (cutLB Tu Rf) l m *
        (cutTagFibT pd R Pl tA _ (ιA _ g) m l)ᵀ
  hC2F : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (x : CompiledLetter Lf.period) (l m : J₀),
    capKB (physRoles Tu Rf) (PpF).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x m l =
      (cupKB (physRoles Tu Rf) (PpF).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x l m)ᴴ
  -- the controlled projectors
  hRQalg : ∀ x i j, IsAlgebraic ℚ (pd.RQ x i j)
  hRQAR : ∀ (v : Fin Dp) (b c : J₀ × Bool),
    codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period .even), pd.RQ_memB _⟩ b c v =
      cutTagFibT pd R Pl tA (cutL .even) (tagIx (compiledLetterIdx Lf.period .even) v) b c
  hRQXR : ∀ (o : Bool) (v : Fin Dp) (b c : J₀), c ≠ tagTr v • b → ∀ s : Bool,
    codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ (b, false) (c, s) v = 0
  cA : ℂ
  cX : ℂ
  cV : ℂ
  sc : CompiledLetter Lf.period → ℂ
  h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z cA cX cV ((compiledLetterIdx Lf.period).symm x)
  hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x)
  hsc : ∀ x, pd.rqScale x = sc ((compiledLetterIdx Lf.period).symm x)
  hallSum : ∀ (c : CompiledLetter Lf.period)
    (hB : cutRQc _ _ pd.Z cA cX cV c ∈ (cutPalB pd).homSpan (.letter (some c))
      (.tensor (.letter none) (.letter (some c))))
    (hP : Palette.cutReadProj pd.Z c ∈ (cutPalB pd).homSpan (.letter (some c)) (.letter (some c)))
    (a b : J₀ × Bool),
    ∑ t, codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t = (cutFibre pd R Pl).map ⟨_, hP⟩ a b
  hallProj : ∀ (c : CompiledLetter Lf.period)
    (hB : cutRQc _ _ pd.Z cA cX cV c ∈ (cutPalB pd).homSpan (.letter (some c))
      (.tensor (.letter none) (.letter (some c))))
    (hP : Palette.cutReadProj pd.Z c ∈ (cutPalB pd).homSpan (.letter (some c)) (.letter (some c))) (t : Fin Dp)
    (a b : J₀ × Bool),
    codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t * (cutFibre pd R Pl).map ⟨_, hP⟩ a b =
        codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t ∧
      (cutFibre pd R Pl).map ⟨_, hP⟩ a b * codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t =
        codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t
  hScale : ∀ x, pd.rqScale x ≠ 0
  hScaleA : pd.rqScale (compiledLetterIdx Lf.period .even) = 1
  hallSq : ∀ (o : Bool) (c : CompiledLetter Lf.period), c = .odd o →
    ∀ (hB : cutRQc _ _ pd.Z cA cX cV c ∈ (cutPalB pd).homSpan (.letter (some c))
      (.tensor (.letter none) (.letter (some c)))) (t : Fin Dp) (a b : J₀ × Bool),
    codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t * codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t =
      sc c • codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t
  hScaleAlg : ∀ x, IsAlgebraic ℚ (pd.rqScale x)
  -- the grade factors of the tags of `A`
  D₀ : ℕ
  gt : Fin D₀ → (R.w αA ⟶ R.w αA)
  HG : GradeFactorsA _ _ R gt
  tagTr₀ : Fin D₀ → Gl
  mulIdx : Fin D₀ → Fin D₀ → Fin D₀
  hgm : GradedMulR _ _ R gt mulIdx
  htm : ∀ s t, tagTr₀ (mulIdx s t) = tagTr₀ s * tagTr₀ t
  hT2 : ∀ h, ∑ g ∈ Finset.univ.filter (fun g : cutGy (Lf := Lf) nT (cutL .even) =>
      cutGrOfF gtag (cutL .even) g = h), tA (cutGyA nT g) = gradeOf gt tagTr₀ h
  t₀ : Fin D₀
  hP : unitReadA _ _ R ≫ gt t₀ = unitReadA _ _ R
  ht₀ : tagTr₀ t₀ = 1
  -- the opened points of the code letter are even, and so are the tags of `A`
  hpvEvenF : ∀ (a : J₀) (i : Fin Dp), gradingOp (parF codeLetter a a) *ᵥ (cutCodeFibreF pd R Mv O).pv a i =
      (cutCodeFibreF pd R Mv O).pv a i
  hTfParF : ∀ g (l m : J₀), TfF (cutL .even) g l m * gradingOp (parF (.letter (cutL .even)) l m) =
    gradingOp (parF (.letter (cutL .even)) l m) * TfF (cutL .even) g l m
  -- the loop average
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

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

/-- **The regular facts of the inputs at the cut on the fermionic fibre from their producers**
(Lemmas 17.27 and 17.16): the tags of the letters over the pairs, their laws from those of the
idempotents, the sums, absorptions and
squares of the controlled projectors from their components, and the grade laws from the grade factors of the tags. -/
def CutFieldsFP.fields (F : CutFieldsFP pd R Mv O) : CutFieldsF pd R Mv O where
  Gl := F.Gl
  gG := F.gG
  fG := F.fG
  dG := F.dG
  aG := F.aG
  nD := F.nD
  tagTr := F.tagTr
  hOpsR := F.hOpsR
  lineR := F.lineR
  hlinesR := F.hlinesR
  hLdualR := F.hLdualR
  Gy := cutGy F.nT
  Tf := cutTagFibT pd R Pl F.tA
  hTmv := cutTagFibT_moveEquivariant pd R Mv F.tA
  M := cutMF pd R Pl F.mT
  grOf := cutGrOfF F.gtag
  hTadj := cutTagFibT_adjoint pd R Pl F.tA F.htAadj
  hTidem := cutTagFibT_idem pd R Pl F.tA F.htAcomp
  hTorth := fun y g h a c hgh => cutTagFibT_orth pd R Pl F.tA F.htAcomp y g h a c hgh
  hTsum := cutTagFibT_sum pd R Pl F.tA F.htAsum
  hTrank := cutTagFibT_rank pd R Pl F.tA F.htArank
  hTshift := cutTagFibT_shiftF pd R F.gtag F.tA F.htAsupp
  μ := F.μ
  nμ := F.nμ
  hμ12 := F.hμ12
  hstrand := F.hstrand
  hactX := F.hactX
  hswap := F.hswap
  honeR := fun _ hy g a b => cutTagFibT_ne pd R Pl F.tA hy g a b
  hsub := fun _ hy => cutGy_subsingleton _ hy
  hMR := fun _ hy l l' => cutMF_ne pd R Pl F.mT hy l l'
  tagIx := F.tagIx
  htagIx := F.htagIx
  htagGrade := F.htagGrade
  hxShiftR := F.hxShiftR
  ιA := F.ιA
  hιA := F.hιA
  hιg := F.hιg
  hcupStdR := F.hcupStdR
  hC3R := F.hC3R
  hC2F := F.hC2F
  hRQalg := F.hRQalg
  hRQAR := F.hRQAR
  hRQXR := F.hRQXR
  hRQsumR := cutRQ_sum_field pd R Pl O F.cA F.cX F.cV F.h_rq F.hRP F.hallSum
  hRPidemR := cutReadProj_fibre_idem pd F.hRP (cutFibreR pd R Pl)
  hRQPR := cutRQ_projR_field pd R Pl O F.cA F.cX F.cV F.h_rq F.hRP F.hallProj
  hScale := F.hScale
  hScaleA := F.hScaleA
  hRQsqR := cutRQ_sq_field pd R Pl O F.cA F.cX F.cV F.sc F.h_rq F.hsc F.hallSq
  hScaleAlg := F.hScaleAlg
  hGRcopyR := cutCore_hGRcopy_of_pins_ofF (pd := pd) (R := R) (Pl := Pl) (gt := F.gt) (T := Tu)
    (Pp := cutPlainR pd R Pl) (Tf := cutTagFibT pd R Pl F.tA) (grOf := cutGrOfF F.gtag)
    (tA := fun g => F.tA (cutGyA F.nT g)) (HF := F.HG) (tagTr := F.tagTr₀) (hgm := F.hgm) (htm := F.htm)
    (hT1 := fun g a b => cutTagFibT_even pd R Pl F.tA g a b)
    (hT2 := F.hT2) (fun Rf h => cutReadingB_G_copy (pd := pd) (Rd := R) (T := Tu) (R' := Rf) h)
  hGRcounitR := cutCore_hGRcounit_of_pins_ofF (pd := pd) (R := R) (Pl := Pl) (gt := F.gt) (T := Tu)
    (Pp := cutPlainR pd R Pl) (Tf := cutTagFibT pd R Pl F.tA) (grOf := cutGrOfF F.gtag)
    (tA := fun g => F.tA (cutGyA F.nT g)) (HF := F.HG) (tagTr := F.tagTr₀)
    (hT1 := fun g a b => cutTagFibT_even pd R Pl F.tA g a b) (hT2 := F.hT2) F.hP F.ht₀
    (fun Rf h => cutReadingB_G_counit (pd := pd) (Rd := R) (T := Tu) (R' := Rf) h)
  hGRrootR := cutCore_hGRroot_of_pins_ofF (pd := pd) (R := R) (Pl := Pl) (gt := F.gt) (T := Tu)
    (Pp := cutPlainR pd R Pl) (Tf := cutTagFibT pd R Pl F.tA) (grOf := cutGrOfF F.gtag)
    (tA := fun g => F.tA (cutGyA F.nT g)) (HF := F.HG) (tagTr := F.tagTr₀)
    (hT1 := fun g a b => cutTagFibT_even pd R Pl F.tA g a b) (hT2 := F.hT2) F.hP F.ht₀
    (fun Rf h => cutReadingB_G_root (pd := pd) (Rd := R) (T := Tu) (R' := Rf) h)
  hpvEvenF := F.hpvEvenF
  hTfParF := F.hTfParF
  hAw := F.hAw
  x₀ := F.x₀
  Y := F.Y
  y := F.y
  qw := F.qw
  hqw := F.hqw
  hdepR := F.hdepR
  hwtR := F.hwtR

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
