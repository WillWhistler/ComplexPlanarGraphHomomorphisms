module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionEvenUnits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFieldsP
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawProps
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsA
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The even matrix units on the fibre over the pairs at the cut from their producers

Lemmas 17.16, 17.19 and 17.27 and Theorem 17.23. Matrix-unit states `f` of the strand
give matrix units on the regular fibre over the labels `(c, s)` of the pairs, read block by block on the fibre over
the pairs. They are even: the grading of the fibre over the pairs commutes with every family read block by block
(`RegularFermionFibre.fermionParity_liftPair_comm`), so the units are homogeneous of degree zero. Their facts on the
regular fibre come from the producers of the records assembly (`cutMatrixUnits_A`, `cutMatrixUnits_X`, `cutUnits_copy`,
`cutUnits_counit`, `cutUnits_root`, `cutRQ_comm_field`, `cutCore_hTagBlk_of_pins`, `cutCore_hGRm_of_pins`), and their
laws at the gates on the fibre over the pairs are the plain intertwinings (`EvenUnitsFP`, `EvenUnitsFP.units`).
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.RegularFermionFibre

open SymPlGH.Decision.Spaces Word

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (Rf : RegularFermionFibre F J₀)

/-- **The grading of the fibre over the pairs commutes with every family read block by block.** -/
theorem fermionParity_liftPair_comm {W : Word L} (H : ∀ a c : J₀ × Bool, Matrix (Rf.Idx W a c) (Rf.Idx W a c) ℂ)
    (a c : J₀) : Rf.fermionParity W a c * Rf.liftPair H a c = Rf.liftPair H a c * Rf.fermionParity W a c := by
  unfold fermionParity liftPair
  rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  congr 1
  funext s
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

/-- **A family read block by block is even**: its conjugate by the grading is itself. -/
theorem fermionParity_liftPair_conj {W : Word L} (H : ∀ a c : J₀ × Bool, Matrix (Rf.Idx W a c) (Rf.Idx W a c) ℂ)
    (a c : J₀) : Rf.fermionParity W a c * Rf.liftPair H a c * Rf.fermionParity W a c = Rf.liftPair H a c := by
  rw [Rf.fermionParity_liftPair_comm H a c, Matrix.mul_assoc, Rf.fermionParity_involution, Matrix.mul_one]

end SymPlGH.Evaluation.Ordinary.RegularFermionFibre

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity StateMatrixUnits GradeTagsA GradedMulR
  gradeOf unitReadA lmulA rmulA GradeFactorsA)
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
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] (B : ℕ)
  (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))

open scoped Notation.Tu Notation.RgR_PpR Notation.CR Notation.RgF Notation.PpF_parF Notation.TfE Notation.mLR_mRR_etc
  SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

/-- **The even matrix units of the neutral algebra over the pairs, by their producers**
Lemmas 17.19 and 17.27 and Theorem 17.23:
for the producer data `F` of the regular facts at the cut and matrix-unit states `f` of the strand, the data and the
hypotheses of the producers of the facts of the units on the regular fibre, with the
implementers of the gates and the plain intertwinings of the units at the gates on the fibre over the pairs. -/
structure EvenUnitsFP (F : CutFieldsFP pd R Mv O) where
  [nB : NeZero B]
  hMA : F.mT = B * B * F.μ
  -- the matrix-unit states, in the range of the neutral factor of the grade factors
  hf : StateMatrixUnits _ _ R f
  hl : ∀ k, F.mulIdx F.t₀ k = k
  hr : ∀ k, F.mulIdx k F.t₀ = k
  hz : ∀ i p q', f i p q' ≫ F.gt F.t₀ = f i p q'
  -- the blocks of the tags of `A`: each tag is its grade reader followed by the block units of its two blocks
  blkOf : cutGy F.nT (cutL .even) → Blk × Blk
  hιblk : ∀ g, blkOf (F.ιA _ g) = (blkOf g).swap
  hT4 : ∀ g, F.tA (cutGyA F.nT g) = gradeOf F.gt F.tagTr₀ (cutGrOfF F.gtag _ g) ≫
    lmulA _ _ R (∑ p, f (blkOf g).1 p p) ≫ rmulA _ _ R (∑ q', f (blkOf g).2 q' q')
  blkXv : Bool → Fin Dp → Blk × Blk
  hRQXblkR : ∀ (o : Bool) (v : Fin Dp) (b c : J₀ × Bool),
    codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v =
      (∑ p, mLR (cutL (.odd o)) (blkXv o v).1 p p b c) * (∑ q, mRR (cutL (.odd o)) (blkXv o v).2 q q b c) *
        codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v
  -- the components of the controlled projectors commute with the units
  hallComm : ∀ (c : CompiledLetter Lf.period), ActsOn c →
    ∀ (hB : cutRQc _ _ pd.Z F.cA F.cX F.cV c ∈ (cutPalB pd).homSpan (.letter (some c))
      (.tensor (.letter none) (.letter (some c)))) (t : Fin Dp) i p q (a b : J₀ × Bool),
    codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t * cutUnitL pd R Pl f (some c) i p q a b =
        cutUnitL pd R Pl f (some c) i p q a b * codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t ∧
      codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t * cutUnitR pd R Pl f (some c) i p q a b =
        cutUnitR pd R Pl f (some c) i p q a b * codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t
  -- the implementers of the gates and the unit laws of the coupon maps
  impl : GateImpls Blk B Lf.period J₀
  hmSplit : UnitLawSplit Tu (cutPlainR pd R Pl) (cutUnitL pd R Pl f) (cutUnitR pd R Pl f)
  hmCup : UnitLawCup Tu (cutPlainR pd R Pl) (cutUnitL pd R Pl f) (cutUnitR pd R Pl f)
  hmCap : UnitLawCap Tu (cutPlainR pd R Pl) (cutUnitL pd R Pl f) (cutUnitR pd R Pl f)
  hmBlock : UnitLawBlock Tu (cutPlainR pd R Pl) (cutUnitL pd R Pl f) (cutUnitR pd R Pl f)
  hmBend : UnitLawBend Tu (cutPlainR pd R Pl) (cutUnitL pd R Pl f) (cutUnitR pd R Pl f)
  hmEdge : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) i p q (a c : J₀),
    cutShape Tu Rf PpF (unitConjF (impl.edgeΨ o a c) mLF) (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
        cutRoleF Tu Rf PpF (.edge o) h a c =
      cutRoleF Tu Rf PpF (.edge o) h a c * cutShape Tu Rf PpF mRF (cutSigIn Tu Rf (.edge o)) 0 i q p a c ∧
    cutShape Tu Rf PpF (unitConjF (impl.edgeΦ o a c) mRF) (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
        cutRoleF Tu Rf PpF (.edge o) h a c =
      cutRoleF Tu Rf PpF (.edge o) h a c * cutShape Tu Rf PpF mLF (cutSigIn Tu Rf (.edge o)) 0 i q p a c
  hmEvenField : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.evenField r)))) i p q (a c : J₀),
    cutShape Tu Rf PpF (unitConjF (impl.evenFieldL r a c) mLF) (cutSigOut Tu Rf (.evenField r)) 0 i p q a c *
        cutRoleF Tu Rf PpF (.evenField r) h a c =
      cutRoleF Tu Rf PpF (.evenField r) h a c * cutShape Tu Rf PpF mLF (cutSigIn Tu Rf (.evenField r)) 1 i p q a c ∧
    cutShape Tu Rf PpF (unitConjF (impl.evenFieldR r a c) mRF) (cutSigOut Tu Rf (.evenField r)) 0 i p q a c *
        cutRoleF Tu Rf PpF (.evenField r) h a c =
      cutRoleF Tu Rf PpF (.evenField r) h a c * cutShape Tu Rf PpF mRF (cutSigIn Tu Rf (.evenField r)) 1 i p q a c
  hmOddField : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.oddField r o)))) i p q (a c : J₀),
    cutShape Tu Rf PpF (unitConjF (impl.oddFieldL r o a c) mLF) (cutSigOut Tu Rf (.oddField r o)) 0 i p q a c *
        cutRoleF Tu Rf PpF (.oddField r o) h a c =
      cutRoleF Tu Rf PpF (.oddField r o) h a c * cutShape Tu Rf PpF mLF (cutSigIn Tu Rf (.oddField r o)) 1 i p q a c ∧
    cutShape Tu Rf PpF (unitConjF (impl.oddFieldR r o a c) mRF) (cutSigOut Tu Rf (.oddField r o)) 0 i p q a c *
        cutRoleF Tu Rf PpF (.oddField r o) h a c =
      cutRoleF Tu Rf PpF (.oddField r o) h a c * cutShape Tu Rf PpF mRF (cutSigIn Tu Rf (.oddField r o)) 1 i p q a c
  hmOddLeaf : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.oddLeaf r o)))) i p q (a c : J₀),
    cutRoleF Tu Rf PpF (.oddLeaf r o) h a c *
        cutShape Tu Rf PpF (unitConjF (impl.oddLeaf r o a c) mLF) (cutSigIn Tu Rf (.oddLeaf r o)) 1 i p q a c =
      cutRoleF Tu Rf PpF (.oddLeaf r o) h a c * cutShape Tu Rf PpF mRF (cutSigIn Tu Rf (.oddLeaf r o)) 1 i p q a c
  hmExch : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (ℓ : LineLetter Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ o)))) i p q (a c : J₀),
    cutShape Tu Rf PpF (unitConjF (impl.exchL ℓ o a c) mLF) (cutSigOut Tu Rf (.exch ℓ o)) 0 i p q a c *
        cutRoleF Tu Rf PpF (.exch ℓ o) h a c =
      cutRoleF Tu Rf PpF (.exch ℓ o) h a c * cutShape Tu Rf PpF mLF (cutSigIn Tu Rf (.exch ℓ o)) 1 i p q a c ∧
    cutShape Tu Rf PpF (unitConjF (impl.exchR ℓ o a c) mRF) (cutSigOut Tu Rf (.exch ℓ o)) 0 i p q a c *
        cutRoleF Tu Rf PpF (.exch ℓ o) h a c =
      cutRoleF Tu Rf PpF (.exch ℓ o) h a c * cutShape Tu Rf PpF mRF (cutSigIn Tu Rf (.exch ℓ o)) 1 i p q a c

/-- **The even matrix units over the pairs from their producers** Lemmas 17.19 and 17.27 and
Theorem 17.23: every parity of a
matrix index is zero, the implementers have degree zero, and each fact of the units is its producer applied to the
data of `EvenUnitsFP`. -/
def EvenUnitsFP.units {F : CutFieldsFP pd R Mv O} (E : EvenUnitsFP pd R Mv O B f F) :
    EvenUnitsF pd R Mv O (cutTagFibT pd R Pl F.tA) (cutMF pd R Pl F.mT) (cutGrOfF F.gtag) F.μ F.ιA B f where
  nB := E.nB
  hMA := (cutMF_even pd R Pl F.mT).trans E.hMA
  hmActAR := cutMatrixUnits_A (pd := pd) (R := R) Pl E.hf
  hmActXR := cutMatrixUnits_X (pd := pd) (R := R) Pl E.hf F.hRP
  blkOf := E.blkOf
  hιblk := E.hιblk
  blkXv := E.blkXv
  hRQXblkR := E.hRQXblkR
  hTagBlkR := cutCore_hTagBlk_of_pins_ofF (pd := pd) (R := R) (Pl := Pl) (gt := F.gt)
      (Tf := cutTagFibT pd R Pl F.tA)
    (grOf := cutGrOfF F.gtag) (tA := fun g => F.tA (cutGyA F.nT g)) (HF := F.HG) (tagTr := F.tagTr₀)
    (hgm := F.hgm) (hT1 := fun g a b => cutTagFibT_even pd R Pl F.tA g a b) (hT2 := F.hT2) E.hl E.hr (f := f) E.hz
    E.blkOf E.hT4
  hGRmR := cutCore_hGRm_of_pins_ofF (pd := pd) (R := R) (Pl := Pl) (gt := F.gt)
      (Tf := cutTagFibT pd R Pl F.tA)
    (grOf := cutGrOfF F.gtag) (tA := fun g => F.tA (cutGyA F.nT g)) (HF := F.HG) (tagTr := F.tagTr₀)
    (hgm := F.hgm) (hT1 := fun g a b => cutTagFibT_even pd R Pl F.tA g a b) (hT2 := F.hT2) E.hl E.hr (f := f) E.hz
  hRQmR := cutRQ_comm_field pd R Pl O f F.cA F.cX F.cV F.h_rq E.hallComm
  impl := E.impl
  upar _ _ := 0
  hmParF _ _ i p q a b := by
    dsimp only
    rw [RegularFermionFibre.gradingOp_pairPar]
    refine ⟨?_, ?_⟩
    · refine ((cutFermionFibre pd R Mv).fermionParity_liftPair_conj _ a b).trans ?_
      simp only [add_zero, SymPlGH.Algebra.Super.sgn_zero, one_smul]
    · refine ((cutFermionFibre pd R Mv).fermionParity_liftPair_conj _ a b).trans ?_
      simp only [add_zero, SymPlGH.Algebra.Super.sgn_zero, one_smul]
  hupar2 _ _ _ := rfl
  implDeg _ _ := 0
  himplDeg _ _ _ _ h := (h (by simp)).elim
  hmCopyR := cutUnits_copy (pd := pd) (Rd := R) (Pl := Pl) (T := Tu) (f := f) E.hf
  hmCounitR := cutUnits_counit (pd := pd) (Rd := R) (Pl := Pl) (T := Tu) (f := f) E.hf
  hmRootR := cutUnits_root (pd := pd) (Rd := R) (Pl := Pl) (T := Tu) (f := f)
  hmSplitR := E.hmSplit
  hmCupR := E.hmCup
  hmCapR := E.hmCap
  hmEdgeF Rf o h i p q a c :=
    ⟨(edgeLaw_even (zero_mul _) (cutParPow_zero _ Rf _ _ _ a c)).mpr (E.hmEdge Rf o h i p q a c).1,
      (edgeLaw_even (zero_mul _) (cutParPow_zero _ Rf _ _ _ a c)).mpr (E.hmEdge Rf o h i p q a c).2⟩
  hmEvenFieldF Rf r h i p q a c := by
    simp only [add_zero, cutParPow_zero, Matrix.one_mul]
    exact E.hmEvenField Rf r h i p q a c
  hmOddFieldF Rf r o h i p q a c := by
    simp only [add_zero, cutParPow_zero, Matrix.one_mul]
    exact E.hmOddField Rf r o h i p q a c
  hmOddLeafF Rf r o h i p q a c := by
    simp only [add_zero, cutParPow_zero, Matrix.one_mul]
    exact E.hmOddLeaf Rf r o h i p q a c
  hmExchF Rf ℓ o h i p q a c := by
    simp only [add_zero, cutParPow_zero, Matrix.one_mul]
    exact E.hmExch Rf ℓ o h i p q a c
  hmBlockR := E.hmBlock
  hmBendR := E.hmBend

/-- **The units of the inputs at the cut from the even matrix units over the pairs.** -/
def EvenUnitsFP.oddUnits {F : CutFieldsFP pd R Mv O} (E : EvenUnitsFP pd R Mv O B f F) :
    OddUnitsF pd R Mv O F.tagTr (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g))
      (cutMF pd R Pl F.mT) (cutGrOfF F.gtag) F.μ F.ιA :=
  OddUnitsF.ofEven pd R Mv O _ _ _ _ _ B f F.tagTr E.units

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
