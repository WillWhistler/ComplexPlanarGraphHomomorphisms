module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitsBalanced
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFieldsP
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The tags of the balanced units at the cut from block-unit states of the strand

The blocks of type M (Lemmas 17.16, 17.19, 17.20 and 17.27). Outside the plain case the balanced
blocks of the neutral algebra on the fibre over the pairs have odd units; the
tags of `A` are the grade readers between the block units of two super blocks: the tag of a grade and a pair of super
blocks is `P_g L_(e_i) R_(e_j)`, the sum of the four tags of the even pairs of blocks inside them. When the tags of
`A` on the regular fibre over the labels of the pairs are the grade readers followed by the multiplications by
block-unit states `e_i` of the strand, and the diagonal sums of the units of the blocks are the readings over the
pairs of the multiplications by those states, the tags are the grade readers between the block units of the units
(`UnitTagsF.ofBlocks`).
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

open scoped Notation.Tu Notation.RgR_PpR Notation.CR Notation.RgF Notation.PpF_parF Notation.TfE Notation.CF
  SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

/-- **The tags of the units from block-unit states of the strand** Lemmas 17.19 and 17.27: when each tag of `A` is
its grade reader followed by the multiplications by the block-unit states of its two blocks, and the diagonal sums of
the units of a block are the readings over the pairs of the multiplications by its block-unit state, the tags of `A`
are the grade readers between the block units of their two blocks; the other tag facts of the units are their
hypotheses. -/
def UnitTagsF.ofBlocks (F : CutFieldsFP pd R Mv O) {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    (mL mR : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
      Matrix ((RgF).Idx (.letter y) a b) ((RgF).Idx (.letter y) a b) ℂ)
    (eB : Blk → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA))
    (hl : ∀ k, F.mulIdx F.t₀ k = k) (hr : ∀ k, F.mulIdx k F.t₀ = k) (hz : ∀ i, eB i ≫ F.gt F.t₀ = eB i)
    (blkOf : cutGy F.nT (cutL .even) → Blk × Blk) (hιblk : ∀ g, blkOf (F.ιA _ g) = (blkOf g).swap)
    (hT4 : ∀ g, F.tA (cutGyA F.nT g) = gradeOf F.gt F.tagTr₀ (cutGrOfF F.gtag _ g) ≫
      lmulA _ _ R (eB (blkOf g).1) ≫ rmulA _ _ R (eB (blkOf g).2))
    (hlinkL : ∀ i (b c : J₀), ∑ p, mL (cutL .even) i p p b c =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitL pd R Pl (fun i (_ _ : Fin 1) => eB i) (cutL .even) i p p) b c)
    (hlinkR : ∀ i (b c : J₀), ∑ p, mR (cutL .even) i p p b c =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitR pd R Pl (fun i (_ _ : Fin 1) => eB i) (cutL .even) i p p) b c)
    (blkXv : Bool → Fin Dp → Blk × Blk)
    (hRQXblk : ∀ (o : Bool) (v : Fin Dp) (b c : J₀),
      codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v =
        (∑ p, mL (cutL (.odd o)) (blkXv o v).1 p p b c) * (∑ q, mR (cutL (.odd o)) (blkXv o v).2 q q b c) *
          codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v)
    (hGRm : ∀ (g : F.Gl) i p q (b c : J₀),
      tagGradeSum TfE (cutGrOfF F.gtag) (cutL .even) g b c * mL (cutL .even) i p q b c =
          mL (cutL .even) i p q b c * tagGradeSum TfE (cutGrOfF F.gtag) (cutL .even) g b c ∧
        tagGradeSum TfE (cutGrOfF F.gtag) (cutL .even) g b c * mR (cutL .even) i p q b c =
          mR (cutL .even) i p q b c * tagGradeSum TfE (cutGrOfF F.gtag) (cutL .even) g b c)
    (hRQm : ∀ x : CompiledLetter Lf.period, ActsOn x → ∀ (v : Fin Dp) i p q (b c : J₀),
      codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ b c v * mL (cutL x) i p q b c =
          mL (cutL x) i p q b c * codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ b c v ∧
        codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ b c v * mR (cutL x) i p q b c =
          mR (cutL x) i p q b c * codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ b c v) :
    UnitTagsF pd R Mv O (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g))
      (cutGrOfF F.gtag) F.ιA mL mR where
  blkOf := blkOf
  hιblk := hιblk
  blkXv := blkXv
  hRQXblk := hRQXblk
  hTagBlk g b c := by
    have h := cutCore_hTagBlk_of_pins_ofF (pd := pd) (R := R) (Pl := Pl) (gt := F.gt)
      (Tf := cutTagFibT pd R Pl F.tA)
      (grOf := cutGrOfF F.gtag) (tA := fun g => F.tA (cutGyA F.nT g)) (HF := F.HG) (tagTr := F.tagTr₀)
      (hgm := F.hgm) (hT1 := fun g a b => cutTagFibT_even pd R Pl F.tA g a b) (hT2 := F.hT2) hl hr
      (f := fun i (_ _ : Fin 1) => eB i) (fun i _ _ => hz i) blkOf
      (fun g => by simp only [Fin.sum_univ_one]; exact hT4 g)
    erw [RegularFermionFibre.tagGradeSum_liftPair]
    rw [hlinkL, hlinkR]
    exact (cutFermionFibre pd R Mv).liftPair_eq_mul_sum_mul_sum _ _ _ _ (fun a c => h g a c) b c
  hGRm := hGRm
  hRQm := hRQm

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
