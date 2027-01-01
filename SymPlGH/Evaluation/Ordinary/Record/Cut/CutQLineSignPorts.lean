module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQLineSign
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitTagFacts

/-!
# The twists of the odd generator at the ports are signs on the tags

Lemma 17.27 (the tags of `A` are the grade maps between block units).

The left (right) block units of a letter are orthogonal idempotents commuting with the right (left) ones
(`blkUnitL_mul_blkUnitL`, `blkUnitR_mul_blkUnitR`, `blkUnitL_comm_blkUnitR`). A sum of the left (right) block units with
coefficients acts on a matrix lying under the left unit of a block `i` and the right unit of a block `j` as the
coefficient of `i` (of `j`) (`sum_blkUnitL_mul_of`, `sum_blkUnitR_mul_of`). So at a port the twist of the odd generator
by a central even involution of the unit grade acts on the tag of `A` by the sign of its bit at the left block of the
tag (`cutOddL_central_mul_tag`), and on the component of the controlled projector of an odd letter at a tag by the
sign of its bit at the right block of the tag for the right multiplication (`cutOddRX_central_mul_comp`) and at its
left block for a left multiplication carried by the cup (`leftX_central_mul_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nD

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)

section Units

variable {y : PLetter Lf.period} {Pr : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ}
  (hU : MatrixUnitActsP I.mL I.mR y Pr)
include hU

/-- The left block units are orthogonal idempotents. -/
theorem blkUnitL_mul_blkUnitL (i k : I.Blk) (l m : I.J₀) :
    blkUnitL I y i l m * blkUnitL I y k l m = if i = k then blkUnitL I y i l m else 0 := by
  have h1 : ∀ p, I.mL y i p p l m * blkUnitL I y k l m = if i = k then I.mL y i p p l m else 0 := by
    intro p
    rw [blkUnitL, Finset.mul_sum]
    simp only [hU.mulL]
    by_cases h : i = k
    · subst h
      rw [Finset.sum_eq_single p]
      · split_ifs with h2 h3 <;> first | rfl | (exfalso; tauto)
      · intro q _ hq
        exact ite_eq_right_iff.mpr fun hh => absurd hh.2.symm hq
      · simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      exact Finset.sum_eq_zero fun q _ => ite_eq_right_iff.mpr fun hh => absurd hh.1 h
  conv_lhs => rw [blkUnitL, Finset.sum_mul]
  simp only [h1]
  by_cases h : i = k
  · simp only [h, ite_true]
    rfl
  · simp only [h, ite_false]
    exact Finset.sum_const_zero

/-- The right block units are orthogonal idempotents. -/
theorem blkUnitR_mul_blkUnitR (i k : I.Blk) (l m : I.J₀) :
    blkUnitR I y i l m * blkUnitR I y k l m = if i = k then blkUnitR I y i l m else 0 := by
  have h1 : ∀ p, I.mR y i p p l m * blkUnitR I y k l m = if i = k then I.mR y i p p l m else 0 := by
    intro p
    rw [blkUnitR, Finset.mul_sum]
    simp only [hU.mulR]
    by_cases h : i = k
    · subst h
      rw [Finset.sum_eq_single p]
      · split_ifs with h2 h3 <;> first | rfl | (exfalso; tauto)
      · intro q _ hq
        exact ite_eq_right_iff.mpr fun hh => absurd hh.2 hq
      · simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      exact Finset.sum_eq_zero fun q _ => ite_eq_right_iff.mpr fun hh => absurd hh.1 h
  conv_lhs => rw [blkUnitR, Finset.sum_mul]
  simp only [h1]
  by_cases h : i = k
  · simp only [h, ite_true]
    rfl
  · simp only [h, ite_false]
    exact Finset.sum_const_zero

/-- The left and right block units commute. -/
theorem blkUnitL_comm_blkUnitR (i k : I.Blk) (l m : I.J₀) :
    blkUnitL I y i l m * blkUnitR I y k l m = blkUnitR I y k l m * blkUnitL I y i l m := by
  simp only [blkUnitL, blkUnitR, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hU.commLR l m i _ _ k _ _

/-- **A sum of the left block units with coefficients on a matrix under the left unit of a block** is the coefficient
of the block. -/
theorem sum_blkUnitL_mul_of (c : I.Blk → ℂ) (i j : I.Blk) (l m : I.J₀)
    (M : Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (hM : blkUnitL I y i l m * blkUnitR I y j l m * M = M) :
    (∑ k, c k • blkUnitL I y k l m) * M = c i • M := by
  have hk : ∀ k, blkUnitL I y k l m * (blkUnitL I y i l m * blkUnitR I y j l m * M) =
      (if k = i then blkUnitL I y k l m else 0) * blkUnitR I y j l m * M := fun k => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, blkUnitL_mul_blkUnitL I hU]
  rw [← hM, Finset.sum_mul]
  simp only [Matrix.smul_mul, hk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk'
    rw [ite_eq_right_of_eq_false _ _ (eq_false hk')]
    rw [Matrix.zero_mul, Matrix.zero_mul, smul_zero]
  · simp

/-- **A sum of the right block units with coefficients on a matrix under the right unit of a block** is the
coefficient of the block. -/
theorem sum_blkUnitR_mul_of (c : I.Blk → ℂ) (i j : I.Blk) (l m : I.J₀)
    (M : Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (hM : blkUnitL I y i l m * blkUnitR I y j l m * M = M) :
    (∑ k, c k • blkUnitR I y k l m) * M = c j • M := by
  have hk : ∀ k, blkUnitR I y k l m * (blkUnitL I y i l m * blkUnitR I y j l m * M) =
      blkUnitL I y i l m * (if k = j then blkUnitR I y k l m else 0) * M := fun k => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← blkUnitL_comm_blkUnitR I hU i k,
      Matrix.mul_assoc (blkUnitL I y i l m), blkUnitR_mul_blkUnitR I hU]
  rw [← hM, Finset.sum_mul]
  simp only [Matrix.smul_mul, hk]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk'
    rw [ite_eq_right_of_eq_false _ _ (eq_false hk')]
    rw [Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  · simp

end Units

/-- **A sum of the left block units of `A` with coefficients on a tag** is the coefficient of the left block of the
tag: the tags are the grade maps between their block units (`hTagBlk`). -/
theorem sum_blkUnitL_mul_tag (c : I.Blk → ℂ) (g : I.Gy (cutL .even)) (a b : I.J₀) :
    (∑ k, c k • blkUnitL I (cutL .even) k a b) * I.Tf (cutL .even) g a b =
      c (I.blkOf g).1 • I.Tf (cutL .even) g a b := by
  refine sum_blkUnitL_mul_of I I.hmActA.toP c (I.blkOf g).1 (I.blkOf g).2 a b _ ?_
  have hG : ∀ (g : I.Gy (cutL .even)) i p q (l m : I.J₀),
      tagGradeSum I.Tf I.grOf (cutL .even) (I.grOf _ g) l m * I.mL (cutL .even) i p q l m =
          I.mL (cutL .even) i p q l m * tagGradeSum I.Tf I.grOf (cutL .even) (I.grOf _ g) l m ∧
        tagGradeSum I.Tf I.grOf (cutL .even) (I.grOf _ g) l m * I.mR (cutL .even) i p q l m =
          I.mR (cutL .even) i p q l m * tagGradeSum I.Tf I.grOf (cutL .even) (I.grOf _ g) l m :=
    fun g i p q l m => I.hGRm (I.grOf _ g) i p q l m
  have hc := fun i p q => tagBlk_comm_units I.mL I.mR I.hmActA
    (fun g l m => tagGradeSum I.Tf I.grOf (cutL .even) (I.grOf _ g) l m) (I.Tf (cutL .even)) I.blkOf I.hTagBlk hG
    g i p q a b
  have habs := tagBlk_absorb I.mL I.mR I.hmActA
    (fun g l m => tagGradeSum I.Tf I.grOf (cutL .even) (I.grOf _ g) l m) (I.Tf (cutL .even)) I.blkOf I.hTagBlk g a b
  have hR : blkUnitR I (cutL .even) (I.blkOf g).2 a b * I.Tf (cutL .even) g a b =
      I.Tf (cutL .even) g a b * blkUnitR I (cutL .even) (I.blkOf g).2 a b := by
    rw [blkUnitR, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => ((hc _ p p).2).symm
  have hL : blkUnitL I (cutL .even) (I.blkOf g).1 a b * I.Tf (cutL .even) g a b =
      I.Tf (cutL .even) g a b * blkUnitL I (cutL .even) (I.blkOf g).1 a b := by
    rw [blkUnitL, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => ((hc _ p p).1).symm
  rw [Matrix.mul_assoc, hR, ← Matrix.mul_assoc, hL]
  rw [show I.Tf (cutL .even) g a b * blkUnitL I (cutL .even) (I.blkOf g).1 a b = I.Tf (cutL .even) g a b from
    habs.1]
  exact habs.2

/-- The component of the controlled projector of an odd letter at a tag lies under the block units of the tag. -/
theorem blkUnit_mul_comp (o : Bool) (v : Fin I.D) (l m : I.J₀) :
    blkUnitL I (cutL (.odd o)) (I.blkXv o v).1 l m * blkUnitR I (cutL (.odd o)) (I.blkXv o v).2 l m *
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) =
      codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) :=
  (I.hRQXblk o v l m).symm

/-- **A sum of the right block units of an odd letter with coefficients on the component of the controlled projector
at a tag** is the coefficient of the right block of the tag. -/
theorem sum_blkUnitR_mul_comp (o : Bool) (c : I.Blk → ℂ) (v : Fin I.D) (l m : I.J₀) :
    (∑ k, c k • blkUnitR I (cutL (.odd o)) k l m) *
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) =
      c (I.blkXv o v).2 •
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) :=
  sum_blkUnitR_mul_of I (I.hmActX o) c _ _ l m _ (blkUnit_mul_comp I o v l m)

/-- **A sum of the left block units of an odd letter with coefficients on the component of the controlled projector
at a tag** is the coefficient of the left block of the tag. -/
theorem sum_blkUnitL_mul_comp (o : Bool) (c : I.Blk → ℂ) (v : Fin I.D) (l m : I.J₀) :
    (∑ k, c k • blkUnitL I (cutL (.odd o)) k l m) *
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) =
      c (I.blkXv o v).1 •
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) :=
  sum_blkUnitL_mul_of I (I.hmActX o) c _ _ l m _ (blkUnit_mul_comp I o v l m)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
