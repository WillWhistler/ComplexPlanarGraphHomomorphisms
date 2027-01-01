module

public import SymPlGH.Core.Checkerboard.CheckerboardCompleteEncoder
public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Core.CopyExchangeProjection

/-!
# COPY product of complete encoders

Both encoders receive the same original colour. The opposite
passage sums one intermediate colour, and the phases telescope
through that same sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {C X Y : Type*} [Fintype C] [DecidableEq C]

/-- Apply both encoder maps to the two outputs of the genuine COPY. -/
def checkerboardEncoderCopyProduct (E : Matrix X C ℂ) (D : Matrix Y C ℂ) :
    Matrix (X × Y) C ℂ :=
  (E ⊗ₖ D) * coordinateCopy

/-- The COPY product of two encoders multiplies their entries at the same colour. -/
theorem checkerboardEncoderCopyProduct_apply (E : Matrix X C ℂ) (D : Matrix Y C ℂ)
    (i : X) (j : Y) (y : C) :
    checkerboardEncoderCopyProduct E D (i, j) y = E i y * D j y := by
  simp only [checkerboardEncoderCopyProduct, Matrix.mul_apply, coordinateCopy]
  rw [Finset.sum_eq_single (y, y)]
  · simp
  · intro u _ off
    simp [off]
  · simp

private theorem checkerboardEncoderPhase_join {H : Matrix C C ℂ} (hadamard : H.IsHadamard)
    (b c x y : C) :
    checkerboardEncoderPhase H c x y * checkerboardEncoderPhase H b c y =
      checkerboardEncoderPhase H b x y := by
  simp only [checkerboardEncoderPhase_apply]
  calc
    _ = (star (H c y) * H c y) * (H x y * star (H b y)) := by ring
    _ = _ := by rw [Unitary.star_mul_self_of_mem (hadamard.apply_mem c y), one_mul]

/-- Passing through the two encoder factors inserts precisely
the intermediate sum of the successive carrier passage. -/
theorem checkerboardEncoderCopyProduct_transform {H : Matrix C C ℂ} (hadamard : H.IsHadamard)
    (E : Matrix X C ℂ) (D : Matrix Y C ℂ) (b x : C) (i : X) (j : Y) :
    checkerboardEncoderTransform H (checkerboardEncoderCopyProduct E D) b (i, j) x =
      ∑ c, checkerboardEncoderTransform H E c i x * checkerboardEncoderTransform H D b j c := by
  let L : Matrix (X × Y) C ℂ := Matrix.of fun (i, j) x =>
    ∑ c, checkerboardEncoderTransform H E c i x * checkerboardEncoderTransform H D b j c
  have inverse : L * checkerboardEncoderPhase H b = checkerboardEncoderCopyProduct E D := by
    ext ⟨i, j⟩ y
    have left (c : C) :
        (∑ x, checkerboardEncoderTransform H E c i x * checkerboardEncoderPhase H c x y) = E i y :=
      congrArg (fun A : Matrix X C ℂ => A i y) (checkerboardEncoderTransform_mul hadamard E c)
    have right :
        (∑ c, checkerboardEncoderTransform H D b j c * checkerboardEncoderPhase H b c y) = D j y :=
      congrArg (fun A : Matrix Y C ℂ => A j y) (checkerboardEncoderTransform_mul hadamard D b)
    simp only [Matrix.mul_apply, L, Matrix.of_apply, checkerboardEncoderCopyProduct_apply]
    calc
      _ = ∑ c, (∑ x, checkerboardEncoderTransform H E c i x * checkerboardEncoderPhase H c x y) *
          (checkerboardEncoderTransform H D b j c * checkerboardEncoderPhase H b c y) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro x _
        rw [← checkerboardEncoderPhase_join hadamard b c x y]
        ring
      _ = _ := by simp only [left, ← Finset.mul_sum, right]
  have same := checkerboardPhase_cancel (checkerboardEncoderPhase_hadamard hadamard b)
    (checkerboardEncoderTransform H (checkerboardEncoderCopyProduct E D) b) L b
    ((checkerboardEncoderTransform_mul hadamard _ b).trans inverse.symm)
  exact congrArg (fun A : Matrix (X × Y) C ℂ => A (i, j) x) same

variable [Fintype X] [Fintype Y]

private theorem checkerboardEncoderCopyProduct_block
    (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) (E : Matrix X C ℂ) (D : Matrix Y C ℂ)
    (y : C) (i : X) (j : Y) :
    ((A ⊗ₖ B) *ᵥ (checkerboardEncoderCopyProduct E D).col y) (i, j) =
      (A *ᵥ E.col y) i * (B *ᵥ D.col y) j := by
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row, Matrix.col_apply, Matrix.kronecker_apply,
    checkerboardEncoderCopyProduct_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- The actual COPY product is a complete encoder for the
successive passage through both targets. -/
theorem CheckerboardCompleteEncoder.copyProduct {H : Matrix C C ℂ} (hadamard : H.IsHadamard)
    {own opposite : Matrix (X × C) (C × X) ℂ} {E : Matrix X C ℂ}
    {own' opposite' : Matrix (Y × C) (C × Y) ℂ} {D : Matrix Y C ℂ}
    (left : CheckerboardCompleteEncoder H own opposite E)
    (right : CheckerboardCompleteEncoder H own' opposite' D) :
    CheckerboardCompleteEncoder H (successiveCarrierPassage own own')
      (successiveCarrierPassage opposite opposite') (checkerboardEncoderCopyProduct E D) := by
  constructor
  · intro out y
    funext ⟨i, j⟩
    simp only [passageBlock_successiveCarrierPassage, Matrix.sum_mulVec, Finset.sum_apply,
      checkerboardEncoderCopyProduct_block, left.own_matching]
    rw [Finset.sum_eq_single y]
    · rw [right.own_matching out y]
      by_cases same : out = y
      · subst out
        simp [checkerboardEncoderCopyProduct_apply, Matrix.col_apply]
      · simp [same]
    · intro c _ off
      simp [off]
    · simp
  · apply checkerboardOppositeSquare_of_inverse_read hadamard
    intro b x y
    funext ⟨i, j⟩
    simp only [passageBlock_successiveCarrierPassage, Matrix.sum_mulVec, Finset.sum_apply,
      checkerboardEncoderCopyProduct_block, left.inverse_read hadamard, right.inverse_read hadamard,
      Pi.smul_apply, smul_eq_mul, Matrix.col_apply, checkerboardEncoderCopyProduct_transform hadamard]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [← checkerboardEncoderPhase_join hadamard b c x y]
    ring

end SymPlGH.CopyPartition
