module

public import SymPlGH.Core.Checkerboard.CheckerboardEncoderFourier
public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# Complete encoders of a checkerboard source

The opposite square is a whole rectangular matrix identity.
In the Hadamard coordinates it is the support condition on
each transformed column. The equivalent inverse-passage read
has both physical colour indices free.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker Classical

variable {C X : Type*} [Fintype C] [DecidableEq C] [Fintype X]

/-- The source crossing from right-then-left input to
left-then-right output, in the original colour bases. -/
def checkerboardSourceCrossing {K : Type*} [Field K] [StarRing K] (H : Matrix C C K) :
    Matrix (C × C) (C × C) K :=
  Matrix.of fun (x, z) (y, b) => (Fintype.card C : K)⁻¹ *
    checkerboardEncoderPhase H b x y * star (checkerboardEncoderPhase H b x z)

/-- Apply the opposite passage to each transformed column. -/
def checkerboardReturnColumns (H : Matrix C C ℂ) (pass : Matrix (X × C) (C × X) ℂ)
    (E : Matrix X C ℂ) (a b : C) : Matrix X C ℂ :=
  Matrix.of fun i x => (passageBlock pass a x *ᵥ (checkerboardEncoderTransform H E b).col x) i

/-- The output of the opposite passage on the whole encoder,
at the two indicated physical colours. -/
def checkerboardReturnBlock (H : Matrix C C ℂ) (pass : Matrix (X × C) (C × X) ℂ)
    (E : Matrix X C ℂ) (a b : C) : Matrix X C ℂ :=
  checkerboardReturnColumns H pass E a b * checkerboardEncoderPhase H b

omit [Fintype X] in
private theorem checkerboardSourceWithEncoder_apply
    (H : Matrix C C ℂ) (E : Matrix X C ℂ) (x y b : C) (i : X) :
    (((1 : Matrix C C ℂ) ⊗ₖ E) * checkerboardSourceCrossing H) (x, i) (y, b) =
      checkerboardEncoderPhase H b x y * checkerboardEncoderTransform H E b i x := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul, checkerboardSourceCrossing,
      Matrix.of_apply, checkerboardEncoderTransform_apply]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  · intro x' _ different
    simp [Ne.symm different]
  · simp

/-- The Fourier coefficient is the literal entry of the whole
opposite passage and the source crossing. -/
theorem checkerboardReturnBlock_apply (H : Matrix C C ℂ) (pass : Matrix (X × C) (C × X) ℂ)
    (E : Matrix X C ℂ) (a b y : C) (i : X) :
    (pass * ((1 : Matrix C C ℂ) ⊗ₖ E) * checkerboardSourceCrossing H) (i, a) (y, b) =
      checkerboardReturnBlock H pass E a b i y := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [checkerboardSourceWithEncoder_apply, checkerboardReturnBlock]
  rw [Matrix.mul_apply]
  simp only [checkerboardReturnColumns, Matrix.of_apply, Matrix.mulVec_apply, dotProduct,
    Matrix.col_apply, Matrix.row, passageBlock]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Both the matching of the own strand and the full square
against the opposite strand are required of the encoder. -/
structure CheckerboardCompleteEncoder (H : Matrix C C ℂ)
    (own opposite : Matrix (X × C) (C × X) ℂ) (E : Matrix X C ℂ) : Prop where
  own_matching : ∀ out y, passageBlock own out y *ᵥ E.col y = if out = y then E.col y else 0
  oppositeSquare :
    opposite * ((1 : Matrix C C ℂ) ⊗ₖ E) * checkerboardSourceCrossing H = E ⊗ₖ (1 : Matrix C C ℂ)

/-- The opposite square identity holds exactly when the return condition holds entrywise. -/
theorem checkerboardOppositeSquare_iff_return (H : Matrix C C ℂ)
    (pass : Matrix (X × C) (C × X) ℂ) (E : Matrix X C ℂ) :
    (pass * ((1 : Matrix C C ℂ) ⊗ₖ E) * checkerboardSourceCrossing H = E ⊗ₖ (1 : Matrix C C ℂ)) ↔
      ∀ a b, checkerboardReturnBlock H pass E a b = if a = b then E else 0 := by
  have block (a b y : C) (i : X) :
      (E ⊗ₖ (1 : Matrix C C ℂ)) (i, a) (y, b) = (if a = b then E else 0) i y := by
    by_cases same : a = b <;> simp [same]
  constructor
  · intro square a b
    ext i y
    rw [← checkerboardReturnBlock_apply, square, block]
  · intro read
    ext ⟨i, a⟩ ⟨y, b⟩
    rw [checkerboardReturnBlock_apply, read, block]

/-- The opposite square condition for a passage and an encoder is equivalent to the corresponding
    support condition. -/
theorem checkerboardOppositeSquare_iff_support {H : Matrix C C ℂ} (hadamard : H.IsHadamard)
    (pass : Matrix (X × C) (C × X) ℂ) (E : Matrix X C ℂ) :
    (pass * ((1 : Matrix C C ℂ) ⊗ₖ E) * checkerboardSourceCrossing H = E ⊗ₖ (1 : Matrix C C ℂ)) ↔
      ∀ a x b, passageBlock pass a x *ᵥ (checkerboardEncoderTransform H E b).col x =
        if a = b then (checkerboardEncoderTransform H E b).col x else 0 := by
  rw [checkerboardOppositeSquare_iff_return]
  have back (a b : C) :
      (if a = b then checkerboardEncoderTransform H E b else 0) * checkerboardEncoderPhase H b =
        if a = b then E else 0 := by
    by_cases same : a = b <;> simp [same, checkerboardEncoderTransform_mul hadamard]
  constructor
  · intro square a x b
    have equal := checkerboardPhase_cancel (checkerboardEncoderPhase_hadamard hadamard b) _ _ b
      ((square a b).trans (back a b).symm)
    funext i
    have read := congrFun (congrFun equal i) x
    by_cases same : a = b <;>
      simpa [same, Matrix.col_apply, checkerboardReturnColumns] using read
  · intro support a b
    have equal :
        (Matrix.of fun i x => (passageBlock pass a x *ᵥ (checkerboardEncoderTransform H E b).col x) i) =
          if a = b then checkerboardEncoderTransform H E b else 0 := by
      ext i x
      have read := congrFun (support a x b) i
      by_cases same : a = b <;> simpa [same, Matrix.col_apply] using read
    rw [checkerboardReturnBlock, checkerboardReturnColumns, equal, back]

/-- The inverse-passage read used at a deleted degree-two
vertex follows from the entire opposite square. -/
theorem checkerboardOppositeSquare_inverse_read {H : Matrix C C ℂ} (hadamard : H.IsHadamard)
    {pass : Matrix (X × C) (C × X) ℂ} {E : Matrix X C ℂ}
    (square : pass * ((1 : Matrix C C ℂ) ⊗ₖ E) * checkerboardSourceCrossing H =
      E ⊗ₖ (1 : Matrix C C ℂ)) (b x y : C) :
    passageBlock pass b x *ᵥ E.col y =
      checkerboardEncoderPhase H b x y • (checkerboardEncoderTransform H E b).col x := by
  have support := (checkerboardOppositeSquare_iff_support hadamard pass E).mp square
  rw [← checkerboardEncoderTransform_exchanged hadamard E x y, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, support]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ off
    simp [Ne.symm off]
  · simp

/-- For a complete encoder of a Hadamard matrix, the opposite passage block at `(b, x)` sends
    column `y` of `E` to a phase times column `x` of the transformed encoder. -/
theorem CheckerboardCompleteEncoder.inverse_read
    {H : Matrix C C ℂ} (hadamard : H.IsHadamard) {own opposite : Matrix (X × C) (C × X) ℂ}
    {E : Matrix X C ℂ} (complete : CheckerboardCompleteEncoder H own opposite E) (b x y : C) :
    passageBlock opposite b x *ᵥ E.col y =
      checkerboardEncoderPhase H b x y • (checkerboardEncoderTransform H E b).col x :=
  checkerboardOppositeSquare_inverse_read hadamard complete.oppositeSquare b x y

/-- The inverse-passage column equations recover the opposite
square, including when some encoder columns vanish. -/
theorem checkerboardOppositeSquare_of_inverse_read {H : Matrix C C ℂ} (hadamard : H.IsHadamard)
    {pass : Matrix (X × C) (C × X) ℂ} {E : Matrix X C ℂ}
    (read : ∀ b x y, passageBlock pass b x *ᵥ E.col y =
      checkerboardEncoderPhase H b x y • (checkerboardEncoderTransform H E b).col x) :
    pass * ((1 : Matrix C C ℂ) ⊗ₖ E) * checkerboardSourceCrossing H = E ⊗ₖ (1 : Matrix C C ℂ) := by
  apply (checkerboardOppositeSquare_iff_support hadamard pass E).mpr
  intro a x b
  let phase := checkerboardEncoderExchangedPhase H x
  let T := checkerboardEncoderAtLeft H E x
  let M := passageBlock pass a x
  let col : Matrix X C ℂ := Matrix.of fun i z => if z = a then T i a else 0
  have A : (M * T) * phase = M * E := by
    rw [Matrix.mul_assoc]
    exact congrArg (M * ·) (checkerboardEncoderAtLeft_mul hadamard E x)
  have B : col * phase = M * E := by
    ext i y
    have atY := congrFun (read a x y) i
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row, Matrix.col_apply,
      Pi.smul_apply, smul_eq_mul] at atY
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp only [col, Matrix.of_apply, ite_true, phase, checkerboardEncoderExchangedPhase_apply,
        T, checkerboardEncoderAtLeft, Matrix.mul_apply]
      simpa only [mul_comm] using atY.symm
    · intro j _ off
      simp [col, off]
    · simp
  have same := checkerboardPhase_cancel
    (checkerboardEncoderExchangedPhase_hadamard hadamard x) (M * T) col x (A.trans B.symm)
  funext i
  have entry := congrFun (congrFun same i) b
  simp only [M, T, col, Matrix.mul_apply, checkerboardEncoderAtLeft, Matrix.of_apply] at entry
  by_cases eq : a = b
  · subst b
    simpa only [ite_true, Matrix.col_apply, Matrix.mulVec_apply, dotProduct, Matrix.row] using entry
  · simpa only [ite_eq_right eq, ite_eq_right (Ne.symm eq), Pi.zero_apply,
      Matrix.col_apply, Matrix.mulVec_apply, dotProduct, Matrix.row] using entry

end SymPlGH.CopyPartition
