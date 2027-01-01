module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# A complete encoder read in the opposite orientation

The mate switches the colour indices of each passage block
and transposes its host entries. Conjugating the encoder
switches the two indices of its transformed columns.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {C X : Type*} [Fintype C] [DecidableEq C] [Fintype X]

/-- The block chart of the genuine mate in the dual host
basis with the original probe colours. -/
def checkerboardMatePassage (pass : Matrix (X × C) (C × X) ℂ) :
    Matrix (X × C) (C × X) ℂ :=
  Matrix.of fun (i, a) (b, j) => passageBlock pass b a j i

omit [Fintype C] [DecidableEq C] in
/-- The mate passage acts on conjugate vectors as the conjugate of the transposed block. -/
theorem checkerboardMatePassage_mulVec
    (pass : Matrix (X × C) (C × X) ℂ) (a b : C)
    (herm : (passageBlock pass b a).IsHermitian) (v : X → ℂ) :
    passageBlock (checkerboardMatePassage pass) a b *ᵥ star v = star (passageBlock pass b a *ᵥ v) := by
  have conjugate (i j : X) : passageBlock pass b a j i = star (passageBlock pass b a i j) :=
    (congrArg (fun A : Matrix X X ℂ => A j i) herm).symm
  funext i
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row, Pi.star_apply, star_sum, star_mul]
  apply Finset.sum_congr rfl
  intro j _
  change passageBlock pass b a j i * star (v j) = star (v j) * star (passageBlock pass b a i j)
  rw [conjugate, mul_comm]

omit [Fintype X] in
/-- The encoder transform of the conjugate matrix is the conjugate transform. -/
theorem checkerboardEncoderTransform_conjugate (H : Matrix C C ℂ) (E : Matrix X C ℂ) (x b : C) :
    (checkerboardEncoderTransform H (E.map (starRingEnd ℂ)) b).col x =
      star (checkerboardEncoderTransform H E x).col b := by
  funext i
  simp only [Matrix.col_apply, Pi.star_apply, checkerboardEncoderTransform_apply, star_mul,
    star_inv₀, star_natCast, star_sum, star_star, Matrix.map_apply, starRingEnd_apply,
    checkerboardEncoderPhase_apply]
  conv_rhs => rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  ring

private theorem checkerboardBlockProjection_retain [DecidableEq X]
    {pass : Matrix (X × C) (C × X) ℂ} (p : CheckerboardBlockProjections pass)
    (out a b : C) (v : X → ℂ) (fixed : passageBlock pass out b *ᵥ v = v) :
    passageBlock pass out a *ᵥ v = if a = b then v else 0 := by
  calc
    _ = passageBlock pass out a *ᵥ (passageBlock pass out b *ᵥ v) := by rw [fixed]
    _ = _ := by
      rw [Matrix.mulVec_mulVec, p.rowProduct]
      by_cases same : a = b
      · subst b
        simpa only [ite_true] using fixed
      · simp [same]

/-- A complete encoder remains complete in the conjugate
host basis with the genuine mate blocks. -/
theorem CheckerboardCompleteEncoder.mate [DecidableEq X] {H : Matrix C C ℂ}
    (hadamard : H.IsHadamard) {own opposite : Matrix (X × C) (C × X) ℂ} {E : Matrix X C ℂ}
    (complete : CheckerboardCompleteEncoder H own opposite E)
    (ownBlocks : CheckerboardBlockProjections own) (oppositeBlocks : CheckerboardBlockProjections opposite) :
    CheckerboardCompleteEncoder H (checkerboardMatePassage own) (checkerboardMatePassage opposite)
      (E.map (starRingEnd ℂ)) := by
  constructor
  · intro a y
    change passageBlock (checkerboardMatePassage own) a y *ᵥ star (E.col y) =
      if a = y then star (E.col y) else 0
    have fixed : passageBlock own y y *ᵥ E.col y = E.col y := by
      simpa only [ite_true] using complete.own_matching y y
    rw [checkerboardMatePassage_mulVec own a y (ownBlocks.hermitian y a),
      checkerboardBlockProjection_retain ownBlocks y a y (E.col y) fixed]
    by_cases same : a = y <;> simp [same]
  · apply (checkerboardOppositeSquare_iff_support hadamard _ _).mpr
    intro a x b
    let v := (checkerboardEncoderTransform H E x).col b
    have fixed : passageBlock opposite x b *ᵥ v = v := by
      simpa only [ite_true] using
        (checkerboardOppositeSquare_iff_support hadamard _ _).mp complete.oppositeSquare x b x
    rw [checkerboardEncoderTransform_conjugate]
    change passageBlock (checkerboardMatePassage opposite) a x *ᵥ star v =
      if a = b then star v else 0
    rw [checkerboardMatePassage_mulVec opposite a x (oppositeBlocks.hermitian x a) v,
      checkerboardBlockProjection_retain oppositeBlocks x a b v fixed]
    by_cases same : a = b <;> simp [same]

end SymPlGH.CopyPartition
