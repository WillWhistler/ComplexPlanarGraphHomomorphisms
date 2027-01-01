module

public import SymPlGH.Core.Checkerboard.CheckerboardEncoderMate
public import SymPlGH.Core.Checkerboard.CheckerboardEncoderConjugationSquare

/-!
# Turn both original carrier passages to the dual cut

The mate transposes each occupied block and exchanges its two host
indices. The source crossing's reversed transpose is the same
crossing, so the mate cube exchanges its named end sources.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

omit [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] in
/-- At a named host input and output the mate keeps the transposed
block of the reversed named pair. -/
theorem passageBlock_checkerboardMatePassage (A : Matrix (X × I) (I × X) ℂ) (a b : I) :
    passageBlock (checkerboardMatePassage A) a b = (passageBlock A b a)ᵀ := rfl

/-- The genuine mate preserves both orthogonal resolutions. -/
theorem CheckerboardBlockProjections.mate {A : Matrix (X × I) (I × X) ℂ}
    (blocks : CheckerboardBlockProjections A) : CheckerboardBlockProjections (checkerboardMatePassage A) := by
  constructor
  · intro a b
    rw [passageBlock_checkerboardMatePassage]
    change ((passageBlock A b a)ᵀ)ᴴ = (passageBlock A b a)ᵀ
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, (blocks.hermitian b a).eq]
  · intro a b c
    rw [passageBlock_checkerboardMatePassage, passageBlock_checkerboardMatePassage,
      ← Matrix.transpose_mul, blocks.columnProduct]
    by_cases same : b = c
    · subst c
      simp only [ite_true]
    · simp [same, Ne.symm same]
  · intro b a c
    rw [passageBlock_checkerboardMatePassage, passageBlock_checkerboardMatePassage,
      ← Matrix.transpose_mul, blocks.rowProduct]
    by_cases same : a = c
    · subst c
      simp only [ite_true]
    · simp [same, Ne.symm same]
  · intro a
    simp only [passageBlock_checkerboardMatePassage, ← Matrix.transpose_sum, blocks.columnSum, Matrix.transpose_one]
  · intro b
    simp only [passageBlock_checkerboardMatePassage, ← Matrix.transpose_sum, blocks.rowSum, Matrix.transpose_one]

omit [Fintype X] [DecidableEq X] in
/-- Turning both host coordinates interchanges input and output
of this checkerboard source crossing with no scalar change. -/
theorem checkerboardSourceCrossing_turn (H : Matrix I I ℂ) (a b c d : I) :
    checkerboardSourceCrossing H (a,b) (c,d) = checkerboardSourceCrossing H (d,c) (b,a) := by
  simp only [checkerboardSourceCrossing, Matrix.of_apply, checkerboardEncoderPhase_apply, star_mul, star_star]
  ring

/-- Reversing the old carrier swaps the source labels on the
whole cube. It uses the genuine mates of both original passages. -/
theorem checkerboardSourceCube_mate (H K : Matrix I I ℂ) (L W : Matrix (X × I) (I × X) ℂ)
    (cube : successiveCablePassage L W * (checkerboardSourceCrossing H ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ checkerboardSourceCrossing K) * successiveCablePassage W L) :
    successiveCablePassage (checkerboardMatePassage L) (checkerboardMatePassage W) *
      (checkerboardSourceCrossing K ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ checkerboardSourceCrossing H) *
        successiveCablePassage (checkerboardMatePassage W) (checkerboardMatePassage L) := by
  let S := checkerboardSourceCrossing H
  let T := checkerboardSourceCrossing K
  let L' := checkerboardMatePassage L
  let W' := checkerboardMatePassage W
  apply (checkerboardSourceCube_iff_blocks L' W' T S).mpr
  intro b z y x
  have turn := congrArg Matrix.transpose ((checkerboardSourceCube_iff_blocks L W S T).mp cube x y z b)
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_mul,
    ← passageBlock_checkerboardMatePassage] at turn
  let e := Equiv.prodComm I I
  calc
    _ = ∑ t : I × I, T (x,y) t • (passageBlock L' b t.2 * passageBlock W' z t.1) := by
      conv_rhs => rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro t _
      exact congrArg (fun c : ℂ => c • (passageBlock L' b t.1 * passageBlock W' z t.2))
        (checkerboardSourceCrossing_turn K t.1 t.2 y x)
    _ = ∑ t : I × I, S t (z,b) • (passageBlock W' t.2 y * passageBlock L' t.1 x) := turn.symm
    _ = _ := by
      conv_lhs => rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro t _
      exact congrArg (fun c : ℂ => c • (passageBlock W' t.1 y * passageBlock L' t.2 x))
        (checkerboardSourceCrossing_turn H t.2 t.1 z b)

end SymPlGH.CopyPartition
