module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceRangeReading
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotRealize
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedSideRCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The turned action of a cut copy as a right multiplication (Lemma 15.17, `κ(j_i ⊗ x) = x p_i`)

Lemma 15.17 (the copy passes the letter to the
copy at the transported index, `r_(B,S)(j_i ⊗ 1_S) = 1_S ⊗ ĵ_i`, and acts there as the right multiplication,
`κ(j_i ⊗ x) = x p_i`; on an opened copy the matrix on the centre points is a permutation, and
the transported index is used at the far end of a passage), Lemma 15.17 (the turned action is the
passage followed by the right `C`-action in the middle).

The turned action of a block on `d` is `turnD = actD ∘ passD`. For a state `s` of the block whose passage through `d`
is literal up to the transported copy, `passD (s ⊗ 1_d) = 1_d ⊗ ŝ`, and whose transported copy acts through the
chart and the cap as the right cut by `γ`, the action of `s` is that right cut (`stateActO_turnD_of_literalPass`).
For the host of two blocks and a cut state that is the product of block states, the turned action of the host is the
composite of the two block actions (`stateActO_turnedSideRU_of_prod`), so the action of the cut unit is
`ξ (· γ_t)(· γ_f)` (`stateActO_turnedSideR_of_kappa`). Its value is the right multiplication through the passage of
`d`, `c⁻¹ (1 ⊗ ξ L_(γ_t) L_(γ_f)) c` (`unitValC_stateActO_turnedSideR_of_kappa`).

On the range of a piece lying in one opened copy the passage of `d` moves the multiplier `M` to the transported one
`N`, `(1 ⊗ M) c (1 ⊗ A) = c (N ⊗ A)`; the right multiplication then reads as `N ⊗ A` there
(`rightCutMat_mul_one_kron_of_move`). This gives the premises of the selector readings of the two sides at the
transported point (`wordMatChart_piece_turnedTL_true_of_kappa`, `wordMatChart_piece_turnedTL_false_of_kappa`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

section CutMat

variable {Λ Y Y₁ : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype Y₁] [DecidableEq Y₁]

/-- **Right multiplications through a passage compose**: `c⁻¹ (1 ⊗ M) c c⁻¹ (1 ⊗ N) c = c⁻¹ (1 ⊗ M N) c`. -/
theorem rightCutMat_mul_rightCutMat (P : RefPassage Λ Y ℂ) (M N : Matrix Λ Λ ℂ) :
    rightCutMat P M * rightCutMat P N = rightCutMat P (M * N) := by
  unfold rightCutMat
  have h : P.c * (P.cinv * ((1 : Matrix Y Y ℂ) ⊗ₖ N) * P.c) = ((1 : Matrix Y Y ℂ) ⊗ₖ N) * P.c := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P.c_cinv, Matrix.one_mul]
  rw [Matrix.mul_assoc _ P.c, h, ← Matrix.mul_assoc, Matrix.mul_assoc P.cinv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

/-- **The right multiplication through a passage is linear in the multiplier.** -/
theorem rightCutMat_smul (P : RefPassage Λ Y ℂ) (a : ℂ) (M : Matrix Λ Λ ℂ) :
    rightCutMat P (a • M) = a • rightCutMat P M := by
  unfold rightCutMat
  rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]

end CutMat

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

variable {ξ : L.K}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
