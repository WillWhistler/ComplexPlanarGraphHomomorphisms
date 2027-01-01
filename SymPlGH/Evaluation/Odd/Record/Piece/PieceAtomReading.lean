module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceRangeReading
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyRmul
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyKappa
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyRightMulMoves

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block action on a selected piece at an atom (Lemma 15.17, the checking rule)

Lemma 15.17 (on an opened copy the matrix on centre points is a scalar magic matrix, hence a permutation, and
the transported index is used at the far end of a passage), Lemma 15.16 (the coefficients of a structural code map on
copies are central and pass the carriers).

The chart of a selected piece cut by a central `z` is `(L_z ⊗ 1) V Θ Vᴴ` (`wordMatChart_piece_strand`), so an action
needs to be read only on the range of `L_z ⊗ A`, not on the whole range of `A`. At an atom `z` of the joint algebra
the passage of the letter carries the copy of `z` to the copy of the transported atom `z'`,
`c (L_z ⊗ A) = (1 ⊗ L_(z')) c (1 ⊗ A)`, and an element `γ` of the joint algebra acts on that copy by a scalar,
`z' γ = t z'`. Then the right multiplication by `γ` moves to the scalar `t` on the copy
(`RecordDatum.passMove_rightMul_atom`), the cut unit acts on the copy of the piece by `ξ t`
(`RecordDatum.RecordVacua.hUA_turnedSideR_of_cup_atom`), and the block action on the piece of side `true` is `ξ t`
times its chart (`RecordDatum.RecordVacua.wordMatChart_piece_turnedTL_true_atom`). No scalar form of the single
blocks of the passage on the whole range of `A` is needed.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section AtomRange

variable {r K W W₁ W₂ Y₁ Y₂ : Type} [Fintype r] [DecidableEq r] [Fintype K] [DecidableEq K] [Fintype W]
  [DecidableEq W] [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

/-- **A frame factor beside the identity acts on a strand reading through its frame factor**:
`(F' ⊗ 1) strandReading e F A B = strandReading e (F' F) A B`. -/
theorem kron_one_mul_strandReading_left (e : W ≃ W₁ × W₂) (F' : Matrix r r ℂ) (F : Matrix r K ℂ)
    (A : Matrix W₁ Y₁ ℂ) (B : Matrix W₂ Y₂ ℂ) :
    (F' ⊗ₖ (1 : Matrix W W ℂ)) * strandReading e F A B = strandReading e (F' * F) A B := by
  have h1 : F' ⊗ₖ (1 : Matrix W W ℂ) =
      (F' ⊗ₖ (1 : Matrix (W₁ × W₂) (W₁ × W₂) ℂ)).submatrix (Equiv.prodCongr (Equiv.refl r) e)
        (Equiv.prodCongr (Equiv.refl r) e) := by
    ext p q
    simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Prod.map, id, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [h1, strandReading, strandReading, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

end AtomRange

namespace RecordDatum

section CutAtom

variable {Λ Y Y₁ : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype Y₁] [DecidableEq Y₁]

end CutAtom

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordVacua

variable {laws : R.Laws} {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
