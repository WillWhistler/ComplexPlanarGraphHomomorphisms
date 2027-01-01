module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceOperatorReading
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedTLWholePositions
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceLetterPosition

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block action on a selected piece from its reading on the range of the piece (Lemma 15.17)

Lemma 15.17 (the opened reader of a slot on `S_i^∨ ⊗ S_j`; the diagonal
at the common reference: `κ(j_i ⊗ x) = x p_i`).

The chart of a selected piece is read through `V = (1 ⊗ (A ⊗ B))` reindexed, `A` the identification of the first
letter of the opened pair with the first record letter. A block action `∑_t B_t ⊗ (C_t ⊗ D_t)` on the pair word
with `(∑_t B_t ⊗ (C_t ⊗ D_t)) (1 ⊗ (A ⊗ B)) = E ⊗ (A ⊗ B)` is carried by `V` to the reference reading `E ⊗ 1`
(`sum_kron_submatrix_mul_strandReading`); on side `true` this follows from the reading of the action on the first
letter on the range of `A`, `(∑_w B_w ⊗ P_w) (1 ⊗ A) = E ⊗ A` (`sum_kron_one_mul_kron_of_range`), which is
`κ(j_k ⊗ x) = x p_k` on the copy of the piece. The action on the piece is then `(E ⊗ 1) Φ(piece)`, with no
reading of the place beyond `V` (`RecordDatum.RecordVacua.wordMatChart_piece_turnedTL_true_of_range`,
`RecordDatum.RecordVacua.wordMatChart_piece_turnedTL_false_of_range`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Range

variable {r W W₁ W₂ Y₁ Y₂ : Type} [Fintype r] [DecidableEq r] [Fintype W] [DecidableEq W] [Fintype W₁]
  [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

end Range

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The reading of a matched opened strand: `(1 ⊗ U) E_(1 × g) = strandReading e 1 A B` from `U E_g = (A ⊗ B)`
reindexed. -/
theorem one_kron_coordMatch_eq_strandReading {u v : List (Fin R.letters)} {Y₁ Y₂ W₁ W₂ : Type} [Fintype Y₁]
    [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    (U : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) ℂ) (g : WordIdx R.letterDim u ≃ Y₁ × Y₂)
    (e : WordIdx R.letterDim v ≃ W₁ × W₂) (A : Matrix W₁ Y₁ ℂ) (B : Matrix W₂ Y₂ ℂ)
    (hV : U * coordMatchMat g = (A ⊗ₖ B).submatrix e id) :
    ((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) * coordMatchMat (Equiv.prodCongr (Equiv.refl R.Reg) g) =
      strandReading e (1 : Matrix R.Reg R.Reg ℂ) A B := by
  rw [coordMatchMat_prodCongr, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hV, strandReading]
  ext p q
  rfl

/-- **A reference reading by a right multiplication commutes with the left multiplication by a central element**
(the premise `hEz` at `E = R(γ)`). -/
theorem rightMulC_comm_leftMulC (laws : R.Laws) {z : R.Reg → L.K} (hz : R.IsCentral z) (γ : R.Reg → L.K) :
    (R.rightMul γ).map L.complexEmbedding * R.leftMulC z = R.leftMulC z * (R.rightMul γ).map L.complexEmbedding := by
  unfold RecordDatum.leftMulC
  rw [hz, ← Matrix.map_mul, ← Matrix.map_mul, rightMul_mul_rightMul laws, rightMul_mul_rightMul laws,
    prod_comm_of_central hz γ]

/-- **The chart of a map of opened words commutes with the left multiplications of the reference.** -/
theorem wordMatChart_comm_leftMulC (laws : R.Laws) {u v : WordCat laws} (f : u ⟶ v) (z : R.Reg → L.K) :
    wordMatChart laws f * (R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u.word) (WordIdx R.letterDim u.word) ℂ)) =
      (R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v.word) (WordIdx R.letterDim v.word) ℂ)) *
        wordMatChart laws f := by
  have h := Chains.BimHom.left_comm
    (show Chains.BimHom (R.openedObj laws u.word).bim (R.openedObj laws v.word).bim from f)
    ⟨R.leftMulC z, Submodule.subset_span ⟨z, rfl⟩⟩
  exact h

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d} {ξ : L.K}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
