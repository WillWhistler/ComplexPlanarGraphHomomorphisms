module

public import SymPlGH.Evaluation.Odd.Record.WordPieceCharts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of a selected piece read on the opened strand (Lemmas 15.17 and 13.19)

Lemma 15.17 (the opened reader of a slot is the opened projection `Θ_i` of the place of
the slot), Lemma 13.19.

When the value of the reader of a piece is the opened projection `Θ` reindexed along a matching `f` of coordinates,
the chart of the piece `φ† (z Θ) φ` is `(L_z ⊗ 1) V Θ Vᴴ` for `V = (1 ⊗ U) E_f`, `U` the reading of `φ` and `E_f` the
matrix of the matching (`RecordDatum.wordMatChart_piece_strand`). A position law of `Θ` carried by `V`,
`(1 ⊗ Π) V = V C` with `C Θ = [b = p] Θ`, is then the position law of the whole chart of the piece
(`RecordDatum.wordMatChart_piece_position`), the premise `hpos` of the selector reading on the whole chart.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- The matrix of a matching of coordinates. -/
def coordMatchMat {α β : Type} [DecidableEq β] (f : α ≃ β) : Matrix α β ℂ :=
  Matrix.of fun a b => if f a = b then 1 else 0

/-- **A reindexing along a matching is the conjugation by its matrix.** -/
theorem submatrix_eq_coordMatchMat_conj {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (f : α ≃ β)
    (M : Matrix β β ℂ) : M.submatrix f f = coordMatchMat f * M * (coordMatchMat f)ᴴ := by
  ext a a'
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, coordMatchMat, Matrix.conjTranspose_apply, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, apply_ite star, star_one,
    star_zero, mul_ite, mul_one, mul_zero]

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The chart of a selected piece on the opened strand**: for `U(φ) = 1 ⊗ U` and the value of the reader the
opened projection `Θ` reindexed along `f`, `Φ(φ† (z Θ) φ) = (L_z ⊗ 1) V Θ Vᴴ`, `V = (1 ⊗ U) E_f`. -/
theorem wordMatChart_piece_strand {u v : List (Fin R.letters)} {φ : R.OMap u v} (hφ : R.OBimod laws φ)
    {z : R.Reg → L.K} (hz : R.IsCentral z) {Θ : R.OMap u u} (hΘ : R.OBimod laws Θ)
    {U : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) ℂ}
    (hU : R.unitValC laws φ = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) {K : Type} [Fintype K] [DecidableEq K]
    (f : R.Reg × WordIdx R.letterDim u ≃ K) (Θo : Matrix K K ℂ) (hΘv : R.unitValC laws Θ = Θo.submatrix f f) :
    wordMatChart laws (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) =
      (R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) ℂ)) *
        ((((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) * coordMatchMat f) * Θo *
          (((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) * coordMatchMat f)ᴴ) := by
  rw [wordMatChart_piece laws hφ hz hΘ, hU, hΘv, submatrix_eq_coordMatchMat_conj]
  have e : ((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) *
      (R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) =
      (R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) ℂ)) *
        ((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e]
  simp only [Matrix.mul_assoc]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
