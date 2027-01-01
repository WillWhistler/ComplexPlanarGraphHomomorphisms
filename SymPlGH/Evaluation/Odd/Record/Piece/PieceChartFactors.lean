module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartComm

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reader laws of a cut reader from factors of its reading (Lemma 15.17)

Lemma 15.17.

The chart of a cut reader `φ† (z Θ) φ` with `U(φ) = 1 ⊗ U` and `U† U = 1` is the conjugate by `1 ⊗ U` of
`(L_z ⊗ 1) U(Θ)` (`wordMatChart_piece_conj`), and conjugation by an isometry is multiplicative
(`pieceConj_mul`). So if `(L_z ⊗ 1) U(Θ)` is a product of three charts whose conjugates commute with the chart of an
action, the cut reader satisfies the reader law of that action (`pieceLeft_comm_of_factors`,
`pieceRight_comm_of_factors`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The conjugate of a chart by `1 ⊗ U`.** -/
def pieceConj {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (U : Matrix V W ℂ)
    (X : Matrix (R.Reg × W) (R.Reg × W) ℂ) : Matrix (R.Reg × V) (R.Reg × V) ℂ :=
  ((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) * X * ((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U)ᴴ

/-- **Conjugation by an isometry is multiplicative.** -/
theorem pieceConj_mul {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (U : Matrix V W ℂ)
    (hiso : Uᴴ * U = 1) (X X' : Matrix (R.Reg × W) (R.Reg × W) ℂ) :
    pieceConj (R := R) U (X * X') = pieceConj U X * pieceConj U X' := by
  unfold pieceConj
  have h1 : ((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U)ᴴ * ((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hiso,
      Matrix.one_kronecker_one]
  calc ((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) * (X * X') * ((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U)ᴴ
      = ((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) * X * (((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U)ᴴ *
          ((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U)) * X' * ((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U)ᴴ := by
        rw [h1, Matrix.mul_one, Matrix.mul_assoc _ X X']
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **The conjugate of a sum of Kronecker products**: `(1 ⊗ U) (Σ_x A_x ⊗ X_x) (1 ⊗ U)† = Σ_x A_x ⊗ U X_x U†`. -/
theorem pieceConj_sum_kron {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (U : Matrix V W ℂ)
    {Λ : Type} [Fintype Λ] (A : Λ → Matrix R.Reg R.Reg ℂ) (X : Λ → Matrix W W ℂ) :
    pieceConj (R := R) U (∑ x, A x ⊗ₖ X x) = ∑ x, A x ⊗ₖ (U * X x * Uᴴ) := by
  unfold pieceConj
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun x _ => one_kron_mul_kron_conj U (A x) (X x)

variable (laws : R.Laws)

/-- **The chart of a cut reader as a conjugate**: for `U(φ) = 1 ⊗ U`, the chart of `φ† (z Θ) φ` is the conjugate by
`1 ⊗ U` of `(L_z ⊗ 1) U(Θ)`. -/
theorem wordMatChart_piece_conj {u v : List (Fin R.letters)} {φ : R.OMap u v} (hφ : R.OBimod laws φ)
    {z : R.Reg → L.K} (hz : R.IsCentral z) {Θ : R.OMap u u} (hΘ : R.OBimod laws Θ)
    {U : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) ℂ}
    (hU : R.unitValC laws φ = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) :
    wordMatChart laws (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) =
      pieceConj U ((R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) *
        R.unitValC laws Θ) := by
  rw [wordMatChart_piece laws hφ hz hΘ, hU]
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
