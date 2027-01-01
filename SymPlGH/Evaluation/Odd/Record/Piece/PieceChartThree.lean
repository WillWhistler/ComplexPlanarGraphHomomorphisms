module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartFactors

/-!
# A reading on products of three kinds of factors is a product of three charts (Lemma 15.17)

See Lemma 15.17.

A reading `Σ_t (A_a B_b C_c) ⊗ (X_a Y_b Z_c)′` over `t = ((a, b), c)`, multiplied on the left by `L ⊗ 1` for an `L`
commuting with the `A_a`, is the product of the three charts `Σ_a A_a ⊗ X_a′`, `Σ_b L B_b ⊗ Y_b′` and
`Σ_c C_c ⊗ Z_c′` (`leftMul_sum_kron_three`): the factorization of the reading of a slot piece into its pins, the
images of the comparison code and the images of the centre. A central left multiplication commutes with right
multiplications (`leftMulC_comm_rightMul_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

namespace RecordDatum

/-- **A reading on products of three kinds of factors is a product of three charts.** -/
theorem leftMul_sum_kron_three {Rg V W Ia Ib Ic : Type} [Fintype Rg] [DecidableEq Rg] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype Ia] [Fintype Ib] [Fintype Ic] (Lm : Matrix Rg Rg ℂ)
    (A : Ia → Matrix Rg Rg ℂ) (B : Ib → Matrix Rg Rg ℂ) (C : Ic → Matrix Rg Rg ℂ)
    (hLA : ∀ a, Lm * A a = A a * Lm) (X : Ia → Matrix W W ℂ) (Y : Ib → Matrix W W ℂ) (Z : Ic → Matrix W W ℂ)
    (e : V ≃ W) :
    (Lm ⊗ₖ (1 : Matrix V V ℂ)) *
        ∑ t : (Ia × Ib) × Ic, (A t.1.1 * B t.1.2 * C t.2) ⊗ₖ (X t.1.1 * Y t.1.2 * Z t.2).submatrix e e =
      (∑ a, A a ⊗ₖ (X a).submatrix e e) * (∑ b, (Lm * B b) ⊗ₖ (Y b).submatrix e e) *
        (∑ c, C c ⊗ₖ (Z c).submatrix e e) := by
  rw [Matrix.mul_sum, Finset.sum_mul_sum, Finset.sum_mul, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLA a,
    Matrix.mul_assoc (A a) Lm (B b)]

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-- **A central left multiplication commutes with right multiplications.** -/
theorem leftMulC_comm_rightMul_map (laws : R.Laws) {c : R.Reg → L.K} (hc : R.IsCentral c) (x : R.Reg → L.K) :
    R.leftMulC c * (R.rightMul x).map L.complexEmbedding = (R.rightMul x).map L.complexEmbedding * R.leftMulC c := by
  rw [leftMulC, hc, ← Matrix.map_mul, ← Matrix.map_mul, rightMul_mul_rightMul laws, rightMul_mul_rightMul laws,
    IsCentral.prod_comm _ hc]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
