module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartThree

/-!
# The reader laws of a cut reader from two factors of its reading (Lemma 15.17)

Lemma 15.17.

The product of two charts `Σ_a A_a ⊗ X_a′` and `Σ_b B_b ⊗ Y_b′` is the chart `Σ_(a,b) A_a B_b ⊗ (X_a Y_b)′`
(`chart_sum_kron_mul`). So the reading of a slot piece on its pins, the images of the comparison code and the images
of the centre is the product of two charts: the pinned images of the comparison code with the head slices and the leg
actions, `Σ_(s,λ) a_s b_s L R(c₀ y_λ) ⊗ (α_s β_s act_λ)′`, and the centre `Σ_z R(y_Z(z)) ⊗ ρ^Z_z†′`
(`leftMul_sum_kron_pinned`, Section 15). When the conjugates of the two factors by the piece commute with the chart of
an action, the cut reader satisfies its reader law (`pieceLeft_comm_of_two_factors`, `pieceRight_comm_of_two_factors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

/-- **The product of two charts on Kronecker products.** -/
theorem chart_sum_kron_mul {Rg V W Ia Ib : Type} [Fintype Rg] [DecidableEq Rg] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype Ia] [Fintype Ib] (A : Ia → Matrix Rg Rg ℂ) (B : Ib → Matrix Rg Rg ℂ)
    (X : Ia → Matrix W W ℂ) (Y : Ib → Matrix W W ℂ) (e : V ≃ W) :
    (∑ a, A a ⊗ₖ (X a).submatrix e e) * (∑ b, B b ⊗ₖ (Y b).submatrix e e) =
      ∑ t : Ia × Ib, (A t.1 * B t.2) ⊗ₖ (X t.1 * Y t.2).submatrix e e := by
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.submatrix_mul_equiv]

/-- **A reading on products of three kinds of factors is a product of two charts**, the first two kinds joined: with
`L` commuting with the `A_a`, `(L ⊗ 1) Σ_t (A_a B_b C_c) ⊗ (X_a Y_b Z_c)′` is the product of
`Σ_(a,b) A_a (L B_b) ⊗ (X_a Y_b)′` and `Σ_c C_c ⊗ Z_c′`. -/
theorem leftMul_sum_kron_pinned {Rg V W Ia Ib Ic : Type} [Fintype Rg] [DecidableEq Rg] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype Ia] [Fintype Ib] [Fintype Ic] (Lm : Matrix Rg Rg ℂ)
    (A : Ia → Matrix Rg Rg ℂ) (B : Ib → Matrix Rg Rg ℂ) (C : Ic → Matrix Rg Rg ℂ)
    (hLA : ∀ a, Lm * A a = A a * Lm) (X : Ia → Matrix W W ℂ) (Y : Ib → Matrix W W ℂ) (Z : Ic → Matrix W W ℂ)
    (e : V ≃ W) :
    (Lm ⊗ₖ (1 : Matrix V V ℂ)) *
        ∑ t : (Ia × Ib) × Ic, (A t.1.1 * B t.1.2 * C t.2) ⊗ₖ (X t.1.1 * Y t.1.2 * Z t.2).submatrix e e =
      (∑ t : Ia × Ib, (A t.1 * (Lm * B t.2)) ⊗ₖ (X t.1 * Y t.2).submatrix e e) *
        (∑ c, C c ⊗ₖ (Z c).submatrix e e) := by
  rw [leftMul_sum_kron_three Lm A B C hLA X Y Z e, chart_sum_kron_mul]

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
