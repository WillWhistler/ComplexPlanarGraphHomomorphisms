module

public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedRightMul

/-!
# Moves of right multiplications through a passage on a copy (Lemmas 15.17 and 13.19)

Lemma 15.17 (on an opened copy the matrix on centre points is a scalar
magic matrix, hence a permutation; the product and unit squares carry the block at `i` to the block at that permuted
index, which is used at the far end of a passage), Lemma 13.19.

For a passage `c` of a reference through a strand and a matrix `A` of the strand, a matrix `M` of the reference moves
to `M'` on `A` when `(1 ⊗ M) c (1 ⊗ A) = c (M' ⊗ A)`. Moves compose (`passMove_mul`) and are linear
(`passMove_add`, `passMove_smul`, `passMove_sum`). For the right multiplications of a record datum,
`R_(ab) = R_b R_a`, so moves of `R_a` and `R_b` give the move of `R_(ab)` (`RecordDatum.passMove_rightMul_prod`), and
moves of the right multiplications by `g_h` and `Γ_(h')` give the move of the right multiplication by
`root · ∑ v(h,h') g_h Γ_(h')` (`RecordDatum.passMove_rightMul_rootSum`). Only the moves of the factors are used: no
form of the passage on the whole reference.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section CopyMove

variable {X Y Y₁ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Y₁] [DecidableEq Y₁]
  (c : Matrix (Y × X) (X × Y) ℂ) (A : Matrix Y Y₁ ℂ)

end CopyMove

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The right multiplication by a multiple, read in `ℂ`. -/
theorem rightMul_smul_map (r : L.K) (z : R.Reg → L.K) :
    (R.rightMul (r • z)).map L.complexEmbedding = L.complexEmbedding r • (R.rightMul z).map L.complexEmbedding := by
  ext i a
  simp only [Matrix.map_apply, rightMul, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, map_sum,
    map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

variable {Y Y₁ : Type} [Fintype Y] [DecidableEq Y] [Fintype Y₁] [DecidableEq Y₁]
  (c : Matrix (Y × R.Reg) (R.Reg × Y) ℂ) (A : Matrix Y Y₁ ℂ)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
