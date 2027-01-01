module

public import SymPlGH.Core.MixedMatrixWord
/-!
# The code factor of the cut at `t :: ts` from the singleton star of the code (Lemma 15.17)

See Lemmas 15.17 and 13.19.

* `codeT_assembly_star` (matrix algebra): `codeT_assembly` with its singleton star premise in the form of the
  singleton star at the pair of the cell on the star vectors: the step merge `Sd` of the first pair beside the lift and
  the word, after the passage `O` of the code relative to its pair, is the adjoint transported passage `Lt` after the
  step merge, on `Z = mP Y`. The merge `sH` is `Sd ⊗ 1` read on the coordinates of the star vectors, and `Og′` is
  `1 ⊗ O` read on the same coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section CodeTStar

variable {T Pp Xc Wu R1 R3 R4 C : Type} [Fintype T] [DecidableEq T] [Fintype Pp] [DecidableEq Pp] [Fintype Xc]
  [DecidableEq Xc] [Fintype Wu] [DecidableEq Wu] [Fintype R1] [Fintype R3] [Fintype R4]

omit [Fintype T] [DecidableEq T] [Fintype Pp] [DecidableEq Pp] [Fintype Xc] [DecidableEq Xc] [Fintype Wu]
  [DecidableEq Wu] [Fintype R1] [Fintype R3] [Fintype R4] in
/-- A product read through a bijection of the inner coordinates on the left factor. -/
theorem star_submatrix_id_mul {A B B' D : Type} [Fintype B] [Fintype B'] (M : Matrix A B ℂ) (e : B' ≃ B)
    (N : Matrix B' D ℂ) : M.submatrix id e * N = M * N.submatrix e.symm id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  rw [← e.sum_comp]
  simp

end CodeTStar

end SymPlGH.Evaluation.Odd.Record
