module

public import SymPlGH.Core.Checkerboard.CheckerboardSourceCrossingBlocks

/-!
# A component matching intertwines the two source arrays

A component matching sums over each fibre of the permuted
component. For a pair of reader columns, the two source ratios
either agree up to a common unit phase or have zero sum on each
component. These are the two block calculations for the anchor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {I C : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]

omit [DecidableEq C] in
private theorem checkerboardSourceCrossing_block_outer (H : Matrix I I ℂ) (k i : I) :
    let v (x : I) := H x i * star (H x k)
    passageBlock (checkerboardSourceCrossing H) k i =
      (Fintype.card I : ℂ)⁻¹ • Matrix.vecMulVec v (star v) := by
  intro v
  ext x z
  simp only [checkerboardSourceCrossing_block_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
    smul_eq_mul, Pi.star_apply, v, star_mul, star_star]
  ring

omit [DecidableEq C] in
/-- The literal source blocks intertwine whenever the weighted
matrix and its adjoint carry their ratio columns with conjugate
coefficients. A coefficient of zero handles a discarded pair. -/
theorem checkerboardSourceBlock_intertwines_of_ratioImages
    (A B M : Matrix I I ℂ) (k i : I) (s : ℂ)
    (forward : M *ᵥ (fun x => B x i * star (B x k)) =
      s • (fun x => A x i * star (A x k)))
    (backward : Mᴴ *ᵥ (fun x => A x i * star (A x k)) =
      star s • (fun x => B x i * star (B x k))) :
    passageBlock (checkerboardSourceCrossing A) k i * M =
      M * passageBlock (checkerboardSourceCrossing B) k i := by
  let u (x : I) := A x i * star (A x k)
  let v (x : I) := B x i * star (B x k)
  have row : star u ᵥ* M = star (Mᴴ *ᵥ u) := by
    rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose]
  rw [checkerboardSourceCrossing_block_outer,checkerboardSourceCrossing_block_outer]
  change ((Fintype.card I : ℂ)⁻¹ • vecMulVec u (star u)) * M =
    M * ((Fintype.card I : ℂ)⁻¹ • vecMulVec v (star v))
  first | rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.vecMulVec_mul,Matrix.mul_vecMulVec,row,backward,forward] | (rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, row]; dsimp only; rw [backward, forward])
  congr 1
  ext x z
  simp only [Matrix.vecMulVec_apply,Pi.star_apply,Pi.smul_apply,smul_eq_mul,star_mul,star_star,u,v]
  ring

end SymPlGH.CopyPartition
