module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMerges
public import SymPlGH.Evaluation.Odd.Fine.MergeReassembly

/-!
# The merge decomposition of the maps of the frame with adjoined pairs (Lemma 15.17)

Lemma 15.17 (in the regular opening `F_R` by the old regular reference `R`, `F_R(X_)` is the direct sum over the
position pairs `c` of the transported `X^c`), Section 13 (the multiplication of a pattern is a central orthogonal
projection even in the original algebra; the merges `β_i = m(I ⊗ γ_i)` together identify it unitarily with `n_s`
copies of `K`).

For maps `J` of the coordinates of the frame with `p` adjoined pairs beside a factor `Y` (the word coordinates):

* `eq_sum_compress_of_commute`: a map commuting with the range projections of a family of isometries whose ranges sum
  to the identity is the sum of its compressions merged back;
* `eq_sum_mergeCoordOn`: a map commuting with the ranges of the merges `m_c` of the pairs (`mergeCoordOn`) is the sum
  over the position pairs `c` of its compressions `m_cᴴ J m_c` merged back (when the old slots are full).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A map commuting with the range projections of isometries whose ranges sum to the identity is the sum of its
compressions merged back.** -/
theorem eq_sum_compress_of_commute {ι V W : Type*} [Fintype ι] [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (s : ι → Matrix V W ℂ) (iso : ∀ x, (s x)ᴴ * s x = 1) (sum : ∑ x, s x * (s x)ᴴ = 1)
    (J : Matrix (V × Y) (V × Y) ℂ)
    (comm : ∀ x, ((s x * (s x)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * J = J * ((s x * (s x)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) :
    J = ∑ x, (s x ⊗ₖ (1 : Matrix Y Y ℂ)) * ((s x ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * J * (s x ⊗ₖ (1 : Matrix Y Y ℂ))) *
      (s x ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
  have proj (x : ι) : (s x ⊗ₖ (1 : Matrix Y Y ℂ)) * (s x ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ =
      (s x * (s x)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have idem (x : ι) : ((s x * (s x)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * ((s x * (s x)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (s x * (s x)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (s x)ᴴ, iso,
      Matrix.one_mul]
  have total : ∑ x, (s x * (s x)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) = 1 := by
    rw [← Fine.sum_kronecker_one, sum, Matrix.one_kronecker_one]
  calc J = (∑ x, (s x * (s x)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * J := by rw [total, Matrix.one_mul]
    _ = _ := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← idem x, Matrix.mul_assoc, comm x, ← Matrix.mul_assoc, ← proj x]
      simp only [Matrix.mul_assoc]

variable (F : CodeFamily Bool) (O : OuterOpening F)

end SymPlGH.Evaluation.Odd
