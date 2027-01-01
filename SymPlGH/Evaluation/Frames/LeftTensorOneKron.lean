module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules

/-!
# The left tensor rule of an opened map through a unitary passage

Lemma 13.25 (the tensor rule of opened maps), decision (Section 44).

Through a unitary passage `c` (`cᴴ c = 1`), the left tensor rule of the opening `1 ⊗ g` of a map `g` is
`1 ⊗ 1 ⊗ g` (`ltensorMat_one_kron`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable {X Z Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

/-- **The left tensor rule of `1 ⊗ g` through a unitary passage is `1 ⊗ 1 ⊗ g`.** -/
theorem ltensorMat_one_kron (c : Matrix (Z × X) (X × Z) ℂ) (hc : cᴴ * c = 1) (g : Matrix Y' Y ℂ) :
    ltensorMat c ((1 : Matrix X X ℂ) ⊗ₖ g) = (1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix Z Z ℂ) ⊗ₖ g) := by
  have e : ((1 : Matrix Z Z ℂ) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ g)) * passInMat c Y =
      passInMat c Y' * ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix Z Z ℂ) ⊗ₖ g)) := by
    ext ⟨z, x, y'⟩ ⟨x', z', y⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type, passInMat, kroneckerMap_apply, Matrix.one_apply]
    ring
  unfold ltensorMat
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, passInMat_adj_mul c hc, Matrix.one_mul]

end SymPlGH.Evaluation.Frames
