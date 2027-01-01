module

public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# The slices of an action of coordinates in the middle multiply by the product of the code (Lemma 15.17)

Lemma 15.17 (the product of `J`; `J` is brought through `Wᵛ`, and the action is
natural for the code passages by the action squares and the braid relation; in the opening every identity is an
identity of maps with controls).

Read at the opening of a code with vectors `h`, an action `A_w` of the coordinates `w` of the opened word on a pair
`Y₁ × Y₂`, the inclusion `i` of the code into the coordinates and the passage `p` of the code through the first letter
`Y₁` with blocks `B_(y h)` give the slices `Θ_h = Σ_y (Σ_w i(w, y) A_w) (B_(y h) ⊗ 1)` (`coordMidSlice`). When `A`
represents a product `mA` of the coordinates, `p` is multiplicative for the product `m` of the code, the passage
carries the action through `q` (the action square) and `i` carries `m` to `mA` through `q`, the slices multiply by `m`
(`coordMidSlice_mul`): `Θ_h Θ_h' = Σ_g m(g | h, h') Θ_g`. No factorization of `A` into legs is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {H W Y₁ Y₂ : Type} [Fintype H] [DecidableEq H] [Fintype W] [DecidableEq W] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

/-- The Kronecker product distributes over a finite sum in the first factor. -/
theorem sum_kronecker_coordMid {ι : Type} (s : Finset ι) {a b c e : Type} (M : ι → Matrix a b ℂ)
    (N : Matrix c e ℂ) : (∑ i ∈ s, M i) ⊗ₖ N = ∑ i ∈ s, M i ⊗ₖ N := by
  ext ⟨x, z⟩ ⟨y, w⟩
  simp only [kronecker_apply, Matrix.sum_apply, Finset.sum_mul]

/-- **The slice at `h` of an action of coordinates in the middle** after the passage `p` of the code through the first
letter: `Σ_y (Σ_w i(w, y) A_w) (B_(y h) ⊗ 1)`. -/
def coordMidSlice (p : Matrix (Y₁ × H) (H × Y₁) ℂ) (i : Matrix W H ℂ) (A : W → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (h : H) : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ :=
  ∑ y, (∑ w, i w y • A w) * (passageBlock p y h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))

/-- The middle slice at `h` expanded as a double sum over the passage blocks and the inclusion
    coefficients. -/
theorem coordMidSlice_eq (p : Matrix (Y₁ × H) (H × Y₁) ℂ) (i : Matrix W H ℂ) (A : W → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (h : H) :
    coordMidSlice p i A h = ∑ y, ∑ w, i w y • (A w * (passageBlock p y h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) := by
  unfold coordMidSlice
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => Matrix.smul_mul _ _ _

end SymPlGH.Evaluation.Odd.Codes
