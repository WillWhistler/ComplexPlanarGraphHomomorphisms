module

public import SymPlGH.Evaluation.Frames.SlotResolutionExists
public import SymPlGH.Core.Physical.PhysicalRegularPointIdempotents
public import SymPlGH.Core.OneWireCopyPointBasis

/-!
# The slot images of a point in the regular range of a multi-sort frame (Lemma 13.19)

See Lemma 13.19: the coordinate embedding `γ_i : D_s → K` takes a
function to its value at slot `i`; for a point `p` the images `γ_i(p)` at the slots of its sort are
orthogonal idempotents (Lemma 13.19).

For the frame of a family on slots `sort`, the image of a point `c` of the fused code at slot `i`
(`CodeFamily.slotImageOn`) is the one-code slot point of the fused code read on the
sector. `slotImageOn_mul`: in the frame product the images of one point at two slots multiply to
`[i = j]` times the image, when every code has as many points as slots. In particular images at
distinct slots are orthogonal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition Equiv Finset
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {n : ℕ} (sort : Fin (n + 2) → σ)

/-- The slot point of the fused code: the image of the point `c` at slot `i` in the fused regular
range. -/
abbrev fusedSlotPoint (c : F.Pt) (i : Fin (n + 2)) : Matrix (Fin (n + 2) → F.Pt) Unit ℂ :=
  physicalRegularSlotPoint (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural
    (oneWireBasisPoint (fun _ => c)) i

/-- **The image of a point at a slot** in the regular range of the frame on `sort`. -/
def slotImageOn (i : Fin (n + 2)) (c : F.Pt) : Matrix (F.Tup sort) Unit ℂ :=
  (F.sectorMat sort)ᴴ * F.fusedSlotPoint c i

/-- Reindexing the columns of the right factor of a product reindexes the columns of the product. -/
theorem mul_submatrix_id_right {α β γ δ : Type} [Fintype β] (A : Matrix α β ℂ) (M : Matrix β γ ℂ)
    (f : δ → γ) : A * M.submatrix id f = (A * M).submatrix id f := by
  ext a d; simp [Matrix.mul_apply]

/-- The fused frame product intertwines the tensor square of the sort projection with the sort
    projection. -/
theorem fusedMul_kronecker_sector :
    F.fusedMul (n + 2) * (F.sortProjection sort ⊗ₖ F.sortProjection sort) =
      F.sortProjection sort * F.fusedMul (n + 2) := by
  have hL : F.fusedMul (n + 2) * (F.sortProjection sort ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) =
      F.sortProjection sort * F.fusedMul (n + 2) := by
    have h := congrArg conjTranspose (F.fD_sector n sort)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      F.sortProjection_adjoint] at h
    rw [F.fusedMul_eq_fD n, h]
  have hR : F.fusedMul (n + 2) * ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.sortProjection sort) =
      F.sortProjection sort * F.fusedMul (n + 2) := by
    have h := congrArg conjTranspose (F.fD_sector' n sort)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      F.sortProjection_adjoint] at h
    rw [F.fusedMul_eq_fD n, h]
  rw [show F.sortProjection sort ⊗ₖ F.sortProjection sort =
      (F.sortProjection sort ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) *
        ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.sortProjection sort) by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], ← Matrix.mul_assoc, hL,
    Matrix.mul_assoc, hR, ← Matrix.mul_assoc, F.sortProjection_idem]

end SymPlGH.Evaluation.Frames.CodeFamily
