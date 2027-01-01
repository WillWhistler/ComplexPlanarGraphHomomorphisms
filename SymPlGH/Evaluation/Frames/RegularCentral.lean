module

public import SymPlGH.Evaluation.Frames.SlotResolutionPassage
public import SymPlGH.Evaluation.Frames.SlotResolutionFrobenius

/-!
# The regular projection is central for the frame product

See Section 13.

On the frame on `sort`, with the regular projection `P = ι ιᴴ` of a slot resolution, the frame product
satisfies `m (P ⊗ 1) = P m = m (1 ⊗ P)` (`SlotResolution.frameMul_regular_left`,
`SlotResolution.frameMul_regular_right`): read through the sector of the fused frame, where the fused
statements hold.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

namespace SlotResolution

private theorem sector_facts :
    (F.sectorMat sort)ᴴ * F.sortProjection sort = (F.sectorMat sort)ᴴ ∧
      F.sectorMat sort * (F.sectorMat sort)ᴴ = F.sortProjection sort ∧
      F.fQ n * F.sortProjection sort = F.sortProjection sort * F.fQ n := by
  have hJJ := F.sectorMat_range sort
  refine ⟨?_, hJJ, F.fusedRegular_sortProjection n sort⟩
  rw [← hJJ, ← Matrix.mul_assoc, F.sectorMat_iso sort, Matrix.one_mul]

/-- `P m = Jᴴ Q M (J ⊗ J)` in the sector `J` of the fused frame. -/
private theorem P_frameMul :
    R.ι * R.ιᴴ * F.frameMul sort =
      (F.sectorMat sort)ᴴ * F.fQ n * F.fusedMul (n + 2) * (F.sectorMat sort ⊗ₖ F.sectorMat sort) := by
  obtain ⟨hJΛ, hJJ, hQΛ⟩ := sector_facts (F := F) (sort := sort)
  rw [R.range, F.frameMul_eq_sectorMat sort]
  change (F.sectorMat sort)ᴴ * F.fQ n * F.sectorMat sort *
      ((F.sectorMat sort)ᴴ * F.fusedMul (n + 2) * (F.sectorMat sort ⊗ₖ F.sectorMat sort)) = _
  calc (F.sectorMat sort)ᴴ * F.fQ n * F.sectorMat sort *
        ((F.sectorMat sort)ᴴ * F.fusedMul (n + 2) * (F.sectorMat sort ⊗ₖ F.sectorMat sort))
      = (F.sectorMat sort)ᴴ * F.fQ n * (F.sectorMat sort * (F.sectorMat sort)ᴴ) *
          F.fusedMul (n + 2) * (F.sectorMat sort ⊗ₖ F.sectorMat sort) := by simp only [Matrix.mul_assoc]
    _ = (F.sectorMat sort)ᴴ * (F.fQ n * F.sortProjection sort) * F.fusedMul (n + 2) *
          (F.sectorMat sort ⊗ₖ F.sectorMat sort) := by rw [hJJ]; simp only [Matrix.mul_assoc]
    _ = (F.sectorMat sort)ᴴ * F.sortProjection sort * F.fQ n * F.fusedMul (n + 2) *
          (F.sectorMat sort ⊗ₖ F.sectorMat sort) := by rw [hQΛ]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hJΛ]

/-- **The regular projection is central for the frame product, on the left factor** (Lemma 13.28). -/
theorem frameMul_regular_left :
    F.frameMul sort * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) = R.ι * R.ιᴴ * F.frameMul sort := by
  obtain ⟨hJΛ, hJJ, hQΛ⟩ := sector_facts (F := F) (sort := sort)
  rw [P_frameMul, R.range, F.frameMul_eq_sectorMat sort]
  have central := F.fusedMul_regular_central (sort := sort)
  change (F.sectorMat sort)ᴴ * F.fusedMul (n + 2) * (F.sectorMat sort ⊗ₖ F.sectorMat sort) *
      (((F.sectorMat sort)ᴴ * F.fQ n * F.sectorMat sort) ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) = _
  have e1 : (F.sectorMat sort ⊗ₖ F.sectorMat sort) *
      (((F.sectorMat sort)ᴴ * F.fQ n * F.sectorMat sort) ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) =
      ((F.sortProjection sort * F.fQ n) ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) *
        (F.sectorMat sort ⊗ₖ F.sectorMat sort) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    congr 1
    rw [← hJJ]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ (F.fusedMul (n + 2)), central,
  ]
  simp only [← Matrix.mul_assoc]
  rw [hJΛ]

/-- **The regular projection is central for the frame product, on the right factor** (Lemma 13.28). -/
theorem frameMul_regular_right :
    F.frameMul sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (R.ι * R.ιᴴ)) = R.ι * R.ιᴴ * F.frameMul sort := by
  obtain ⟨hJΛ, hJJ, hQΛ⟩ := sector_facts (F := F) (sort := sort)
  rw [P_frameMul, R.range, F.frameMul_eq_sectorMat sort]
  have central := fusedMul_regular_central_right (F := F) (sort := sort)
  change (F.sectorMat sort)ᴴ * F.fusedMul (n + 2) * (F.sectorMat sort ⊗ₖ F.sectorMat sort) *
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ ((F.sectorMat sort)ᴴ * F.fQ n * F.sectorMat sort)) = _
  have e1 : (F.sectorMat sort ⊗ₖ F.sectorMat sort) *
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ ((F.sectorMat sort)ᴴ * F.fQ n * F.sectorMat sort)) =
      ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ (F.sortProjection sort * F.fQ n)) *
        (F.sectorMat sort ⊗ₖ F.sectorMat sort) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    congr 1
    rw [← hJJ]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ (F.fusedMul (n + 2)), central,
  ]
  simp only [← Matrix.mul_assoc]
  rw [hJΛ]

end SlotResolution

end SymPlGH.Evaluation.Frames.CodeFamily
