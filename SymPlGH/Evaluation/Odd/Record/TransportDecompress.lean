module

public import SymPlGH.Evaluation.Odd.Record.OldPassPairOpened

/-!
# The decompressed transport on the coordinates of the old word (Lemmas 13.19 and 15.17)

Lemma 13.19 and the base change in the proof of Lemma 15.17.

The compression `(ιᴴ ⊗ 1) M (ι ⊗ 1)` of a frame matrix commuting with the range `ι ιᴴ` of the resolution,
decompressed by the coordinates of the old word, is the frame matrix cut by the range, read on the coordinates of the
old word (`decompress_cmp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Codes.CopyFrame SymPlGH.Evaluation.Odd.Codes.FrameChain
open scoped Matrix Kronecker

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (O : OuterOpening F)
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The decompressed compression of a frame matrix commuting with the range of the resolution** is the frame matrix
cut by the range, on the coordinates of the old word. -/
theorem decompress_cmp (Mb : Matrix (F.Tup O.sort × Z) (F.Tup O.sort × Y) ℂ)
    (hreg : Mb * ((O.res.ι * O.res.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((O.res.ι * O.res.ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * Mb) :
    (tupIota F G M O ⊗ₖ (1 : Matrix Z Z ℂ)) *
        ((O.res.ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * Mb * (O.res.ι ⊗ₖ (1 : Matrix Y Y ℂ))) *
        ((tupIota F G M O)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
      oldWordMat F G M O.sort (((O.res.ι * O.res.ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * Mb) := by
  have hP : (O.res.ι * O.res.ιᴴ) * (O.res.ι * O.res.ιᴴ) = O.res.ι * O.res.ιᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc O.res.ιᴴ, O.res.iso, Matrix.one_mul]
  have hL : (tupIota F G M O ⊗ₖ (1 : Matrix Z Z ℂ)) * (O.res.ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) =
      ((O.res.ι * O.res.ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Prod.map (tupWord F G M O.sort) id) id := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
    ext ⟨p, z⟩ ⟨a, z'⟩
    simp [tupIota, Matrix.mul_apply, Matrix.kroneckerMap_apply]
  have hR : (O.res.ι ⊗ₖ (1 : Matrix Y Y ℂ)) * ((tupIota F G M O)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((O.res.ι * O.res.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix id (Prod.map (tupWord F G M O.sort) id) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
    ext ⟨a, y⟩ ⟨p, y'⟩
    simp [tupIota, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
  calc _ = ((tupIota F G M O ⊗ₖ (1 : Matrix Z Z ℂ)) * (O.res.ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ))) * Mb *
        ((O.res.ι ⊗ₖ (1 : Matrix Y Y ℂ)) * ((tupIota F G M O)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        simp only [Matrix.mul_assoc]
    _ = (((O.res.ι * O.res.ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * Mb * ((O.res.ι * O.res.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix
          (Prod.map (tupWord F G M O.sort) id) (Prod.map (tupWord F G M O.sort) id) := by
        rw [hL, hR, ← Matrix.submatrix_id_id Mb, Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
          Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
        simp
    _ = _ := by
        rw [Matrix.mul_assoc, hreg, ← Matrix.mul_assoc, ← mul_kronecker_mul, hP, Matrix.mul_one]

end SymPlGH.Evaluation.Odd.Record
