module

public import SymPlGH.Core.PoweredSourceCubeRangeOverlap
public import SymPlGH.Core.Checkerboard.CheckerboardMixedPassageBlocks

/-!
# COPY projections of the original two power ratios

Each row or column of ratio vectors is a Hadamard basis after
multiplication by a fixed diagonal phase. Their normalized
outer products therefore supply the two COPY resolutions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

local notation "n" => (Fintype.card C : ℂ)

private theorem scaledColumns_sum {M : Matrix C C ℂ} (has : M.IsHadamard) :
    (∑ j, n⁻¹ • vecMulVec (fun i => M i j) (star (fun i => M i j))) = 1 := by
  have total : (∑ j, vecMulVec (fun i => M i j) (star (fun i => M i j))) = M * Mᴴ := by
    ext x y
    simp only [Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.star_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  have live : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Finset.smul_sum,total,has.mul_conjTranspose,smul_smul,inv_mul_cancel₀ live,one_smul]

private theorem blockProjections_of_ratioBases
    (L : Matrix (C × C) (C × C) ℂ) (v : C → C → C → ℂ)
    (row : ∀ k, (Matrix.of fun i z => v k z i).IsHadamard)
    (col : ∀ z, (Matrix.of fun i k => v k z i).IsHadamard)
    (read : ∀ k z, passageBlock L k z = n⁻¹ • vecMulVec (v k z) (star (v k z))) :
    CheckerboardBlockProjections L := by
  have live : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have herm (k z : C) : (passageBlock L k z).IsHermitian := by
    rw [read]
    simp [Matrix.IsHermitian]
  have projection (k z : C) : IsIdempotentElem (passageBlock L k z) := by
    have norm : star (v k z) ⬝ᵥ v k z = n := by
      have h := congrArg (fun A : Matrix C C ℂ => A z z) (row k).conjTranspose_mul
      simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Matrix.smul_apply,
        smul_eq_mul,Matrix.one_apply_eq,mul_one,Pi.star_apply,dotProduct] using h
    change passageBlock L k z * passageBlock L k z = passageBlock L k z
    rw [read,Matrix.smul_mul,Matrix.mul_smul,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul,smul_smul,smul_smul,
      norm,mul_assoc,inv_mul_cancel₀ live,mul_one]
  have totalRow (k : C) : ∑ z, passageBlock L k z = 1 := by
    simp only [read]
    exact scaledColumns_sum (row k)
  have totalCol (z : C) : ∑ k, passageBlock L k z = 1 := by
    simp only [read]
    exact scaledColumns_sum (col z)
  exact ⟨herm,
    fun k => product_eq_of_projection_sum (fun z => passageBlock L k z) (herm k) (projection k) (totalRow k),
    fun z => product_eq_of_projection_sum (fun k => passageBlock L k z) (fun k => herm k z)
      (fun k => projection k z) (totalCol z),
    totalRow,totalCol⟩

/-- The left ratio blocks are natural for the original probe COPY. -/
theorem powered_left_ratio_block_projections
    {A B : Matrix C C ℂ} (a : A.IsHadamard) (b : B.IsHadamard)
    (L : Matrix (C × C) (C × C) ℂ)
    (read : ∀ k z, passageBlock L k z = n⁻¹ • vecMulVec (poweredLeftRatio A B z k)
      (star (poweredLeftRatio A B z k))) : CheckerboardBlockProjections L := by
  apply blockProjections_of_ratioBases L (fun k z => poweredLeftRatio A B z k) _ _ read
  · intro k
    have table : (Matrix.of fun i z => poweredLeftRatio A B z k i) =
        (Aᵀᴴ * Matrix.diagonal (fun i => B k i))ᵀ := by
      ext i z
      simp only [Matrix.of_apply,poweredLeftRatio,Matrix.transpose_apply,Matrix.mul_diagonal,
        Matrix.conjTranspose_apply]
    rw [table]
    exact (checkerboardHadamard_mul_phase a.transpose.conjTranspose _ (b.apply_mem k)).transpose
  · intro z
    have table : (Matrix.of fun i k => poweredLeftRatio A B z k i) =
        (B * Matrix.diagonal (fun i => star (A z i)))ᵀ := by
      ext i k
      simp only [Matrix.of_apply,poweredLeftRatio,Matrix.transpose_apply,Matrix.mul_diagonal]
      exact mul_comm _ _
    rw [table]
    exact (checkerboardHadamard_mul_phase b _ (fun i => Unitary.star_mem (a.apply_mem z i))).transpose

/-- Reading the opposite shore uses the adjoints of the two
powered tables and the same two COPY resolutions. -/
theorem powered_right_ratio_block_projections
    {A B : Matrix C C ℂ} (a : A.IsHadamard) (b : B.IsHadamard)
    (R : Matrix (C × C) (C × C) ℂ)
    (read : ∀ l w, passageBlock R l w = n⁻¹ • vecMulVec (poweredRightRatio A B w l)
      (star (poweredRightRatio A B w l))) : CheckerboardBlockProjections R := by
  apply powered_left_ratio_block_projections a.conjTranspose b.conjTranspose R
  intro l w
  have ratio : poweredLeftRatio Aᴴ Bᴴ w l = poweredRightRatio A B w l := by
    funext i
    simp only [poweredLeftRatio,poweredRightRatio,Matrix.conjTranspose_apply,star_star]
  exact (read l w).trans (by rw [ratio])

end SymPlGH.CopyPartition
