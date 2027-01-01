module

public import SymPlGH.Core.KrausSpanChannel

/-!
# A projection filled by selected orthogonal columns

If the projection fixes a set of columns of an orthogonal
basis and has exactly their dimension, it annihilates every
other column. We keep the original column labels throughout.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open Matrix
open scoped Matrix Classical ComplexOrder

variable {I J : Type*} [Fintype I] [DecidableEq J]

/-- A Hermitian projection of the same rank as a selected
family of orthogonal columns has no image on an omitted column. -/
theorem projection_mulVec_col_eq_zero_of_not_selected
    (P : Matrix I I ℂ) (herm : P.IsHermitian)
    (H : Matrix I J ℂ) {scale : ℂ} (live : scale ≠ 0)
    (gram : Hᴴ * H = scale • (1 : Matrix J J ℂ))
    (s : Finset J) (rank : P.rank = s.card)
    (fixed : ∀ j ∈ s, P *ᵥ H.col j = H.col j)
    (j : J) (outside : j ∉ s) : P *ᵥ H.col j = 0 := by
  let K : Matrix I {a // a ∈ s} ℂ := H.submatrix id Subtype.val
  have own : Kᴴ * K = scale • (1 : Matrix {a // a ∈ s} {a // a ∈ s} ℂ) := by
    ext a b
    have read := congrArg (fun G : Matrix J J ℂ => G a.val b.val) gram
    simpa only [K,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq,
      Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,Subtype.ext_iff] using read
  have keeps : P * K = K := by
    ext i a
    exact congrFun (fixed a.val a.property) i
  have sameRange : LinearMap.range K.mulVecLin = LinearMap.range P.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [← keeps,Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
      rw [← Matrix.rank_conjTranspose_mul_self K,own,
        Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero live),
        Matrix.rank_one,rank,Fintype.card_coe]
  have mate : Kᴴ * P = Kᴴ := by
    simpa only [Matrix.conjTranspose_mul,herm.eq] using congrArg Matrix.conjTranspose keeps
  have noCoeff : Kᴴ *ᵥ H.col j = 0 := by
    funext a
    have unequal : a.val ≠ j := fun same => outside (same ▸ a.property)
    have read := congrArg (fun G : Matrix J J ℂ => G a.val j) gram
    simpa only [K,Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,
      Matrix.submatrix_apply,id_eq,Matrix.col_apply,Matrix.smul_apply,Matrix.one_apply_ne unequal,
      smul_zero,Pi.zero_apply] using read
  have lies : P *ᵥ H.col j ∈ LinearMap.range K.mulVecLin := by
    rw [sameRange]
    exact ⟨H.col j,rfl⟩
  obtain ⟨v,read⟩ := lies
  change K *ᵥ v = P *ᵥ H.col j at read
  have zero : scale • v = 0 := by
    calc
      _ = Kᴴ *ᵥ (K *ᵥ v) := by
        rw [Matrix.mulVec_mulVec,own,Matrix.smul_mulVec,Matrix.one_mulVec]
      _ = 0 := by rw [read,Matrix.mulVec_mulVec,mate,noCoeff]
  rw [← read,(smul_eq_zero.mp zero).resolve_left live,Matrix.mulVec_zero]

end SymPlGH.Core
