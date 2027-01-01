module

public import SymPlGH.Core.SplitBlockCentreKraus
public import SymPlGH.Core.KrausColumnProjection

/-!
# The matrix span of the split Kraus columns

The occupied Kraus columns span exactly the block matrices
that act on each multiplicity factor. Their explicit coefficients
are the entries of those smaller matrices.
-/

@[expose] public section

namespace SymPlGH

open ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {A : Type*} [Fintype A] [DecidableEq A] (d m : A → ℕ)

private theorem split_block_kraus_linear_combination (c : SplitBlockKrausLabels m → ℂ) :
    (∑ z, c z • splitBlockKrausMatrix d m z) =
      Matrix.blockDiagonal' fun a =>
        (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ) ⊗ₖ
          Matrix.of (fun i j : Fin (m a) => c ⟨a,i,j⟩ * (Real.sqrt (m a : ℝ) : ℂ)⁻¹) := by
  ext ⟨a,i,u⟩ ⟨b,j,v⟩
  simp only [Matrix.sum_apply,Fintype.sum_sigma,Matrix.smul_apply,smul_eq_mul,
    splitBlockKrausMatrix,splitBlockKrausUnit]
  by_cases same : a = b
  · subst b
    rw [Finset.sum_eq_single a]
    · simp only [Matrix.blockDiagonal'_apply_eq,Pi.single_eq_same,Matrix.kronecker_apply,
        Fintype.sum_prod_type,Matrix.of_apply,Matrix.single_apply]
      by_cases defi : i = j
      · subst j
        simp only [Matrix.one_apply_eq,one_mul]
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v]
          · simp
          · intro v' _ different
            simp [different]
          · simp
        · intro u' _ different
          simp [different]
        · simp
      · simp only [Matrix.one_apply_ne defi,zero_mul,mul_zero,Finset.sum_const_zero]
    · intro g _ different
      simp only [Matrix.blockDiagonal'_apply_eq,Pi.single_eq_of_ne (Ne.symm different),
        Matrix.zero_apply,mul_zero,Finset.sum_const_zero]
    · simp
  · simp only [Matrix.blockDiagonal'_apply_ne _ _ _ same,mul_zero,Finset.sum_const_zero]

/-- Arbitrary coefficient combinations of the occupied Kraus
columns correspond exactly to the explicit multiplicity matrix
of each block. -/
theorem exists_mulVec_splitBlockKraus_iff
    (m_pos : ∀ a, 0 < m a) (Y : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ) :
    (∃ c : SplitBlockKrausLabels m → ℂ, entries Y = krausColumnFactor (splitBlockKrausFactor d m) *ᵥ c) ↔
    ∃ B : ∀ a, Matrix (Fin (m a)) (Fin (m a)) ℂ, Y =
      Matrix.blockDiagonal' (fun a => (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ) ⊗ₖ B a) := by
  have write (c : SplitBlockKrausLabels m → ℂ) :
      krausColumnFactor (splitBlockKrausFactor d m) *ᵥ c =
        entries (∑ z, c z • splitBlockKrausMatrix d m z) := by
    funext ⟨u,v⟩
    simp only [krausColumnFactor,splitBlockKrausFactor,Matrix.mulVec,dotProduct,entries,
      Matrix.submatrix_apply,Prod.swap_prod_mk,id_eq,Matrix.of_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,mul_comm]
  constructor
  · rintro ⟨c,value⟩
    let B (a : A) := Matrix.of (fun i j : Fin (m a) => c ⟨a,i,j⟩ * (Real.sqrt (m a : ℝ) : ℂ)⁻¹)
    refine ⟨B,?_⟩
    rw [write c,split_block_kraus_linear_combination] at value
    ext u v
    exact congrFun value (u,v)
  · rintro ⟨B,value⟩
    let c : SplitBlockKrausLabels m → ℂ := fun z => B z.1 z.2.1 z.2.2 * (Real.sqrt (m z.1 : ℝ) : ℂ)
    refine ⟨c,?_⟩
    rw [write c,split_block_kraus_linear_combination,value]
    congr 1
    congr 1
    funext a
    congr 1
    ext x y
    have live : (Real.sqrt (m a : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr (m_pos a))).ne'
    simp only [c,Matrix.of_apply,mul_assoc,mul_inv_cancel₀ live,mul_one]

omit [Fintype A] in
/-- In the original coordinates the opposite partial trace
fixes exactly the multiplicity matrices. -/
theorem splitBlockCommutantExpectation_fixed_iff
    (d_pos : ∀ a, 0 < d a) (Y : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ) :
    splitBlockCommutantExpectation d m Y = Y ↔
      ∃ B : ∀ a, Matrix (Fin (m a)) (Fin (m a)) ℂ, Y =
        Matrix.blockDiagonal' (fun a => (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ) ⊗ₖ B a) := by
  let e := swapSplitBlockFactors d m
  let X := Y.submatrix e.symm e.symm
  have trans : splitBlockCommutantExpectation d m Y = Y ↔ splitBlockExpectation m d X = X := by
    constructor
    · intro same
      have h := congrArg (fun N : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ =>
        N.submatrix e.symm e.symm) same
      change ((splitBlockExpectation m d X).submatrix e e).submatrix e.symm e.symm = X at h
      simpa only [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id] using h
    · intro same
      change (splitBlockExpectation m d X).submatrix e e = Y
      rw [same]
      simp only [X,Matrix.submatrix_submatrix,Equiv.symm_comp_self,Matrix.submatrix_id_id]
  have reindex (B : ∀ a, Matrix (Fin (m a)) (Fin (m a)) ℂ) :
      (Matrix.blockDiagonal' (fun a => B a ⊗ₖ (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ))).submatrix e e =
        Matrix.blockDiagonal' (fun a => (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ) ⊗ₖ B a) := by
    ext ⟨a,i,u⟩ ⟨b,j,v⟩
    change Matrix.blockDiagonal' (fun a => B a ⊗ₖ (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ))
      ⟨a,u,i⟩ ⟨b,v,j⟩ = _
    by_cases same : a = b
    · subst b
      simp only [Matrix.blockDiagonal'_apply_eq,Matrix.kronecker_apply,mul_comm]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ same,Matrix.blockDiagonal'_apply_ne _ _ _ same]
  rw [trans,splitBlockExpectation_fixed_iff m d d_pos X]
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B,?_⟩
    have h := congrArg (fun N : Matrix (SplitBlockCarrier m d) (SplitBlockCarrier m d) ℂ =>
      N.submatrix e e) hB
    rw [reindex] at h
    simpa only [X,Matrix.submatrix_submatrix,Equiv.symm_comp_self,Matrix.submatrix_id_id] using h
  · rintro ⟨B,hB⟩
    refine ⟨B,?_⟩
    rw [← reindex B] at hB
    dsimp only [X]
    rw [hB]
    simp only [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id]

end SymPlGH
