module

public import SymPlGH.Problem.Flat.FlatSquareSupport
public import SymPlGH.Problem.WeightedKernelClasses
public import SymPlGH.Problem.NormalizedWeightedKernelClass

/-!
# Column blocks of an odd field

Finite-order ratios give a common modulus on the supported
entries and make the nonzero entries of the squared four-cycle
equal. The two support laws then give complete column classes.
Each class is even and has a normalized Hadamard kernel.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical Matrix

private theorem norm_eq_of_finiteOrderRatio {u v : ℂ} (live : v ≠ 0)
    (finite : IsOfFinOrder (u / v)) : ‖u‖ = ‖v‖ := by
  obtain ⟨n, positive, root⟩ := isOfFinOrder_iff_pow_eq_one.mp finite
  have h := Complex.norm_eq_one_of_pow_eq_one root positive.ne'
  rwa [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr live)] at h

private theorem eq_of_nonnegative_finiteOrderRatio {u v : ℝ}
    (uNN : 0 ≤ u) (vNN : 0 ≤ v) (live : v ≠ 0)
    (finite : IsOfFinOrder (u / v)) : u = v := by
  obtain ⟨n, positive, root⟩ := isOfFinOrder_iff_pow_eq_one.mp finite
  have overC : ((u : ℂ) / (v : ℂ)) ^ n = 1 := by exact_mod_cast root
  have norm := Complex.norm_eq_one_of_pow_eq_one overC positive.ne'
  rwa [norm_div, Complex.norm_of_nonneg uNN, Complex.norm_of_nonneg vNN,
    div_eq_one_iff_eq live] at norm

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- The column classes supplied by the two support laws have
constant even size. Finite-order ratios yield their common
unit-diagonal Hadamard normalization. -/
theorem weightedHadamardKernel_columnBlocks
    (W : Matrix I I ℂ) (hadamard : W.IsHadamard)
    (a : ℕ) (roots : ∀ x y, W x y ^ (2 ^ a : ℕ) = 1)
    (v : I → ℂ) (unit : ∀ x, v x * star (v x) = 1)
    (nonconstant : ∃ x y, v x ≠ v y)
    (symmetric : ∀ i j, weightedHadamardKernel W v i j ≠ 0 ↔
      weightedHadamardKernel W v j i ≠ 0)
    (sameSquare : let T := weightedHadamardKernel W v
      ∀ i j, (T * T) i j ≠ 0 ↔ T i j ≠ 0)
    (ratio : let T := weightedHadamardKernel W v
      ∀ i j k l, T i j ≠ 0 → T k l ≠ 0 → IsOfFinOrder (T i j / T k l))
    (fourCycleRatio : let S := matrixSquaredModulus (weightedHadamardKernel W v)
      ∀ i j k l, (S * S) i j ≠ 0 → (S * S) k l ≠ 0 →
        IsOfFinOrder ((S * S) i j / (S * S) k l)) :
    let T := weightedHadamardKernel W v
    ∃ k : ℕ, 0 < k ∧ Even k ∧ (∑ x, v x) ≠ 0 ∧
      (∀ i, (matrixRowSupport T i).card = k) ∧
      (∀ i j, T i j ≠ 0 ↔ matrixRowSupport T i = matrixRowSupport T j) ∧
      ∀ i, (normalizedWeightedKernelClass W v (matrixRowSupport T i)).IsHadamard ∧
        ∀ x : matrixRowSupport T i,
          normalizedWeightedKernelClass W v (matrixRowSupport T i) x x = 1 := by
  intro T
  let r : ℝ := (Fintype.card I : ℝ) ^ 2
  let S := matrixSquaredModulus T
  have rPos : 0 < r := sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have sumNorm (i : I) : (∑ j, ‖T i j‖ ^ 2) = r :=
    weightedHadamardKernel_rowSquare W hadamard v unit i
  have rowNonzero (i : I) : ∃ j, T i j ≠ 0 := by
    have live : (∑ j, ‖T i j‖ ^ 2) ≠ 0 := (sumNorm i).trans_ne rPos.ne'
    obtain ⟨j, _, entry⟩ := Finset.exists_ne_zero_of_sum_ne_zero live
    exact ⟨j, fun zero => entry (by rw [zero, norm_zero]; norm_num)⟩
  let i₀ : I := Classical.choice inferInstance
  obtain ⟨j₀, h₀⟩ := rowNonzero i₀
  let c := ‖T i₀ j₀‖
  have cPos : 0 < c := norm_pos_iff.mpr h₀
  have flat (i j : I) (live : T i j ≠ 0) : ‖T i j‖ = c :=
    norm_eq_of_finiteOrderRatio h₀ (ratio i j i₀ j₀ live h₀)
  have modulusNN (i j : I) : 0 ≤ S i j := sq_nonneg _
  have squareNN (i j : I) : 0 ≤ (S * S) i j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (modulusNN i a) (modulusNN a j))
  have diagonal_live (i : I) : (S * S) i i ≠ 0 := by
    obtain ⟨j, live⟩ := rowNonzero i
    have reverse := (symmetric i j).mp live
    apply (show 0 < (S * S) i i from ?_).ne'
    rw [Matrix.mul_apply]
    apply Finset.sum_pos' (fun a _ => mul_nonneg (modulusNN i a) (modulusNN a i))
    exact ⟨j, Finset.mem_univ _, mul_pos (sq_pos_of_pos (norm_pos_iff.mpr live))
      (sq_pos_of_pos (norm_pos_iff.mpr reverse))⟩
  have squareFlat (i j : I) (live : (S * S) i j ≠ 0) :
      (S * S) i j = (S * S) i i :=
    eq_of_nonnegative_finiteOrderRatio (squareNN i j) (squareNN i i) (diagonal_live i)
      (fourCycleRatio i j i i live (diagonal_live i))
  obtain ⟨k, kPos, regular, supports⟩ :=
    matrixSupport_eq_of_flatSquaredModulus T c cPos flat r rPos sumNorm symmetric squareFlat sameSquare
  let neighbourhood (i : I) := matrixRowSupport T i
  have reads (i x : I) : x ∈ neighbourhood i ↔ neighbourhood i = neighbourhood x :=
    (mem_matrixRowSupport T i x).trans (supports i x)
  have preserves (i x y : I) (live : T x y ≠ 0) :
      x ∈ neighbourhood i ↔ y ∈ neighbourhood i := by
    have same : neighbourhood x = neighbourhood y := (supports x y).mp live
    rw [reads i x, reads i y, same]
  have even := weightedHadamardKernel_even_class_of_twoPower W hadamard a roots
    v nonconstant (neighbourhood i₀) (preserves i₀)
  rw [regular i₀] at even
  have normal (i : I) :
      (∑ x, v x) ≠ 0 ∧ (normalizedWeightedKernelClass W v (neighbourhood i)).IsHadamard ∧
      ∀ x : neighbourhood i, normalizedWeightedKernelClass W v (neighbourhood i) x x = 1 := by
    apply normalizedWeightedKernelClass_hadamard W hadamard v unit c flat
    · exact Finset.card_pos.mp (regular i ▸ kPos)
    · intro x y inside outside
      by_contra live
      exact outside ((preserves i x y live).mp inside)
    · intro x y hx hy
      exact (supports x y).mpr (((reads i x).mp hx).symm.trans ((reads i y).mp hy))
  exact ⟨k, kPos, even, (normal i₀).1, regular, supports, fun i => (normal i).2⟩

end SymPlGH.TwoSorted
