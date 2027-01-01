module

public import SymPlGH.Problem.Native.NativeIndividualFlatCode

/-!
# The original colour support of a nonnegative class return
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.Core
open scoped Matrix ComplexOrder Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A nonnegative return with orthogonal component columns
and unit row sums is uniform on the one input component
occupied in each row. -/
theorem nonnegativeClassReturn_row (classes : Setoid I) (size : ℕ)
    (sizes : ∀ i, (matrixAverageClass classes i).card = size)
    (A W : Matrix I I ℂ) (average : A = (matrixClassAverage classes).map Complex.ofReal)
    (hermitian : A.IsHermitian) (idempotent : A * A = A) (iso : Wᴴ * W = 1)
    (unit : (W * A) *ᵥ (1 : I → ℂ) = 1) (positive : ∀ y x, 0 ≤ (W * A) y x)
    {y x : I} (hit : (W * A) y x ≠ 0) :
    (W * A) y x = (size : ℂ)⁻¹ ∧ ∀ i, ¬ classes.r x i → (W * A) y i = 0 := by
  let B := W * A
  have entry (i j : I) : A i j = if classes.r i j then (size : ℂ)⁻¹ else 0 :=
    (congrArg (fun M : Matrix I I ℂ => M i j) average).trans (matrixClassAverage_map_entry classes sizes i j)
  have gram : Bᴴ * B = A := by
    calc
      _ = A * (Wᴴ * W) * A := by
        simp only [B,Matrix.conjTranspose_mul,hermitian.eq,Matrix.mul_assoc]
      _ = _ := by rw [iso,Matrix.mul_one,idempotent]
  have outside (i : I) (miss : ¬ classes.r x i) : B y i = 0 := by
    have zero : (∑ z, star (B z x) * B z i) = 0 := by
      calc
        _ = (Bᴴ * B) x i := by rw [Matrix.mul_apply]; rfl
        _ = _ := by rw [gram, entry x i,ite_eq_right miss]
    have termNonnegative (z : I) : 0 ≤ star (B z x) * B z i :=
      mul_nonneg (star_nonneg_iff.mpr (positive z x)) (positive z i)
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun z _ => termNonnegative z)).mp
      zero y (Finset.mem_univ y))).resolve_left (star_ne_zero.mpr hit)
  have inside (i : I) (same : classes.r x i) : B y i = B y x := by
    change (W * A) y i = (W * A) y x
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro z _
    rw [entry z i,entry z x]
    by_cases on : classes.r z x
    · rw [ite_eq_left on,ite_eq_left (classes.trans on same)]
    · rw [ite_eq_right on,ite_eq_right (fun h => on (classes.trans h (classes.symm same)))]
  have rowMass : (∑ i, B y i) = 1 := by
    simpa only [Matrix.mulVec,dotProduct,Pi.one_apply,mul_one] using congrFun unit y
  have mass : (size : ℂ) * B y x = 1 := by
    calc
      _ = ∑ _i ∈ matrixAverageClass classes x, B y x := by
        rw [Finset.sum_const,sizes,nsmul_eq_mul]
      _ = ∑ i, if i ∈ matrixAverageClass classes x then B y x else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      _ = ∑ i, B y i := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases same : classes.r x i
        · rw [ite_eq_left ((mem_matrixAverageClass classes).mpr same),inside i same]
        · rw [ite_eq_right (fun h => same ((mem_matrixAverageClass classes).mp h)),outside i same]
      _ = _ := rowMass
  exact ⟨eq_inv_of_mul_eq_one_right mass,outside⟩

end SymPlGH.TwoSorted
