module

public import SymPlGH.Core.Matrix.MatrixStochasticClassAverage
public import Mathlib.Algebra.Algebra.Basic

/-!
# The image of class averaging

Averaging replaces each coordinate by the mean over its class.
This identifies the fixed subspace and the image over any field
containing the real matrix entries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open scoped Matrix BigOperators

variable {I : Type*} [Fintype I] {K : Type*} [Field K] [Algebra ℝ K]

/-- Related indices have the same finite class. -/
theorem matrixAverageClass_congr (classes : Setoid I) {i j : I} (related : classes.r i j) :
    matrixAverageClass classes i = matrixAverageClass classes j := by
  ext k
  simp only [mem_matrixAverageClass]
  exact ⟨fun h => classes.trans (classes.symm related) h, fun h => classes.trans related h⟩

/-- The embedded matrix gives the arithmetic mean on each class. -/
theorem matrixClassAverage_map_mulVec (classes : Setoid I) (v : I → K) (i : I) :
    ((matrixClassAverage classes).map (algebraMap ℝ K)).mulVec v i =
      ((matrixAverageClass classes i).card : K)⁻¹ * ∑ j ∈ matrixAverageClass classes i, v j := by
  classical
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  simp only [matrixAverageClass, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases support : classes.r i j <;> simp [matrixClassAverage, matrixAverageClass, support]

/-- A vector is fixed by class averaging exactly when it is constant
on each class. -/
theorem matrixClassAverage_map_mulVec_eq_self_iff (classes : Setoid I) (v : I → K) :
    ((matrixClassAverage classes).map (algebraMap ℝ K)).mulVec v = v ↔
      ∀ i j, classes.r i j → v i = v j := by
  constructor
  · intro fixed i j related
    have same := matrixAverageClass_congr classes related
    calc
      v i = _ := (congrFun fixed i).symm
      _ = ((matrixClassAverage classes).map (algebraMap ℝ K)).mulVec v j := by
        rw [matrixClassAverage_map_mulVec, matrixClassAverage_map_mulVec, same]
      _ = v j := congrFun fixed j
  · intro constant
    funext i
    have positive : 0 < (matrixAverageClass classes i).card :=
      Finset.card_pos.mpr ⟨i, (mem_matrixAverageClass classes).mpr (classes.refl i)⟩
    have nonzero : ((matrixAverageClass classes i).card : K) ≠ 0 := by
      rw [← map_natCast (algebraMap ℝ K)]
      exact (map_ne_zero (algebraMap ℝ K)).mpr (Nat.cast_ne_zero.mpr positive.ne')
    have value : (∑ j ∈ matrixAverageClass classes i, v j) =
        ((matrixAverageClass classes i).card : K) * v i := by
      calc
        _ = ∑ _ ∈ matrixAverageClass classes i, v i := by
          exact Finset.sum_congr rfl
            (fun j hj => (constant i j ((mem_matrixAverageClass classes).mp hj)).symm)
        _ = _ := by simp
    rw [matrixClassAverage_map_mulVec, value, ← mul_assoc, inv_mul_cancel₀ nonzero, one_mul]

end SymPlGH.Core
