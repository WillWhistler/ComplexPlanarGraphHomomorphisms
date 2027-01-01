module

public import SymPlGH.Core.PositiveComponentRowEigenvectors

/-!
# Common row sums from two positive Grams

The row sums of a positive matrix form an eigenvector of its
left Gram. The common row sums of both Grams identify its
eigenvalue and force a constant row-sum vector.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open scoped Classical BigOperators Matrix

variable {I : Type} [Fintype I] [Nonempty I]

/-- Common row sums of both self Grams imply common row sums
of the positive original table. -/
theorem rowSums_equal_of_positive_grams
    (A : Matrix I I ℝ) (positive : ∀ i j, 0 < A i j)
    (left : ∀ i j, ∑ k, (A * Aᵀ) i k = ∑ k, (A * Aᵀ) j k)
    (right : ∀ i j, ∑ k, (Aᵀ * A) i k = ∑ k, (Aᵀ * A) j k)
    (i j : I) : ∑ k, A i k = ∑ k, A j k := by
  let B := A * Aᵀ
  let C := Aᵀ * A
  let root := Classical.choice (inferInstance : Nonempty I)
  let c := ∑ k, B root k
  let d := ∑ k, C root k
  let u := A *ᵥ (1 : I → ℝ)
  have leftSums (i : I) : ∑ k, B i k = c := left i root
  have rightSums : C *ᵥ (1 : I → ℝ) = d • (1 : I → ℝ) := by
    funext i
    simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul]
      using right i root
  have eigen : B *ᵥ u = d • u := by
    calc
      _ = A *ᵥ (C *ᵥ (1 : I → ℝ)) := by simp only [B,C,u,Matrix.mulVec_mulVec,Matrix.mul_assoc]
      _ = _ := by rw [rightSums, Matrix.mulVec_smul]
  have symmetric : Bᵀ = B := by simp only [B,Matrix.transpose_mul,Matrix.transpose_transpose]
  have cols (j : I) : ∑ i, B i j = c := by
    have entry (i : I) : B i j = B j i := congrFun (congrFun symmetric j) i
    simpa only [entry] using leftSums j
  have mass : 0 < ∑ k, u k := by
    apply Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
    change 0 < ∑ j, A k j * (1 : I → ℝ) j
    exact Finset.sum_pos (fun j _ => by simpa only [Pi.one_apply,mul_one] using positive k j) Finset.univ_nonempty
  have same : d = c := by
    apply mul_right_cancel₀ mass.ne'
    calc
      _ = ∑ i, (d • u) i := by simp only [Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
      _ = ∑ i, (B *ᵥ u) i := by rw [eigen]
      _ = ∑ j, (∑ i, B i j) * u j := by
        simp_rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_comm
      _ = _ := by simp only [cols,Finset.mul_sum]
  have positiveB (i j : I) : 0 < B i j := by
    change 0 < ∑ k, A i k * A j k
    exact Finset.sum_pos (fun k _ => mul_pos (positive i k) (positive j k)) Finset.univ_nonempty
  have constant := (realRowSumEigenvector_iff_componentConstant B (fun _ => ()) c
    (fun i j => (positiveB i j).le) (fun i j => ⟨fun _ => rfl,fun _ => positiveB i j⟩)
    leftSums u).mp (same ▸ eigen) i j rfl
  simpa only [u,Matrix.mulVec,dotProduct,Pi.one_apply,mul_one] using constant

end SymPlGH.Core
