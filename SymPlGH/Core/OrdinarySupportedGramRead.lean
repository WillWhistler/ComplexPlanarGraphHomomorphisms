module

public import SymPlGH.Core.OrdinaryReducedGramCoefficientRead

/-!
# Supported coordinates of a retained Gram

A permutation of the discarded coordinates leaves the Gram
unchanged. A chart can also insert the discarded coordinates
isometrically and carry a nonzero scalar. Normalization then gives
the original exact read on the supported retained coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open Matrix
open scoped Classical BigOperators

variable {K A B X Y : Type} [Field K] (conjugate : K →+* K)

/-- The normalized reduced Gram matrix is invariant under reindexing the rows. -/
theorem normalizedOrdinaryReducedGram_reindex_rows [Fintype A] [Fintype B] [Fintype X]
    (order : B ≃ A) (U : Matrix A X K) :
    normalizedOrdinaryReducedGram conjugate (U.submatrix order id) =
      normalizedOrdinaryReducedGram conjugate U := by
  have gram : ordinaryReducedGram conjugate (U.submatrix order id) = ordinaryReducedGram conjugate U := by
    ext x y
    simp only [ordinaryReducedGram,Matrix.mul_apply,Matrix.transpose_apply,Matrix.map_apply,
      Matrix.submatrix_apply,id_eq]
    exact Fintype.sum_equiv order _ _ (fun _ => rfl)
  change ordinaryTraceNormalize (ordinaryReducedGram conjugate (U.submatrix order id)) = _
  rw [gram]
  rfl

/-- Restrict the discarded index to its actual support. No ambient
colour outside that support contributes to the trace. -/
theorem normalizedOrdinaryReducedGram_restrict_rows [Fintype A] [Fintype B] [Fintype X]
    (rows : B ↪ A) (U : Matrix A X K)
    (supported : ∀ a ∉ Set.range rows, ∀ x, U a x = 0) :
    normalizedOrdinaryReducedGram conjugate (U.submatrix rows id) =
      normalizedOrdinaryReducedGram conjugate U := by
  have gram : ordinaryReducedGram conjugate (U.submatrix rows id) = ordinaryReducedGram conjugate U := by
    ext x y
    let term (a : A) := conjugate (U a x) * U a y
    let image := (Finset.univ : Finset B).map rows
    change (∑ b : B, term (rows b)) = ∑ a : A, term a
    rw [← Finset.sum_map]
    apply Finset.sum_subset (Finset.subset_univ image)
    intro a _ outside
    simp [term,supported a (by simpa [image] using outside) y]
  change ordinaryTraceNormalize (ordinaryReducedGram conjugate (U.submatrix rows id)) = _
  rw [gram]
  rfl

variable [Fintype A] [Fintype X] [Fintype Y]
  (embed : K →+* ℂ) (compatible : ∀ z, embed (conjugate z) = star (embed z))

include compatible in
/-- A zero-extended exact array and its restriction to the selected
retained coordinates have the same trace normalization. -/
theorem supported_normalizedOrdinaryReducedGram
    (coordinates : Y ↪ X) (U : Matrix A X K)
    (supported : ∀ a x, x ∉ Set.range coordinates → U a x = 0) :
    let G := normalizedOrdinaryReducedGram conjugate U
    let V := ((U.map embed)ᵀ).submatrix coordinates id
    (∀ x y, x ∉ Set.range coordinates ∨ y ∉ Set.range coordinates → G x y = 0) ∧
      ordinaryGramRead embed coordinates G = ordinaryTraceNormalize (V * Vᴴ) := by
  let G := normalizedOrdinaryReducedGram conjugate U
  refine ⟨?_,?_⟩
  · intro x y outside
    have zero : ordinaryReducedGram conjugate U x y = 0 := by
      rw [ordinaryReducedGram,Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro a _
      rcases outside with hx | hy
      · simp only [Matrix.transpose_apply,Matrix.map_apply,supported a x hx,map_zero,zero_mul]
      · rw [supported a y hy,mul_zero]
    simp only [normalizedOrdinaryReducedGram,Matrix.smul_apply,zero,smul_zero]
  · let W := (U.map embed)ᵀ
    let H := W * Wᴴ
    let V := W.submatrix coordinates id
    have cutGram : V * Vᴴ = H.submatrix coordinates coordinates := by
      ext x y
      rfl
    have zero (x : X) (outside : x ∉ Set.range coordinates) : H x x = 0 := by
      change (W * Wᴴ) x x = 0
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro a _
      simp only [W,Matrix.transpose_apply,Matrix.map_apply,supported a x outside,map_zero,zero_mul]
    have trace : (V * Vᴴ).trace = H.trace := by
      rw [cutGram]
      unfold Matrix.trace
      let image := (Finset.univ : Finset Y).map coordinates
      have restrict :
          (∑ x ∈ image, Matrix.diag H x) = ∑ x : X, Matrix.diag H x :=
        Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => zero x (by simpa [image] using hx))
      rw [← restrict,Finset.sum_map]
      rfl
    change ((G.map embed)ᵀ).submatrix coordinates coordinates = ordinaryTraceNormalize (V * Vᴴ)
    rw [normalizedOrdinaryReducedGram_map embed conjugate compatible]
    ext x y
    simp only [ordinaryTraceNormalize,Matrix.smul_apply,Matrix.submatrix_apply]
    rw [trace]
    exact congrArg (fun h : Matrix Y Y ℂ => H.trace⁻¹ • h x y) cutGram.symm

end SymPlGH
