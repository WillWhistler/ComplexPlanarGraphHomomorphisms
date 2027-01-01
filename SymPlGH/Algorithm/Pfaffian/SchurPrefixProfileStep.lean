module

public import SymPlGH.Algorithm.Pfaffian.SchurPrefixProfile

/-!
# One successful physical step preserves the original-matrix Schur profile

The profile carries a permutation of the fixed original matrix. After
the adaptive residual swap, the original matrix is regrouped as old
prefix, newly eliminated pair, and remaining tail. The algebraic
adaptive-prefix theorem supplies the enlarged invertible prefix and
the exact new Schur residual.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Matrix

/-- The fixed-original order after swapping the chosen residual pivot
and moving its pair into the eliminated prefix. -/
def PfaffianSchurProfile.nextOrder
    {K : Type*} [Field K]
    {N k m : ℕ}
    {original : Matrix (Fin (2 * N))
      (Fin (2 * N)) K}
    {current : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) K}
    (profile : PfaffianSchurProfile N k (m + 1)
      original current)
    (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
    Sum (PfaffianPrefixIndex (k + 1))
      (Fin (2 * m)) ≃ Fin (2 * N) :=
  (originalSplitEquiv m).trans
    ((Equiv.sumCongr (Equiv.refl _) σ).trans
      profile.order)

/-- The next order of a Schur profile is the old order composed with the residual index map. -/
theorem PfaffianSchurProfile.nextOrder_apply
    {K : Type*} [Field K]
    {N k m : ℕ}
    {original : Matrix (Fin (2 * N))
      (Fin (2 * N)) K}
    {current : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) K}
    (profile : PfaffianSchurProfile N k (m + 1)
      original current)
    (σ : Equiv.Perm (Fin (2 * (m + 1))))
    (index : Sum (PfaffianPrefixIndex (k + 1))
      (Fin (2 * m))) :
    profile.nextOrder σ index =
      profile.order
        (residualIndexMap σ
          (originalSplitIndex m index)) := by
  rw [originalSplitIndex_eq_equiv]
  cases index with
  | inl index =>
      cases index with
      | inl index => rfl
      | inr index => rfl
  | inr index => rfl

/-- The original matrix reordered by the next order of a Schur profile is the split at the next
    pivot of the matrix reordered by the old order, with its residual blocks permuted by `σ`. -/
theorem PfaffianSchurProfile.nextOriginal_eq_split
    {K : Type*} [Field K]
    {N k m : ℕ}
    {original : Matrix (Fin (2 * N))
      (Fin (2 * N)) K}
    {current : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) K}
    (profile : PfaffianSchurProfile N k (m + 1)
      original current)
    (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
    let O := original.submatrix
      profile.order profile.order
    original.submatrix
        (profile.nextOrder σ)
        (profile.nextOrder σ) =
      originalSplitAtNextPivot
        O.toBlocks₁₁
        (O.toBlocks₁₂.submatrix id σ)
        (O.toBlocks₂₁.submatrix σ id)
        (O.toBlocks₂₂.submatrix σ σ) := by
  let O := original.submatrix
    profile.order profile.order
  let A := O.toBlocks₁₁
  let B := O.toBlocks₁₂
  let C := O.toBlocks₂₁
  let D := O.toBlocks₂₂
  have hblocks :
      Matrix.fromBlocks A B C D = O := by
    exact Matrix.fromBlocks_toBlocks O
  have hperm := fromBlocks_submatrix_residual
    A B C D σ σ
  ext i j
  rw [originalSplitAtNextPivot_eq_submatrix]
  change original (profile.nextOrder σ i)
      (profile.nextOrder σ j) =
    (Matrix.fromBlocks A
      (B.submatrix id σ)
      (C.submatrix σ id)
      (D.submatrix σ σ))
        (originalSplitIndex m i)
        (originalSplitIndex m j)
  rw [← hperm, hblocks]
  simp only [Matrix.submatrix_apply,
    profile.nextOrder_apply]
  rfl

/-- A successful adaptive physical pivot preserves the fixed-original
Schur profile and extends the eliminated index type by one pair. -/
noncomputable def PfaffianSchurProfile.step
    {K : Type*} [Field K] [CharZero K]
    {N k m : ℕ}
    {original : Matrix (Fin (2 * N))
      (Fin (2 * N)) K}
    {current : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) K}
    (profile : PfaffianSchurProfile N k (m + 1)
      original current)
    (hskew : ∀ i j, current j i = -current i j)
    (pivot : Fin (2 * (m + 1)))
    (hpivot0 : pivot ≠ 0)
    (hpivotNZ : current 0 pivot ≠ 0) :
    let σ := Equiv.swap
      (1 : Fin (2 * (m + 1))) pivot
    let swapped := relabel current σ
    let next : Matrix (Fin (2 * m))
      (Fin (2 * m)) K :=
      fun i j => pivotClear swapped
        (tailIndex m i) (tailIndex m j)
    PfaffianSchurProfile N (k + 1) m
      original next := by
  let O := original.submatrix
    profile.order profile.order
  let A := O.toBlocks₁₁
  let B := O.toBlocks₁₂
  let C := O.toBlocks₂₁
  let D := O.toBlocks₂₂
  letI : Invertible A :=
    profile.prefixInvertible
  have hcurrent :
      current = D - C * ⅟A * B :=
    profile.current_eq
  let σ := Equiv.swap
    (1 : Fin (2 * (m + 1))) pivot
  let swapped := relabel current σ
  let next : Matrix (Fin (2 * m))
      (Fin (2 * m)) K :=
    fun i j => pivotClear swapped
      (tailIndex m i) (tailIndex m j)
  let nextO := original.submatrix
    (profile.nextOrder σ)
    (profile.nextOrder σ)
  let splitO := originalSplitAtNextPivot A
    (B.submatrix id σ)
    (C.submatrix σ id)
    (D.submatrix σ σ)
  have hnextO : nextO = splitO :=
    profile.nextOriginal_eq_split σ
  have hskewSchur :
      ∀ i j,
        (D - C * ⅟A * B) j i =
          -(D - C * ⅟A * B) i j := by
    rw [← hcurrent]
    exact hskew
  have hpivotSchur :
      (D - C * ⅟A * B) 0 pivot ≠ 0 := by
    rw [← hcurrent]
    exact hpivotNZ
  let hAux :=
    pivotClear_of_adaptive_schur_eq_extendedPrefixSchur
      A B C D hskewSchur pivot hpivot0
        hpivotSchur
  let hInv := Classical.choose hAux
  have hEq := Classical.choose_spec hAux
  have hnextInvertible :
      Invertible nextO.toBlocks₁₁ := by
    rw [hnextO]
    exact hInv
  refine ⟨profile.nextOrder σ,
    hnextInvertible, ?_⟩
  letI : Invertible nextO.toBlocks₁₁ :=
    hnextInvertible
  change next = nextO.toBlocks₂₂ -
    nextO.toBlocks₂₁ * ⅟nextO.toBlocks₁₁ *
      nextO.toBlocks₁₂
  rw [Matrix.invOf_eq_nonsing_inv,
    hnextO]
  have hEq0 := hEq
  simp only [Matrix.invOf_eq_nonsing_inv] at hEq0
  have hcurrent0 := hcurrent
  rw [Matrix.invOf_eq_nonsing_inv] at hcurrent0
  rw [← hcurrent0] at hEq0
  change (fun i j : Fin (2 * m) =>
      pivotClear (relabel current
        (Equiv.swap 1 pivot))
        (tailIndex m i) (tailIndex m j)) =
    splitO.toBlocks₂₂ -
      splitO.toBlocks₂₁ *
        splitO.toBlocks₁₁⁻¹ *
          splitO.toBlocks₁₂
  exact hEq0

end SymPlGH.Algorithm.Pfaffian
