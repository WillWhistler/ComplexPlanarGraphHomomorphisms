module

public import SymPlGH.Algorithm.Pfaffian.SchurPrefixExtension

/-!
# Extending a Schur prefix after an adaptive pivot swap

The physical Pfaffian scan may choose any nonzero first-row entry.
Swapping that residual index with `1`, while applying the same residual
reindexing to the original matrix, puts the state in the exact form of
the prefix-extension theorem. This lemma packages the algebraic step
used by an adaptive-prefix induction.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Matrix

/-- After swapping the pivot index with `1` in the skew residual Schur complement and in the
    original blocks, the enlarged leading block is invertible and the pivot-cleared residual equals
    the Schur complement of that block. -/
theorem pivotClear_of_adaptive_schur_eq_extendedPrefixSchur
    {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [CharZero K] {m : ℕ}
    (A : Matrix ι ι K) [Invertible A]
    (B : Matrix ι (Fin (2 * (m + 1))) K)
    (C : Matrix (Fin (2 * (m + 1))) ι K)
    (D : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) K)
    (hS : ∀ i j,
      (D - C * ⅟A * B) j i =
        -(D - C * ⅟A * B) i j)
    (pivot : Fin (2 * (m + 1)))
    (hpivot0 : pivot ≠ 0)
    (hpivotNZ :
      (D - C * ⅟A * B) 0 pivot ≠ 0) :
    let S := D - C * ⅟A * B
    let σ := Equiv.swap
      (1 : Fin (2 * (m + 1))) pivot
    let swapped := relabel S σ
    let original := originalSplitAtNextPivot A
      (B.submatrix id σ)
      (C.submatrix σ id)
      (D.submatrix σ σ)
    let newA := original.toBlocks₁₁
    ∃ hInv : Invertible newA,
      letI : Invertible newA := hInv
      (fun i j : Fin (2 * m) =>
        pivotClear swapped (tailIndex m i)
          (tailIndex m j)) =
        original.toBlocks₂₂ -
          original.toBlocks₂₁ *
            ⅟newA *
              original.toBlocks₁₂ := by
  let S := D - C * ⅟A * B
  let σ := Equiv.swap
    (1 : Fin (2 * (m + 1))) pivot
  let swapped := relabel S σ
  have hσzero : σ 0 = 0 := by
    change Equiv.swap
      (1 : Fin (2 * (m + 1))) pivot 0 = 0
    exact Equiv.swap_apply_of_ne_of_ne
      (by simp) hpivot0.symm
  have hσone : σ 1 = pivot := by simp [σ]
  have hswap :
      swapped =
        D.submatrix σ σ -
          C.submatrix σ id *
            ⅟A *
              B.submatrix id σ := by
    ext i j
    have h := congrArg
      (fun M : Matrix (Fin (2 * (m + 1)))
        (Fin (2 * (m + 1))) K => M i j)
      (schurComplement_relabel_residual A B C D σ)
    simpa [swapped, relabel, S,
      Matrix.submatrix_apply] using h
  have hskewSwapped : ∀ i j,
      swapped j i = -swapped i j :=
    relabel_skew S hS σ
  have hpivotSwapped : swapped 0 1 ≠ 0 := by
    simpa only [swapped, relabel, hσzero,
      hσone] using hpivotNZ
  have hskewCurrent :
      ∀ i j,
        (D.submatrix σ σ -
          C.submatrix σ id * ⅟A *
            B.submatrix id σ) j i =
          -(D.submatrix σ σ -
            C.submatrix σ id * ⅟A *
              B.submatrix id σ) i j := by
    simpa only [hswap] using hskewSwapped
  have hpivotCurrent :
      (D.submatrix σ σ -
        C.submatrix σ id * ⅟A *
          B.submatrix id σ) 0 1 ≠ 0 := by
    simpa only [hswap] using hpivotSwapped
  have h := pivotClear_of_schur_eq_extendedPrefixSchur
    A (B.submatrix id σ)
    (C.submatrix σ id)
    (D.submatrix σ σ)
    hskewCurrent hpivotCurrent
  simpa only [S, σ, swapped, hswap] using h

end SymPlGH.Algorithm.Pfaffian
