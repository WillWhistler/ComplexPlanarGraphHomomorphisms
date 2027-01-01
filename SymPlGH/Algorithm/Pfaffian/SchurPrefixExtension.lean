module

public import SymPlGH.Algorithm.Pfaffian.SecondPivotOriginalMinors

/-!
# Extending an invertible Pfaffian Schur prefix

After a successful pivot in the current skew residual, the original
prefix enlarged by the pivot pair is invertible. The physical clear is
the Schur residual of that enlarged prefix in the regrouped original
matrix. This is the algebraic preservation step for an iterated-prefix
invariant; arbitrary physical pivot swaps are handled by the residual
reindexing theorem before this step.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Matrix

/-- A second pivot clearing is the Schur complement for the combined pivot block. -/
theorem secondPivotClear_eq_combinedSchur
    {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [CharZero K] {m : ℕ}
    (A : Matrix ι ι K) [Invertible A]
    (B : Matrix ι (Fin 2) K)
    (C : Matrix ι (Fin (2 * m)) K)
    (D : Matrix (Fin 2) ι K)
    (E : Matrix (Fin 2) (Fin 2) K)
    (F : Matrix (Fin 2) (Fin (2 * m)) K)
    (G : Matrix (Fin (2 * m)) ι K)
    (H : Matrix (Fin (2 * m)) (Fin 2) K)
    (J : Matrix (Fin (2 * m))
      (Fin (2 * m)) K)
    (S : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) K)
    (hS : ∀ i j, S j i = -S i j)
    (hpivot : S 0 1 ≠ 0)
    (hpair :
      (show Matrix (Fin 2) (Fin 2) K from
        fun i j => S (pivotPairIndex m i)
          (pivotPairIndex m j)) =
        E - D * ⅟A * B)
    (htop :
      (show Matrix (Fin 2) (Fin (2 * m)) K from
        fun i j => S (pivotPairIndex m i)
          (tailIndex m j)) =
        F - D * ⅟A * C)
    (hleft :
      (show Matrix (Fin (2 * m)) (Fin 2) K from
        fun i j => S (tailIndex m i)
          (pivotPairIndex m j)) =
        H - G * ⅟A * B)
    (htail :
      (show Matrix (Fin (2 * m))
        (Fin (2 * m)) K from
        fun i j => S (tailIndex m i)
          (tailIndex m j)) =
        J - G * ⅟A * C) :
    ∃ hInv : Invertible
        (Matrix.fromBlocks A B D E),
      letI : Invertible
        (Matrix.fromBlocks A B D E) := hInv
      (fun i j : Fin (2 * m) =>
        pivotClear S (tailIndex m i)
          (tailIndex m j)) =
        J - (Matrix.fromCols G H) *
          ⅟(Matrix.fromBlocks A B D E) *
            (Matrix.fromRows C F) := by
  let pair : Matrix (Fin 2) (Fin 2) K :=
    fun i j => S (pivotPairIndex m i)
      (pivotPairIndex m j)
  let top : Matrix (Fin 2) (Fin (2 * m)) K :=
    fun i j => S (pivotPairIndex m i)
      (tailIndex m j)
  let left : Matrix (Fin (2 * m)) (Fin 2) K :=
    fun i j => S (tailIndex m i)
      (pivotPairIndex m j)
  let tail : Matrix (Fin (2 * m))
      (Fin (2 * m)) K :=
    fun i j => S (tailIndex m i)
      (tailIndex m j)
  change pair = E - D * ⅟A * B at hpair
  change top = F - D * ⅟A * C at htop
  change left = H - G * ⅟A * B at hleft
  change tail = J - G * ⅟A * C at htail
  letI : Invertible pair :=
    skewPivotPairInvertible S hS hpivot
  letI : Invertible (E - D * ⅟A * B) :=
    hpair ▸ (skewPivotPairInvertible S hS hpivot)
  let hCombined : Invertible
      (Matrix.fromBlocks A B D E) :=
    Matrix.fromBlocks₁₁Invertible A B D E
  refine ⟨hCombined, ?_⟩
  letI : Invertible
      (Matrix.fromBlocks A B D E) := hCombined
  have hinverse : ⅟pair =
      ⅟(E - D * ⅟A * B) := by
    rw [Matrix.invOf_eq_nonsing_inv,
      Matrix.invOf_eq_nonsing_inv, hpair]
  have hclear :=
    pivotClear_tail_eq_schurComplement S hS hpivot
  change (fun i j : Fin (2 * m) =>
      pivotClear S (tailIndex m i)
        (tailIndex m j)) = _
  rw [hclear]
  change tail - left * ⅟pair * top = _
  rw [htail, hleft, htop, hinverse]
  exact schurComplement_twoStage
    A B C D E F G H J

/-- The invariant-preservation form: regroup the *original* block
matrix around the next pair. The successful current pivot extends the
invertible prefix, and the new physical residual is precisely its
Schur complement. -/
theorem pivotClear_of_schur_eq_extendedPrefixSchur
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
    (hpivot : (D - C * ⅟A * B) 0 1 ≠ 0) :
    let S := D - C * ⅟A * B
    let original := originalSplitAtNextPivot A B C D
    let newA := original.toBlocks₁₁
    ∃ hInv : Invertible newA,
      letI : Invertible newA := hInv
      (fun i j : Fin (2 * m) =>
        pivotClear S (tailIndex m i)
          (tailIndex m j)) =
        original.toBlocks₂₂ -
          original.toBlocks₂₁ *
            ⅟newA *
              original.toBlocks₁₂ := by
  let S := D - C * ⅟A * B
  have hpair := schurComplement_submatrix_residual
    A B C D (pivotPairIndex m) (pivotPairIndex m)
  have htop := schurComplement_submatrix_residual
    A B C D (pivotPairIndex m) (tailIndex m)
  have hleft := schurComplement_submatrix_residual
    A B C D (tailIndex m) (pivotPairIndex m)
  have htail := schurComplement_submatrix_residual
    A B C D (tailIndex m) (tailIndex m)
  have h := secondPivotClear_eq_combinedSchur
    A
    (B.submatrix id (pivotPairIndex m))
    (B.submatrix id (tailIndex m))
    (C.submatrix (pivotPairIndex m) id)
    (D.submatrix (pivotPairIndex m)
      (pivotPairIndex m))
    (D.submatrix (pivotPairIndex m)
      (tailIndex m))
    (C.submatrix (tailIndex m) id)
    (D.submatrix (tailIndex m)
      (pivotPairIndex m))
    (D.submatrix (tailIndex m)
      (tailIndex m))
    S hS hpivot hpair htop hleft htail
  simpa only [S, originalSplitAtNextPivot,
    Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁,
    Matrix.toBlocks_fromBlocks₂₂] using h

end SymPlGH.Algorithm.Pfaffian
