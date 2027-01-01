module

public import SymPlGH.Algorithm.Pfaffian.PivotClearSchurComplement

/-!
# A later physical pivot as minors of the original block matrix

Suppose the current skew matrix is already the Schur residual of an
invertible original prefix. If its four blocks around the next pivot
are the corresponding first-stage Schur blocks, then the next physical
clear is a determinant quotient from the original three-block matrix.
The hypotheses expose exactly what a global adaptive-prefix invariant
must carry across changes of physical index order.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Matrix

/-- The original matrix regrouped as (old prefix, next pivot pair,
remaining tail). Its entries are all selected from the original
two-block matrix. -/
def originalSplitAtNextPivot
    {ι K : Type*} {m : ℕ}
    (A : Matrix ι ι K)
    (B : Matrix ι (Fin (2 * (m + 1))) K)
    (C : Matrix (Fin (2 * (m + 1))) ι K)
    (D : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) K) :
    Matrix (Sum (Sum ι (Fin 2)) (Fin (2 * m)))
      (Sum (Sum ι (Fin 2)) (Fin (2 * m))) K :=
  Matrix.fromBlocks
    (Matrix.fromBlocks A
      (B.submatrix id (pivotPairIndex m))
      (C.submatrix (pivotPairIndex m) id)
      (D.submatrix (pivotPairIndex m)
        (pivotPairIndex m)))
    (Matrix.fromRows
      (B.submatrix id (tailIndex m))
      (D.submatrix (pivotPairIndex m)
        (tailIndex m)))
    (Matrix.fromCols
      (C.submatrix (tailIndex m) id)
      (D.submatrix (tailIndex m)
        (pivotPairIndex m)))
    (D.submatrix (tailIndex m) (tailIndex m))

/-- Flatten the regrouped three-block index back into the original
old-prefix/residual index set. -/
def originalSplitIndex {ι : Type*} (m : ℕ) :
    Sum (Sum ι (Fin 2)) (Fin (2 * m)) →
      Sum ι (Fin (2 * (m + 1)))
  | Sum.inl (Sum.inl i) => Sum.inl i
  | Sum.inl (Sum.inr i) =>
      Sum.inr (pivotPairIndex m i)
  | Sum.inr i => Sum.inr (tailIndex m i)

/-- The regrouping of an old prefix, next pivot pair, and tail is an
equivalence of index types. -/
def originalSplitEquiv {ι : Type*} (m : ℕ) :
    Sum (Sum ι (Fin 2)) (Fin (2 * m)) ≃
      Sum ι (Fin (2 * (m + 1))) :=
  (Equiv.sumAssoc ι (Fin 2) (Fin (2 * m))).trans
    (Equiv.sumCongr (Equiv.refl ι)
      (finSumFinEquiv.trans
        (finCongr (by omega :
          2 + 2 * m = 2 * (m + 1)))))

/-- The original split index map is the underlying function of the equivalence
    `originalSplitEquiv`. -/
theorem originalSplitIndex_eq_equiv
    {ι : Type*} (m : ℕ) :
    originalSplitIndex (ι := ι) m =
      originalSplitEquiv m := by
  funext index
  cases index with
  | inl index =>
      cases index with
      | inl index =>
          rfl
      | inr index =>
          apply congrArg Sum.inr
          apply Fin.ext
          fin_cases index <;>
            simp [pivotPairIndex,
              finSumFinEquiv];
            exact Nat.mod_eq_of_lt (by omega)
  | inr index =>
      apply congrArg Sum.inr
      apply Fin.ext
      simp [tailIndex,
        finSumFinEquiv]

/-- The regrouped matrix is literally an indexed submatrix of the
original two-block matrix. Thus its bordered determinants are selected
minors of that original matrix. -/
theorem originalSplitAtNextPivot_eq_submatrix
    {ι K : Type*} {m : ℕ}
    (A : Matrix ι ι K)
    (B : Matrix ι (Fin (2 * (m + 1))) K)
    (C : Matrix (Fin (2 * (m + 1))) ι K)
    (D : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) K) :
    originalSplitAtNextPivot A B C D =
      (Matrix.fromBlocks A B C D).submatrix
        (originalSplitIndex m)
        (originalSplitIndex m) := by
  ext i j
  cases i with
  | inl i =>
      cases i with
      | inl i =>
          cases j with
          | inl j =>
              cases j <;>
                simp [originalSplitAtNextPivot,
                  originalSplitIndex, Matrix.fromBlocks]
          | inr j =>
              simp [originalSplitAtNextPivot,
                originalSplitIndex, Matrix.fromBlocks]
      | inr i =>
          cases j with
          | inl j =>
              cases j <;>
                simp [originalSplitAtNextPivot,
                  originalSplitIndex, Matrix.fromBlocks]
          | inr j =>
              simp [originalSplitAtNextPivot,
                originalSplitIndex, Matrix.fromBlocks]
  | inr i =>
      cases j with
      | inl j =>
          cases j <;>
            simp [originalSplitAtNextPivot,
              originalSplitIndex, Matrix.fromBlocks]
      | inr j =>
          simp [originalSplitAtNextPivot,
            originalSplitIndex, Matrix.fromBlocks]

end SymPlGH.Algorithm.Pfaffian
