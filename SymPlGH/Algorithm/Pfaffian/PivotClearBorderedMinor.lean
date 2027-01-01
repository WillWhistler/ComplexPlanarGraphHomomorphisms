module

public import SymPlGH.Algorithm.Pfaffian.PivotClearClosedForm

/-!
# One skew Schur entry as a bordered matrix minor

After a nonzero two-vertex pivot, the skew Schur entry at tail indices
`i,j` is the determinant of the three-by-three minor with rows
`0,1,i` and columns `0,1,j`, divided by the determinant of the pivot
block, namely the square of its off-diagonal entry. This is the concrete
one-step form of the minor quotient needed for a global intermediate
bit-size invariant.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

/-- The first two pivot indices followed by one tail index. -/
def pivotBorderIndex (m : ℕ) (i : Fin (2 * m))
    (slot : Fin 3) : Fin (2 * (m + 1)) :=
  if slot = 0 then 0
  else if slot = 1 then 1
  else tailIndex m i

/-- The bordered index map sends `0` to `0`. -/
@[simp] theorem pivotBorderIndex_zero
    (m : ℕ) (i : Fin (2 * m)) :
    pivotBorderIndex m i 0 = 0 := by
  simp [pivotBorderIndex]

/-- The bordered index map sends `1` to `1`. -/
@[simp] theorem pivotBorderIndex_one
    (m : ℕ) (i : Fin (2 * m)) :
    pivotBorderIndex m i 1 = 1 := by
  simp [pivotBorderIndex]

/-- The bordered index map sends `2` to the tail index `i`. -/
@[simp] theorem pivotBorderIndex_two
    (m : ℕ) (i : Fin (2 * m)) :
    pivotBorderIndex m i 2 = tailIndex m i := by
  simp [pivotBorderIndex]

/-- The two leading pivot indices as a selector. -/
def pivotPairIndex (m : ℕ)
    (slot : Fin 2) : Fin (2 * (m + 1)) :=
  if slot = 0 then 0 else 1

/-- The pivot pair index map sends `0` to `0`. -/
@[simp] theorem pivotPairIndex_zero (m : ℕ) :
    pivotPairIndex m 0 = 0 := by
  simp [pivotPairIndex]

/-- The pivot pair index map sends `1` to `1`. -/
@[simp] theorem pivotPairIndex_one (m : ℕ) :
    pivotPairIndex m 1 = 1 := by
  simp [pivotPairIndex]

/-- The denominator is itself the selected leading two-by-two minor. -/
theorem skewPivotPair_det
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j) :
    (show Matrix (Fin 2) (Fin 2) K from
      fun i j => M (pivotPairIndex m i)
        (pivotPairIndex m j)).det =
      (M 0 1) ^ 2 := by
  rw [Matrix.det_fin_two]
  have h00 : M 0 0 = 0 := skew_diagonal_zero M hM 0
  have h10 : M 1 0 = -M 0 1 := hM 0 1
  simp only [pivotPairIndex_zero, pivotPairIndex_one,
    h00, h10, zero_mul, zero_sub]
  ring

end SymPlGH.Algorithm.Pfaffian
