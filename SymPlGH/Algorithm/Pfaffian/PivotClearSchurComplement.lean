module

public import SymPlGH.Algorithm.Pfaffian.PivotPairInvertible

/-!
# Pfaffian pivot clearing is a two-by-two Schur complement

This identifies the concrete row/column clear used by finite Pfaffian
elimination with the block Schur complement used in the original-minor
size argument. The nonzero skew pivot supplies the inverse block.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Matrix

/-- The pivot pair block of a skew matrix is the `2 × 2` skew matrix with entry `M 0 1`. -/
theorem pivotPairBlock_eq_skewPair
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j) :
    (show Matrix (Fin 2) (Fin 2) K from
      fun i j => M (pivotPairIndex m i)
        (pivotPairIndex m j)) =
      !![0, M 0 1; -M 0 1, 0] := by
  have h00 : M 0 0 = 0 := skew_diagonal_zero M hM 0
  have h11 : M 1 1 = 0 := skew_diagonal_zero M hM 1
  have h10 : M 1 0 = -M 0 1 := hM 0 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pivotPairIndex, h00, h11, h10]

/-- After clearing a pivot, the tail block is the Schur complement of the pivot block. -/
theorem pivotClear_tail_eq_schurComplement
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (hpivot : M 0 1 ≠ 0) :
    let A : Matrix (Fin 2) (Fin 2) K :=
      fun i j => M (pivotPairIndex m i)
        (pivotPairIndex m j)
    let B : Matrix (Fin 2) (Fin (2 * m)) K :=
      fun i j => M (pivotPairIndex m i)
        (tailIndex m j)
    let C : Matrix (Fin (2 * m)) (Fin 2) K :=
      fun i j => M (tailIndex m i)
        (pivotPairIndex m j)
    let D : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
      fun i j => M (tailIndex m i)
        (tailIndex m j)
    letI : Invertible A :=
      skewPivotPairInvertible M hM hpivot
    (fun i j : Fin (2 * m) =>
      pivotClear M (tailIndex m i) (tailIndex m j)) =
        D - C * ⅟A * B := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) K :=
    fun i j => M (pivotPairIndex m i)
      (pivotPairIndex m j)
  let B : Matrix (Fin 2) (Fin (2 * m)) K :=
    fun i j => M (pivotPairIndex m i)
      (tailIndex m j)
  let C : Matrix (Fin (2 * m)) (Fin 2) K :=
    fun i j => M (tailIndex m i)
      (pivotPairIndex m j)
  let D : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
    fun i j => M (tailIndex m i)
      (tailIndex m j)
  letI : Invertible A :=
    skewPivotPairInvertible M hM hpivot
  have hA : A = !![0, M 0 1; -M 0 1, 0] :=
    pivotPairBlock_eq_skewPair M hM
  have hInv : ⅟A =
      !![0, -((M 0 1)⁻¹); (M 0 1)⁻¹, 0] := by
    apply invOf_eq_right_inv
    rw [hA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hpivot]
  ext i j
  rw [pivotClear_tail_entry_eq M hM i j]
  change _ = D i j - (C * ⅟A * B) i j
  rw [hInv]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [B, C, D, pivotPairIndex]
  rw [hM 0 (tailIndex m i),
    hM 1 (tailIndex m i)]
  field_simp
  ring

end SymPlGH.Algorithm.Pfaffian
