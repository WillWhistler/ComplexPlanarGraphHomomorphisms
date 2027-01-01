module

public import SymPlGH.Algorithm.Pfaffian.PivotClearBorderedMinor
public import SymPlGH.Algorithm.Pfaffian.SchurComplementReindex

/-!
# A nonzero skew pivot is an invertible block

Each successful Pfaffian pivot eliminates a two-by-two principal block.
Its determinant is the square of the pivot entry, so nonzero pivot scans
provide the invertibility assumption needed by Schur composition.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Matrix

/-- Invertibility of an abstract skew two-by-two block with nonzero
off-diagonal entry. -/
@[instance_reducible]
noncomputable def skewTwoInvertible
    {K : Type*} [Field K] [CharZero K]
    (S : Matrix (Fin 2) (Fin 2) K)
    (hS : ∀ i j, S j i = -S i j)
    (hpivot : S 0 1 ≠ 0) : Invertible S := by
  apply Matrix.invertibleOfIsUnitDet
  have h00 : S 0 0 = 0 := skew_diagonal_zero S hS 0
  have h11 : S 1 1 = 0 := skew_diagonal_zero S hS 1
  have h10 : S 1 0 = -S 0 1 := hS 0 1
  have hdet : S.det = (S 0 1) ^ 2 := by
    rw [Matrix.det_fin_two]
    rw [h00, h11, h10]
    ring
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr
    (pow_ne_zero 2 hpivot)

/-- Extending an invertible prefix by a successful skew pivot gives an
invertible combined prefix. This is the inductive invertibility step
used by repeated Schur elimination. -/
@[instance_reducible]
noncomputable def extendedSkewPrefixInvertible
    {ι K : Type*}
    [Fintype ι] [DecidableEq ι]
    [Field K] [CharZero K]
    (A : Matrix ι ι K) [Invertible A]
    (B : Matrix ι (Fin 2) K)
    (C : Matrix (Fin 2) ι K)
    (E : Matrix (Fin 2) (Fin 2) K)
    (hS : ∀ i j,
      (E - C * ⅟A * B) j i =
        -(E - C * ⅟A * B) i j)
    (hpivot : (E - C * ⅟A * B) 0 1 ≠ 0) :
    Invertible (Matrix.fromBlocks A B C E) := by
  letI : Invertible (E - C * ⅟A * B) :=
    skewTwoInvertible _ hS hpivot
  exact Matrix.fromBlocks₁₁Invertible A B C E

/-- The selected first pivot pair is invertible whenever the skew
off-diagonal pivot entry is nonzero. -/
@[instance_reducible]
noncomputable def skewPivotPairInvertible
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (hpivot : M 0 1 ≠ 0) :
    Invertible
      (show Matrix (Fin 2) (Fin 2) K from
        fun i j => M (pivotPairIndex m i)
          (pivotPairIndex m j)) := by
  apply Matrix.invertibleOfIsUnitDet
  rw [skewPivotPair_det M hM]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hpivot)

end SymPlGH.Algorithm.Pfaffian
