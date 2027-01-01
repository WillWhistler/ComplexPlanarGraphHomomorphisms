module

public import SymPlGH.Algorithm.Pfaffian.BlockDiagonalProduct

/-!
# Pfaffian product for a finite ordered family of even skew blocks

The two-block Pfaffian product law extends to any finite list of
even skew matrices, including empty and zero-size blocks. The list
order is retained in the assembled matrix; this avoids concealing
the sign of a later permutation from physical to vertex-major order.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical

/-- A skew-symmetric square block of even size `2 * pairs` over a field. -/
structure EvenSkewBlock (K : Type) [Field K] where
  pairs : ℕ
  matrix : Matrix (Fin (2 * pairs)) (Fin (2 * pairs)) K
  skew : ∀ i j, matrix j i = -matrix i j

/-- The total number of index pairs of a list of even skew blocks. -/
def evenBlockFamilyPairs {K : Type} [Field K] :
    List (EvenSkewBlock K) → ℕ
  | [] => 0
  | block :: rest => evenBlockFamilyPairs rest + block.pairs

/-- The block-diagonal matrix of a list of even skew blocks. -/
noncomputable def evenBlockFamilyMatrix
    {K : Type} [Field K] :
    (blocks : List (EvenSkewBlock K)) →
      Matrix (Fin (2 * evenBlockFamilyPairs blocks))
        (Fin (2 * evenBlockFamilyPairs blocks)) K
  | [] => 0
  | block :: rest =>
      evenBlockSum block.matrix (evenBlockFamilyMatrix rest)

/-- The block matrix of a family of even skew blocks is skew. -/
theorem evenBlockFamilyMatrix_skew
    {K : Type} [Field K]
    (blocks : List (EvenSkewBlock K))
    (i j : Fin (2 * evenBlockFamilyPairs blocks)) :
    evenBlockFamilyMatrix blocks j i =
      -evenBlockFamilyMatrix blocks i j := by
  induction blocks with
  | nil => exact i.elim0
  | cons block rest ih =>
      exact evenBlockSum_skew block.matrix
        (evenBlockFamilyMatrix rest) block.skew ih i j

/-- Ordered direct sums of even skew blocks have Pfaffian equal to
the product of their individual Pfaffians. -/
theorem pfaffian_evenBlockFamilyMatrix
    {K : Type} [Field K] [CharZero K]
    (blocks : List (EvenSkewBlock K)) :
    pfaffian (evenBlockFamilyMatrix blocks) =
      (blocks.map fun block => pfaffian block.matrix).prod := by
  induction blocks with
  | nil =>
      change pfaffian (0 : Matrix (Fin 0) (Fin 0) K) = 1
      exact pfaffian_fin_zero _
  | cons block rest ih =>
      change pfaffian (evenBlockSum block.matrix
        (evenBlockFamilyMatrix rest)) = _
      rw [pfaffian_evenBlockSum block.pairs
        (evenBlockFamilyPairs rest) block.matrix
        (evenBlockFamilyMatrix rest)
        block.skew (evenBlockFamilyMatrix_skew rest)]
      simp [ih]

end SymPlGH.Algorithm.Pfaffian
