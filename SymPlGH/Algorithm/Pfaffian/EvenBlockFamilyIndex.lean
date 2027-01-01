module

public import SymPlGH.Algorithm.Pfaffian.EvenBlockFamilyProduct

/-!
# Indices of a finite ordered family of even Pfaffian blocks

The product theorem for `evenBlockFamilyMatrix` uses a numeric Fin
index. Its canonical order is the recursive sum of each block's own
numeric indices. We expose this index type and exact equivalence, so
dependent block matrices can later be compared entry by entry with
the Pfaffian product theorem.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical

variable {K : Type} [Field K]

/-- The disjoint union of the index sets of a list of even skew blocks. -/
def EvenBlockFamilyIndex : List (EvenSkewBlock K) → Type
  | [] => Empty
  | block :: rest =>
      Fin (2 * block.pairs) ⊕ EvenBlockFamilyIndex rest

/-- Numeric positions in the assembled matrix are precisely the
recursive ordered sum of the individual block positions. -/
noncomputable def evenBlockFamilyIndexEquiv :
    (blocks : List (EvenSkewBlock K)) →
      Fin (2 * evenBlockFamilyPairs blocks) ≃
        EvenBlockFamilyIndex blocks
  | [] => finZeroEquiv
  | block :: rest =>
      (finCongr (by simp only [evenBlockFamilyPairs]; omega :
        2 * evenBlockFamilyPairs (block :: rest) =
          2 * block.pairs +
            2 * evenBlockFamilyPairs rest)).trans
        (finSumFinEquiv.symm.trans
          (Equiv.sumCongr (Equiv.refl _)
            (evenBlockFamilyIndexEquiv rest)))

/-- The same ordered direct-sum matrix, now on the recursive block
index type. -/
noncomputable def evenBlockFamilyIndexedMatrix :
    (blocks : List (EvenSkewBlock K)) →
      Matrix (EvenBlockFamilyIndex blocks)
        (EvenBlockFamilyIndex blocks) K
  | [] => fun i _ => i.elim
  | block :: rest =>
      Matrix.fromBlocks block.matrix 0 0
        (evenBlockFamilyIndexedMatrix rest)

/-- Reindexing the numeric ordered family by its explicit recursive
block positions gives exactly the indexed block matrix. -/
theorem evenBlockFamilyMatrix_eq_indexed
    (blocks : List (EvenSkewBlock K)) :
    evenBlockFamilyMatrix blocks =
      fun i j =>
        evenBlockFamilyIndexedMatrix blocks
          (evenBlockFamilyIndexEquiv blocks i)
          (evenBlockFamilyIndexEquiv blocks j) := by
  induction blocks with
  | nil =>
      funext i
      exact i.elim0
  | cons block rest ih =>
      funext i j
      let hsize :
          2 * evenBlockFamilyPairs (block :: rest) =
            2 * block.pairs +
              2 * evenBlockFamilyPairs rest := by
        simp only [evenBlockFamilyPairs]
        omega
      let split :
          Fin (2 * evenBlockFamilyPairs (block :: rest)) ≃
            Fin (2 * block.pairs) ⊕
              Fin (2 * evenBlockFamilyPairs rest) :=
        (finCongr hsize).trans finSumFinEquiv.symm
      have hleft :
          evenBlockFamilyMatrix (block :: rest) i j =
            (Matrix.fromBlocks block.matrix 0 0
              (evenBlockFamilyMatrix rest))
              (split i) (split j) := rfl
      have hright :
          evenBlockFamilyIndexedMatrix (block :: rest)
              (evenBlockFamilyIndexEquiv (block :: rest) i)
              (evenBlockFamilyIndexEquiv (block :: rest) j) =
            (Matrix.fromBlocks block.matrix 0 0
              (evenBlockFamilyIndexedMatrix rest))
              ((Equiv.sumCongr (Equiv.refl _)
                (evenBlockFamilyIndexEquiv rest)) (split i))
              ((Equiv.sumCongr (Equiv.refl _)
                (evenBlockFamilyIndexEquiv rest)) (split j)) := rfl
      rw [hleft, hright]
      cases hsi : split i with
      | inl a =>
          cases hsj : split j with
          | inl b => simp [Matrix.fromBlocks]
          | inr b => simp [Matrix.fromBlocks]
      | inr a =>
          cases hsj : split j with
          | inl b => simp [Matrix.fromBlocks]
          | inr b => simp [Matrix.fromBlocks, ih]

/-- The finite ordered Pfaffian product, expressed on the exact
recursive block index that records each local matrix position. -/
theorem pfaffian_evenBlockFamilyIndexedMatrix
    [CharZero K]
    (blocks : List (EvenSkewBlock K)) :
    pfaffian (fun i j : Fin (2 * evenBlockFamilyPairs blocks) =>
      evenBlockFamilyIndexedMatrix blocks
        (evenBlockFamilyIndexEquiv blocks i)
        (evenBlockFamilyIndexEquiv blocks j)) =
      (blocks.map fun block => pfaffian block.matrix).prod := by
  rw [← evenBlockFamilyMatrix_eq_indexed]
  exact pfaffian_evenBlockFamilyMatrix blocks

end SymPlGH.Algorithm.Pfaffian
