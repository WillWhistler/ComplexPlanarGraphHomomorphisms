module

public import SymPlGH.Algorithm.Pfaffian.IndexedGrassmannPlucker

/-!
# Alternation of indexed Pfaffians

Permutation signs, insertion signs, and vanishing under repeated indices
for skew matrices indexed by arbitrary ordered vectors.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian
noncomputable section

/-- Reordering indexed rows changes the Pfaffian by the permutation sign. -/
theorem pfaffianIndexed_reindex
    {V K : Type} [Field K] {n : ℕ}
    (A : V → V → K) (index : Fin n → V)
    (τ : Equiv.Perm (Fin n)) :
    pfaffianIndexed A (fun i => index (τ i)) =
      ((Equiv.Perm.sign τ : ℤ) : K) * pfaffianIndexed A index := by
  exact reindex (fun i j => A (index i) (index j)) τ

/-- Prepending a row and inserting it at position `p` differ by the
sign of the finite cycle from the front to `p`. -/
theorem pfaffianIndexed_prepend_eq_insertNth
    {V K : Type} [Field K] {m : ℕ}
    (A : V → V → K)
    (p : Fin (2 * m + 1 + 1))
    (head : V) (tail : Fin (2 * m + 1) → V) :
    pfaffianIndexed A (prependIndex head tail) =
      (-1 : K) ^ p.val *
        pfaffianIndexed A (p.insertNth head tail) := by
  have hfunc :
      (fun i : Fin (2 * m + 1 + 1) =>
        (p.insertNth head tail : Fin (2 * m + 1 + 1) → V)
          (p.cycleRange.symm i)) =
      (prependIndex head tail : Fin (2 * m + 1 + 1) → V) := by
    change (p.insertNth head tail ∘ p.cycleRange.symm : _ → V) =
      Fin.cons head tail
    exact Fin.insertNth_comp_cycleRange_symm p head tail
  rw [← hfunc]
  rw [pfaffianIndexed_reindex A (p.insertNth head tail) p.cycleRange.symm]
  rw [show Equiv.Perm.sign p.cycleRange.symm =
      Equiv.Perm.sign p.cycleRange by
    change Equiv.Perm.sign p.cycleRange⁻¹ = _
    exact Equiv.Perm.sign_inv _]
  simp [Fin.sign_cycleRange]

/-- A repeated index kills an indexed skew Pfaffian in characteristic zero. -/
theorem pfaffianIndexed_zero_of_duplicate
    {V K : Type} [Field K] [CharZero K] {n : ℕ}
    (A : V → V → K) (hA : ∀ x y, A y x = -A x y)
    (index : Fin n → V)
    (a b : Fin n) (hab : a ≠ b) (heq : index a = index b) :
    pfaffianIndexed A index = 0 := by
  apply pfaffian_eq_zero_of_equal_rows
    (fun i j => A (index i) (index j))
    (by intro i j; exact hA _ _) a b hab
  intro j
  rw [heq]

/-- A prepended value already present in the tail gives a zero Pfaffian. -/
theorem pfaffianIndexed_prepend_zero_of_tail_eq
    {V K : Type} [Field K] [CharZero K] {m : ℕ}
    (A : V → V → K) (hA : ∀ x y, A y x = -A x y)
    (head : V) (tail : Fin (2 * m + 1) → V)
    (j : Fin (2 * m + 1)) (heq : head = tail j) :
    pfaffianIndexed A (prependIndex head tail) = 0 := by
  apply pfaffianIndexed_zero_of_duplicate A hA
    (prependIndex head tail) 0 j.succ
    (Ne.symm (Fin.succ_ne_zero j))
  simpa [prependIndex] using heq

end
end SymPlGH.Algorithm.Pfaffian
