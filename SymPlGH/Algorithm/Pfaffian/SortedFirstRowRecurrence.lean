module

public import SymPlGH.Algorithm.Pfaffian.FirstRowRecurrence

/-!
# Sorted first-row Pfaffian recurrence

The swap-ordered minor is compared with the increasing-order principal
minor by the finite cycle that moves the selected row to the front.
The cycle sign combines with the first-row swap sign to give the
standard alternating coefficient `(-1)^j`.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian
noncomputable section

/-- Delete row zero and one later row, retaining increasing order. -/
def firstRowSortedMinor {K : Type} {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (j : Fin (2 * m + 1)) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  fun a b => M (j.succ.succAbove a.succ)
    (j.succ.succAbove b.succ)

private theorem firstRowPartnerSwap_tail_succ
    {m : ℕ} (i a : Fin (2 * m)) :
    firstRowPartnerSwap i.succ a.succ.succ =
      i.succ.succ.succAbove ((Fin.cycleRange i a).succ) := by
  change (Equiv.swap (1 : Fin (2 * (m + 1))) i.succ.succ) a.succ.succ = _
  rw [Fin.succ_succAbove_succ i.succ (Fin.cycleRange i a),
    Fin.succAbove_cycleRange i a]
  exact (Function.Injective.map_swap (Fin.succ_injective _)
    (0 : Fin (2 * m + 1)) i.succ a.succ).symm

private theorem firstRowSwapMinor_succ_eq_relabel_sorted
    {K : Type} {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (i : Fin (2 * m)) :
    firstRowSwapMinor M i.succ =
      relabel (firstRowSortedMinor M i.succ) (Fin.cycleRange i) := by
  funext a b
  simp only [firstRowSwapMinor, firstRowSortedMinor, relabel,
    firstRowPartnerSwap_tail_succ]

private theorem firstRowSwapMinor_zero_eq_sorted
    {K : Type} {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K) :
    firstRowSwapMinor M 0 = firstRowSortedMinor M 0 := by
  funext a b
  simp [firstRowSwapMinor, firstRowSortedMinor,
    firstRowPartnerSwap]

private theorem pfaffian_swapMinor_term_eq_sorted
    {K : Type} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (j : Fin (2 * m + 1)) :
    ((Equiv.Perm.sign (firstRowPartnerSwap j) : ℤ) : K) *
        pfaffian (firstRowSwapMinor M j) =
      (-1 : K) ^ j.val * pfaffian (firstRowSortedMinor M j) := by
  cases j using Fin.cases with
  | zero =>
      rw [firstRowSwapMinor_zero_eq_sorted]
      simp [firstRowPartnerSwap]
  | succ i =>
      rw [firstRowSwapMinor_succ_eq_relabel_sorted]
      rw [show pfaffian (relabel (firstRowSortedMinor M i.succ)
          (Fin.cycleRange i)) =
          ((Equiv.Perm.sign (Fin.cycleRange i) : ℤ) : K) *
            pfaffian (firstRowSortedMinor M i.succ) from
          reindex _ (Fin.cycleRange i)]
      have hswap : ((Equiv.Perm.sign (firstRowPartnerSwap i.succ) : ℤ) : K) = -1 := by
        simp [firstRowPartnerSwap,
          Equiv.Perm.sign_swap (Ne.symm (Fin.succ_succ_ne_one i))]
      have hcycle : ((Equiv.Perm.sign (Fin.cycleRange i) : ℤ) : K) =
          (-1 : K) ^ i.val := by
        simp [Fin.sign_cycleRange]
      rw [hswap, hcycle]
      change (-1 : K) * ((-1 : K) ^ i.val *
        pfaffian (firstRowSortedMinor M i.succ)) =
        (-1 : K) ^ (i.val + 1) *
          pfaffian (firstRowSortedMinor M i.succ)
      rw [pow_succ]
      ring

/-- Standard first-row Pfaffian recurrence, with the two deleted
positions omitted and all remaining indices retained in increasing order. -/
theorem pfaffian_firstRow_eq_sortedMinor
    {K : Type} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j) :
    pfaffian M =
      ∑ j : Fin (2 * m + 1),
        (-1 : K) ^ j.val * M 0 j.succ *
          pfaffian (firstRowSortedMinor M j) := by
  rw [pfaffian_firstRow_eq_swapMinor M hM]
  apply Finset.sum_congr rfl
  intro j _
  have hterm := pfaffian_swapMinor_term_eq_sorted M j
  calc
    M 0 j.succ *
        ((Equiv.Perm.sign (firstRowPartnerSwap j) : ℤ) : K) *
          pfaffian (firstRowSwapMinor M j) =
      M 0 j.succ *
        (((Equiv.Perm.sign (firstRowPartnerSwap j) : ℤ) : K) *
          pfaffian (firstRowSwapMinor M j)) := by ring
    _ = M 0 j.succ *
        ((-1 : K) ^ j.val * pfaffian (firstRowSortedMinor M j)) := by
      rw [hterm]
    _ = (-1 : K) ^ j.val * M 0 j.succ *
        pfaffian (firstRowSortedMinor M j) := by ring

end
end SymPlGH.Algorithm.Pfaffian
