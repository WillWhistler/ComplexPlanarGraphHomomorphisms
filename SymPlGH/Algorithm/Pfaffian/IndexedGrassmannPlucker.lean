module

public import SymPlGH.Algorithm.Pfaffian.SortedFirstRowRecurrence

/-!
# Indexed Pfaffian Grassmann–Plücker relation

An odd ordered index vector can be prepended by one index to form an
even Pfaffian, or have one index omitted to form an even Pfaffian.
Expanding the two prepended factors by the sorted first-row recurrence
turns the Grassmann–Plücker expression into two opposite double sums.
This is the algebraic relation in Cai–Gorenstein, *Matchgates
Revisited*, Theorem 4; no distinctness of the indexed values is needed.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian
noncomputable section

/-- Pfaffian on a list of indices in their specified order. -/
def pfaffianIndexed {V K : Type} [Field K] {n : ℕ}
    (A : V → V → K) (index : Fin n → V) : K :=
  pfaffian (fun i j => A (index i) (index j))

/-- Prepend an index to an ordered index vector. -/
def prependIndex {V : Type} {n : ℕ}
    (head : V) (tail : Fin n → V) : Fin (n + 1) → V :=
  Fin.cases head tail

/-- Delete one entry of an ordered index vector. -/
def omitIndex {V : Type} {n : ℕ}
    (tail : Fin (n + 1) → V) (j : Fin (n + 1)) :
    Fin n → V := fun a => tail (j.succAbove a)

/-- Expand an indexed skew Pfaffian along its prepended row. -/
theorem pfaffianIndexed_prepend
    {V K : Type} [Field K] [CharZero K] {m : ℕ}
    (A : V → V → K)
    (hA : ∀ x y, A y x = -A x y)
    (head : V) (tail : Fin (2 * m + 1) → V) :
    pfaffianIndexed A (prependIndex head tail) =
      ∑ j : Fin (2 * m + 1),
        (-1 : K) ^ j.val * A head (tail j) *
          pfaffianIndexed A (omitIndex tail j) := by
  let M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
    fun a b => A (prependIndex head tail a) (prependIndex head tail b)
  have hM : ∀ a b, M b a = -M a b := by
    intro a b
    exact hA _ _
  have h := pfaffian_firstRow_eq_sortedMinor M hM
  change pfaffian M = _
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change pfaffian (fun a b => A (omitIndex tail j a) (omitIndex tail j b)) =
    pfaffian (firstRowSortedMinor M j)
  congr 1
  funext a b
  simp [firstRowSortedMinor, M, omitIndex, prependIndex]

/-- Grassmann–Plücker relation for two odd ordered index vectors. -/
theorem pfaffianIndexed_grassmannPlucker
    {V K : Type} [Field K] [CharZero K] {p q : ℕ}
    (A : V → V → K)
    (hA : ∀ x y, A y x = -A x y)
    (I : Fin (2 * p + 1) → V)
    (J : Fin (2 * q + 1) → V) :
    (∑ j : Fin (2 * q + 1),
      (-1 : K) ^ j.val *
        pfaffianIndexed A (prependIndex (J j) I) *
          pfaffianIndexed A (omitIndex J j)) +
    (∑ i : Fin (2 * p + 1),
      (-1 : K) ^ i.val *
        pfaffianIndexed A (omitIndex I i) *
          pfaffianIndexed A (prependIndex (I i) J)) = 0 := by
  let F : Fin (2 * p + 1) → Fin (2 * q + 1) → K :=
    fun i j => (-1 : K) ^ i.val * (-1 : K) ^ j.val *
      A (I i) (J j) *
      pfaffianIndexed A (omitIndex I i) *
      pfaffianIndexed A (omitIndex J j)
  have hfirst :
      (∑ j : Fin (2 * q + 1),
        (-1 : K) ^ j.val *
          pfaffianIndexed A (prependIndex (J j) I) *
            pfaffianIndexed A (omitIndex J j)) =
        ∑ i : Fin (2 * p + 1), ∑ j : Fin (2 * q + 1), -F i j := by
    calc
      _ = ∑ j : Fin (2 * q + 1),
            ∑ i : Fin (2 * p + 1),
              (-1 : K) ^ j.val *
                ((-1 : K) ^ i.val * A (J j) (I i) *
                  pfaffianIndexed A (omitIndex I i)) *
                    pfaffianIndexed A (omitIndex J j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [pfaffianIndexed_prepend A hA (J j) I]
        rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : Fin (2 * p + 1),
            ∑ j : Fin (2 * q + 1),
              (-1 : K) ^ j.val *
                ((-1 : K) ^ i.val * A (J j) (I i) *
                  pfaffianIndexed A (omitIndex I i)) *
                    pfaffianIndexed A (omitIndex J j) := by
        rw [Finset.sum_comm]
      _ = ∑ i : Fin (2 * p + 1), ∑ j : Fin (2 * q + 1), -F i j := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hA (I i) (J j)]
        dsimp [F]
        ring
  have hsecond :
      (∑ i : Fin (2 * p + 1),
        (-1 : K) ^ i.val *
          pfaffianIndexed A (omitIndex I i) *
            pfaffianIndexed A (prependIndex (I i) J)) =
        ∑ i : Fin (2 * p + 1), ∑ j : Fin (2 * q + 1), F i j := by
    apply Finset.sum_congr rfl
    intro i _
    rw [pfaffianIndexed_prepend A hA (I i) J]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [F]
    ring
  rw [hfirst, hsecond]
  simp

end
end SymPlGH.Algorithm.Pfaffian
