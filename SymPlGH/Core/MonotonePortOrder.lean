module

public import SymPlGH.Core.AppendDartPhase

/-!
A source word whose letters are monotone in rank has no odd inversions.
-/

@[expose] public section

namespace SymPlGH.Statement

open OddInversions

/-- A rank-monotone source word has no odd inversions. This elementary
form is useful for the external boundary blocks of an open contraction. -/
theorem listOddPhase_eq_zero_of_rank_monotone
    {α : Type} (odd : α → Bool) (rank : α → ℕ)
    (word : List α)
    (hmono : ∀ i j : Fin word.length,
      i < j → rank (word.get i) ≤ rank (word.get j)) :
    listOddPhase odd rank word = 0 := by
  unfold listOddPhase
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : i < j
  · have hle := hmono i j hij
    simp only [List.get_eq_getElem] at hle
    simp [hij, hle]
  · simp [hij]

end SymPlGH.Statement
