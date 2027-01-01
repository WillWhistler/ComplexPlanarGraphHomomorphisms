module

public import SymPlGH.Source.PairGlueAdjacentGenus
public import SymPlGH.Source.Permutation.PermutationCycleJoin

/-!
# Pair gluing consecutive positions in a larger boundary

The two selected positions are `n` and `n+1` in a boundary of length
`n+3`. The predecessor of the first position is the last position when
`n=0`, and position `n−1` otherwise. This supplies the exact displayed
adjacent triple used by planar box insertion.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

/-- The boundary position just before position `n` in length `n+3`. -/
def consecutivePairThird (n : ℕ) : Fin (n + 3) :=
  ⟨if n = 0 then n + 2 else n - 1, by split_ifs <;> omega⟩

/-- The third boundary position differs from the first of the pair. -/
theorem consecutivePairThird_ne_first (n : ℕ) :
    consecutivePairThird n ≠ (⟨n, by omega⟩ : Fin (n + 3)) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [consecutivePairThird] at hv
  split_ifs at hv <;> omega

/-- The third boundary position differs from the second of the pair. -/
theorem consecutivePairThird_ne_second (n : ℕ) :
    consecutivePairThird n ≠ (⟨n + 1, by omega⟩ : Fin (n + 3)) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [consecutivePairThird] at hv
  split_ifs at hv <;> omega

/-- The cyclic predecessor of the first of the pair is the third position. -/
theorem consecutivePair_first_predecessor (n : ℕ) :
    (finRotate (n + 3)).symm (⟨n, by omega⟩ : Fin (n + 3)) =
      consecutivePairThird n := by
  by_cases hn : n = 0
  · subst n
    decide
  · haveI : NeZero (n + 3) := ⟨by omega⟩
    apply Fin.ext
    rw [coe_finRotate_symm_of_ne_zero]
    · simp [consecutivePairThird, hn]
    · intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega

/-- The cyclic predecessor of the second of the pair is the first. -/
theorem consecutivePair_second_predecessor (n : ℕ) :
    (finRotate (n + 3)).symm
        (⟨n + 1, by omega⟩ : Fin (n + 3)) =
      (⟨n, by omega⟩ : Fin (n + 3)) := by
  haveI : NeZero (n + 3) := ⟨by omega⟩
  apply Fin.ext
  rw [coe_finRotate_symm_of_ne_zero]
  · simp
  · intro h
    have hv := congrArg Fin.val h
    simp at hv

namespace ShapeCode

end ShapeCode

end SymPlGH.Source
