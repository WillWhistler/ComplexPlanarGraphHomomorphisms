module

public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap

/-! # Reader numbers when splitting a cap at its middle pair -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

theorem capNums_L (d : ℕ) (ns : ℕ → ℕ) (k : ℕ) (hk : k < d) :
    capNums (d + 1) ns k = capNums d (fun j => ns (j + 1)) k := by
  simp only [capNums, ite_eq_left hk, ite_eq_left (Nat.lt_succ_of_lt hk)]
  congr 1
  omega

theorem capNums_I (d : ℕ) (ns : ℕ → ℕ) (k : ℕ) (hk : k < 2) :
    capNums (d + 1) ns (k + d) = capNums 1 (fun _ => ns 0) k := by
  unfold capNums
  congr 1
  split <;> omega

-- The right-hand formula also holds past the last index. Keep the same range as the left segment.
set_option linter.unusedVariables false in
theorem capNums_R (d : ℕ) (ns : ℕ → ℕ) (k : ℕ) (hk : k < d) :
    capNums (d + 1) ns (k + 2 + d) = capNums d (fun j => ns (j + 1)) (k + d) := by
  simp only [capNums, ite_eq_right (show ¬ k + 2 + d < d + 1 by omega),
    ite_eq_right (show ¬ k + d < d by omega)]
  congr 1
  omega

/-- Valid numbers on the dual word and the word give valid numbers on the
middle pair and on the remaining two lists in their original order. -/
theorem capNums_split {n : ℕ} (r : Fin n → ℕ) (L I R : List (Fin n)) (d : ℕ) (ns : ℕ → ℕ)
    (hL : L.length = d) (hI : I.length = 2) (hR : R.length = d)
    (h : ∀ i (hi : i < (L ++ I ++ R).length), capNums (d + 1) ns i < r ((L ++ I ++ R)[i])) :
    (∀ i (hi : i < I.length), capNums 1 (fun _ => ns 0) i < r (I[i])) ∧
    (∀ i (hi : i < (L ++ R).length), capNums d (fun j => ns (j + 1)) i < r ((L ++ R)[i])) := by
  have hLI : (L ++ I).length = d + 2 := by rw [List.length_append, hL, hI]
  have hLIR : (L ++ I ++ R).length = d + 2 + d := by rw [List.length_append, hLI, hR]
  constructor
  · intro k hk
    have hk' := h (k + d) (by omega)
    rw [capNums_I d ns k (by omega), List.getElem_append_left (by omega),
      List.getElem_append_right (by omega)] at hk'
    simpa only [hL, Nat.add_sub_cancel] using hk'
  · intro i hi
    rw [List.length_append] at hi
    by_cases hil : i < L.length
    · have hi' := h i (by omega)
      rw [capNums_L d ns i (by omega), List.getElem_append_left (by omega),
        List.getElem_append_left hil] at hi'
      rw [List.getElem_append_left hil]
      exact hi'
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + d := ⟨i - d, by omega⟩
      have hk' := h (k + 2 + d) (by omega)
      rw [capNums_R d ns k (by omega), List.getElem_append_right (by omega)] at hk'
      rw [List.getElem_append_right (by omega)]
      simpa only [hLI, hL, show k + 2 + d - (d + 2) = k by omega, Nat.add_sub_cancel] using hk'


end SymPlGH.Paper.Section14Record
