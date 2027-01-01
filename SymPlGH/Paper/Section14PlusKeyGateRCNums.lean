module

public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap

/-! # Reader numbers when splitting a cup at its outer pair -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

theorem cupNums_L (d : ℕ) (ns : ℕ → ℕ) :
    cupNums (d + 1) ns 0 = cupNums 1 (fun _ => ns 0) 0 := by
  simp only [cupNums, ite_eq_left (Nat.zero_lt_succ d)]

theorem cupNums_R (d : ℕ) (ns : ℕ → ℕ) :
    cupNums (d + 1) ns (2 * d + 1) = cupNums 1 (fun _ => ns 0) 1 := by
  unfold cupNums
  congr 1
  split <;> omega

theorem cupNums_I (d : ℕ) (ns : ℕ → ℕ) (k : ℕ) (hk : k < 2 * d) :
    cupNums (d + 1) ns (k + 1) = cupNums d (fun j => ns (j + 1)) k := by
  unfold cupNums
  congr 1
  split <;> split <;> omega

/-- The two outer readers keep the first number. The inner readers use the shifted list of numbers. -/
theorem cupNums_split {n : ℕ} (r : Fin n → ℕ) (a b : Fin n) (M : List (Fin n)) (d : ℕ) (ns : ℕ → ℕ)
    (hM : M.length = 2 * d)
    (h : ∀ i (hi : i < (a :: M ++ [b]).length), cupNums (d + 1) ns i < r ((a :: M ++ [b])[i])) :
    (∀ i (hi : i < [a, b].length), cupNums 1 (fun _ => ns 0) i < r ([a, b][i])) ∧
    (∀ i (hi : i < M.length), cupNums d (fun j => ns (j + 1)) i < r (M[i])) := by
  change ∀ i (hi : i < ((a :: M) ++ [b]).length), cupNums (d + 1) ns i < r (((a :: M) ++ [b])[i]) at h
  have hl : (a :: M).length = 2 * d + 1 := by rw [List.length_cons, hM]
  have ht : ((a :: M) ++ [b]).length = 2 * d + 1 + 1 := by rw [List.length_append, hl]; rfl
  constructor
  · intro i hi
    have htwo : i < 2 := hi
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · rw [← cupNums_L d ns]
      exact h 0 (by omega)
    · have hb := h (2 * d + 1) (by omega)
      rw [cupNums_R d ns, List.getElem_append_right (by omega)] at hb
      simp only [hl, Nat.sub_self] at hb
      exact hb
  · intro i hi
    have hm := h (i + 1) (by omega)
    rw [cupNums_I d ns i (by omega), List.getElem_append_left (by omega), List.getElem_cons_succ] at hm
    exact hm


end SymPlGH.Paper.Section14Record
