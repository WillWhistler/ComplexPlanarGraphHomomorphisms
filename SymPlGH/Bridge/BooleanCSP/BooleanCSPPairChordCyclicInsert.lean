module

public import Mathlib

/-!
# Cyclic row successors after one inserted port

An inserted port follows a selected old port in a cyclic row.  Every
other old successor stays the same; the inserted port points to the
selected port's former successor.  These list laws supply the local
rotation calculation for attaching a pair edge at a variable corner.
-/

@[expose] public section

namespace SymPlGH.Bridge.PairChordCyclicInsert

/-- After inserting at position `i + 1`, the old entries are found at their shifted positions. -/
theorem get_old {α : Type} (l : List α) (new : α)
    (i j : ℕ) (hi : i < l.length) (hj : j < l.length) :
    (l.insertIdx (i + 1) new)[if j ≤ i then j else j + 1]'(by
      rw [List.length_insertIdx_of_le_length (by omega)]
      split_ifs <;> omega) = l[j] := by
  by_cases hji : j ≤ i
  · simp only [ite_eq_left hji]
    exact List.getElem_insertIdx_of_lt (by omega) (by
      rw [List.length_insertIdx_of_le_length (by omega)]; omega)
  · simp only [ite_eq_right hji]
    have h := List.getElem_insertIdx_add_succ l new (i + 1) (j - i - 1) (by omega)
    have heq : i + 1 + (j - i - 1) = j := by omega
    simpa only [heq] using h

/-- The new position of old position `j` after inserting a port after position `i`. -/
def pos (i j : ℕ) : ℕ := if j ≤ i then j else j + 1

/-- The cyclic successor of a shifted old position is the shifted successor. -/
theorem pos_next_old (n i j : ℕ)
    (hi : i < n) (hj : j < n) (hneq : j ≠ i) :
    (pos i j + 1) % (n + 1) = pos i ((j + 1) % n) := by
  by_cases hlast : j + 1 = n
  · have hji : ¬ j ≤ i := by omega
    have hmod : (j + 1) % n = 0 := by rw [hlast]; simp
    have hsum : j + 1 + 1 = n + 1 := by omega
    simp [pos, hji, hmod, hsum]
  · have hjnext : j + 1 < n := by omega
    have hmod : (j + 1) % n = j + 1 := Nat.mod_eq_of_lt hjnext
    by_cases hji : j ≤ i
    · have hnext : j + 1 ≤ i := by omega
      have hlt : j + 1 < n + 1 := by omega
      simp [pos, hji, hnext, hmod, Nat.mod_eq_of_lt hlt]
    · have hnext : ¬ j + 1 ≤ i := by omega
      have hlt : j + 2 < n + 1 := by omega
      simp [pos, hji, hnext, hmod, Nat.mod_eq_of_lt hlt]

/-- The cyclic successor of the selected position is the inserted position. -/
theorem pos_next_selected (n i : ℕ) (hi : i < n) :
    (pos i i + 1) % (n + 1) = i + 1 := by
  simp [pos, Nat.mod_eq_of_lt (by omega : i + 1 < n + 1)]

/-- The cyclic successor of the inserted position is the shifted successor of the selected
    position. -/
theorem pos_next_new (n i : ℕ) (hi : i < n) :
    (i + 2) % (n + 1) = pos i ((i + 1) % n) := by
  by_cases hlast : i + 1 = n
  · have hmod : (i + 1) % n = 0 := by rw [hlast]; simp
    rw [hmod]
    have hsum : i + 2 = n + 1 := by omega
    simp [pos, hsum]
  · have hinext : i + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hinext]
    simp [pos, Nat.mod_eq_of_lt (by omega : i + 2 < n + 1)]

/-- After inserting a new entry at position `i + 1`, the old entry at position `j` is found at
    position `pos i j`. -/
theorem get_old_pos {α : Type} (l : List α) (new : α)
    (i j : ℕ) (hi : i < l.length) (hj : j < l.length) :
    (l.insertIdx (i + 1) new)[pos i j]'(by
      rw [List.length_insertIdx_of_le_length (by omega)]
      simp only [pos]
      split_ifs <;> omega) = l[j] :=
  get_old l new i j hi hj

/-- After inserting `new` at position `i + 1`, the cyclic successor of old entry `j` is `new` if `j
    = i`, and otherwise its old cyclic successor. -/
theorem next_old {α : Type} (l : List α) (new : α)
    (i j : ℕ) (hi : i < l.length) (hj : j < l.length) :
    (l.insertIdx (i + 1) new)[(pos i j + 1) % (l.length + 1)]'(by
      rw [List.length_insertIdx_of_le_length (by omega)]
      exact Nat.mod_lt _ (by omega)) =
      if j = i then new else l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  by_cases heq : j = i
  · subst j
    simpa only [ite_true, pos_next_selected l.length i hi] using
      (List.getElem_insertIdx_self (l := l) (x := new) (i := i + 1) (by
        rw [List.length_insertIdx_of_le_length (by omega)]; omega))
  · simpa only [ite_eq_right heq, pos_next_old l.length i j hi hj heq] using
      (get_old_pos l new i ((j + 1) % l.length)
        hi (Nat.mod_lt _ (by omega)))

/-- After inserting `new` at position `i + 1`, the cyclic successor of `new` is the old cyclic
    successor of position `i`. -/
theorem next_new {α : Type} (l : List α) (new : α)
    (i : ℕ) (hi : i < l.length) :
    (l.insertIdx (i + 1) new)[(i + 2) % (l.length + 1)]'(by
      rw [List.length_insertIdx_of_le_length (by omega)]
      exact Nat.mod_lt _ (by omega)) =
      l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  simpa only [pos_next_new l.length i hi] using
    (get_old_pos l new i ((i + 1) % l.length)
      hi (Nat.mod_lt _ (by omega)))

end SymPlGH.Bridge.PairChordCyclicInsert
