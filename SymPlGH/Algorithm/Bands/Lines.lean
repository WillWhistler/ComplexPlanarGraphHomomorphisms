module

public import SymPlGH.Algorithm.Bands.System

/-!
# Editing the lines of a band system

See Section 29. One reduction of a band system moves a band on a line to just after or just before another
band, replaces a band by another, or drops the last band (`insertAfter`, `insertBefore`, `replaceFirst`). This file
gives the starts of the bands after these edits (`startOn_mid`, `startOn_left`, `startOn_right`) and the lengths, signs
and functions after a band is rewritten (`System.lenOf_set` and its companions).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- Insert `b` just after the first occurrence of `a`. -/
def insertAfter (a b : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = a then x :: b :: xs else x :: insertAfter a b xs

/-- Insert `b` just before the first occurrence of `a`. -/
def insertBefore (a b : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = a then b :: x :: xs else x :: insertBefore a b xs

/-- Replace the first occurrence of `a` by `b`. -/
def replaceFirst (a b : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = a then b :: xs else x :: replaceFirst a b xs

/-- Inserting `b` after the first occurrence of `a` places it immediately after `a`. -/
theorem insertAfter_eq {a b : ℕ} : ∀ {l₁ : List ℕ} (l₂ : List ℕ), a ∉ l₁ →
    insertAfter a b (l₁ ++ a :: l₂) = l₁ ++ a :: b :: l₂
  | [], l₂, _ => by simp [insertAfter]
  | x :: l₁, l₂, h => by
      have hx : x ≠ a := fun e => h (e ▸ List.mem_cons_self)
      simp only [List.cons_append, insertAfter, hx, ↓reduceIte,
        insertAfter_eq l₂ (fun hm => h (List.mem_cons_of_mem _ hm))]

/-- Inserting `b` before the first occurrence of `a` places it immediately before `a`. -/
theorem insertBefore_eq {a b : ℕ} : ∀ {l₁ : List ℕ} (l₂ : List ℕ), a ∉ l₁ →
    insertBefore a b (l₁ ++ a :: l₂) = l₁ ++ b :: a :: l₂
  | [], l₂, _ => by simp [insertBefore]
  | x :: l₁, l₂, h => by
      have hx : x ≠ a := fun e => h (e ▸ List.mem_cons_self)
      simp only [List.cons_append, insertBefore, hx, ↓reduceIte,
        insertBefore_eq l₂ (fun hm => h (List.mem_cons_of_mem _ hm))]

/-- If `a` does not occur in `l₁`, replacing the first occurrence of `a` by `b` in `l₁ ++ a :: l₂`
    gives `l₁ ++ b :: l₂`. -/
theorem replaceFirst_eq {a b : ℕ} : ∀ {l₁ : List ℕ} (l₂ : List ℕ), a ∉ l₁ →
    replaceFirst a b (l₁ ++ a :: l₂) = l₁ ++ b :: l₂
  | [], l₂, _ => by simp [replaceFirst]
  | x :: l₁, l₂, h => by
      have hx : x ≠ a := fun e => h (e ▸ List.mem_cons_self)
      simp only [List.cons_append, replaceFirst, hx, ↓reduceIte,
        replaceFirst_eq l₂ (fun hm => h (List.mem_cons_of_mem _ hm))]

/-- A member of a list without repetition splits it once. -/
theorem exists_split_of_mem {l : List ℕ} (hnd : l.Nodup) {a : ℕ} (ha : a ∈ l) :
    ∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧ a ∉ l₁ ∧ a ∉ l₂ := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  have h := List.nodup_append.mp hnd
  refine ⟨l₁, l₂, rfl, fun hm => ?_, (List.nodup_cons.mp h.2.1).1⟩
  exact h.2.2 a hm a List.mem_cons_self rfl

/-- A nonempty list is its last element after the others. -/
theorem eq_dropLast_append {l : List ℕ} {a : ℕ} (h : l.getLast? = some a) : l = l.dropLast ++ [a] := by
  rw [List.getLast?_eq_some_iff] at h
  obtain ⟨ys, rfl⟩ := h
  simp

section Starts

variable (len : ℕ → ℕ)

/-- The start of band `i` on a line is the total length of the bands before its first occurrence. -/
theorem startOn_mid {l₁ : List ℕ} (l₂ : List ℕ) {i : ℕ} (h : i ∉ l₁) :
    startOn len (l₁ ++ i :: l₂) i = (l₁.map len).sum := by
  rw [startOn_append, startOn_cons_self, Nat.add_zero]
  simp only [h, ↓reduceIte]

/-- The start of a band occurring in the left part of a line is its start on that part. -/
theorem startOn_left {l₁ : List ℕ} (l₂ : List ℕ) {i : ℕ} (h : i ∈ l₁) :
    startOn len (l₁ ++ l₂) i = startOn len l₁ i := by
  rw [startOn_append]
  simp only [h, ↓reduceIte]

/-- The start of a band absent from the left part of a line is the left part's total length plus
    its start on the right part. -/
theorem startOn_right {l₁ : List ℕ} (l₂ : List ℕ) {i : ℕ} (h : i ∉ l₁) :
    startOn len (l₁ ++ l₂) i = (l₁.map len).sum + startOn len l₂ i := by
  rw [startOn_append]
  simp only [h, ↓reduceIte]

/-- Lengths agreeing on a list give it one total length. -/
theorem sum_map_congr {len' : ℕ → ℕ} : ∀ {l : List ℕ}, (∀ j ∈ l, len j = len' j) → (l.map len).sum = (l.map len').sum
  | [], _ => rfl
  | j :: l, h => by
      simp only [List.map_cons, List.sum_cons, h j List.mem_cons_self,
        sum_map_congr (fun k hk => h k (List.mem_cons_of_mem _ hk))]

/-- Lengths agreeing on a list give its bands one start. -/
theorem startOn_congr_all {len' : ℕ → ℕ} {l : List ℕ} (h : ∀ j ∈ l, len j = len' j) (i : ℕ) :
    startOn len l i = startOn len' l i :=
  startOn_congr len fun j hj _ => h j hj

end Starts

/-! ## Rewriting a band -/

namespace System

variable {B : Type}

/-- After setting entry `k` of a list of bands to `v`, entry `k` reads `v` when `k` is in range and
    nothing otherwise, and every other entry is unchanged. -/
theorem getElem?_set_band (L : List (Band B)) (k : ℕ) (v : Band B) (i : ℕ) :
    (L.set k v)[i]? = if i = k then (if k < L.length then some v else none) else L[i]? := by
  rw [List.getElem?_set]
  by_cases h : k = i
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The length of a band after the table is rewritten at `k`. -/
theorem lenOf_set (L : List (Band B)) (src img : List ℕ) (k : ℕ) (v : Band B) (hk : k < L.length) (i : ℕ) :
    System.lenOf ((L.set k v, src, img) : System B) i =
      if i = k then v.1 else System.lenOf ((L, src, img) : System B) i := by
  unfold lenOf
  rw [getElem?_set_band]
  split_ifs <;> simp_all

/-- Replacing band `k` changes the reversal flag of band `k` only. -/
theorem revOf_set (L : List (Band B)) (src img : List ℕ) (k : ℕ) (v : Band B) (hk : k < L.length) (i : ℕ) :
    System.revOf ((L.set k v, src, img) : System B) i =
      if i = k then v.2.1 else System.revOf ((L, src, img) : System B) i := by
  unfold revOf
  rw [getElem?_set_band]
  split_ifs <;> simp_all

/-- Replacing band `k` changes the function code of band `k` only. -/
theorem fnOf_set (L : List (Band B)) (src img : List ℕ) (k : ℕ) (v : Band B) (hk : k < L.length) (i : ℕ) :
    System.fnOf ((L.set k v, src, img) : System B) i =
      if i = k then some v.2.2 else System.fnOf ((L, src, img) : System B) i := by
  unfold fnOf
  rw [getElem?_set_band]
  split_ifs <;> simp_all

/-- A band of positive length lies in the table. -/
theorem lt_length_of_lenOf_pos (S : System B) {i : ℕ} (h : 0 < S.lenOf i) : i < S.bands.length := by
  by_contra hi
  unfold lenOf at h
  rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)] at h
  simp at h

end System

end SymPlGH.Algorithm.Bands
