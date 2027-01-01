module

public import SymPlGH.Evaluation.Ordinary.Record.StrandFold

/-!
# Sizes of encoded lists under slicing, setting and selection

The encoded size of a list is twice its weight (the sum of the sizes of its entries plus one each)
plus two (`size_eq_wt`). The weight is additive over appends, so slices, replacements and
selections at distinct positions change it by controlled amounts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Complexity

variable {α : Type} (enc : BitEncoding α)

/-- The weight of a list: the sizes of its entries plus one each. -/
def wt (l : List α) : ℕ := (l.map fun x => enc.size x + 1).sum

/-- The size of a list encoding in terms of its weight. -/
theorem size_eq_wt (l : List α) : (listBitEncoding enc).size l = 2 * wt enc l + 2 := by
  rw [listBitEncoding_size, Strand.tokenCount_eq, wt]; ring

/-- The weight of a concatenation is the sum. -/
theorem wt_append (a b : List α) : wt enc (a ++ b) = wt enc a + wt enc b := by
  simp [wt]

/-- The weight of a list is the weight of its prefix plus that of the rest. -/
theorem wt_take_add_drop (n : ℕ) (l : List α) : wt enc (l.take n) + wt enc (l.drop n) = wt enc l := by
  rw [← wt_append, List.take_append_drop]

/-- Taking a prefix does not increase the weight. -/
theorem wt_take_le (n : ℕ) (l : List α) : wt enc (l.take n) ≤ wt enc l := by
  have := wt_take_add_drop enc n l; omega

/-- Dropping a prefix does not increase the weight. -/
theorem wt_drop_le (n : ℕ) (l : List α) : wt enc (l.drop n) ≤ wt enc l := by
  have := wt_take_add_drop enc n l; omega

/-- A list is its prefix, a middle slice and the rest. -/
theorem wt_slices (p n : ℕ) (l : List α) :
    wt enc (l.take p) + wt enc ((l.drop p).take n) + wt enc (l.drop (p + n)) = wt enc l := by
  have h1 := wt_take_add_drop enc p l
  have h2 := wt_take_add_drop enc n (l.drop p)
  rw [List.drop_drop] at h2
  omega

/-- Setting an entry increases the weight by at most the new entry. -/
theorem wt_set_le (l : List α) (i : ℕ) (v : α) : wt enc (l.set i v) ≤ wt enc l + enc.size v + 1 := by
  induction l generalizing i with
  | nil => simp [wt]
  | cons x l ih =>
    cases i with
    | zero => simp [wt]; omega
    | succ i =>
      have := ih i
      simp only [List.set_cons_succ, wt, List.map_cons, List.sum_cons] at this ⊢
      omega

/-- A uniform bound on the entries bounds the weight. -/
theorem wt_le_of_forall (l : List α) (B : ℕ) (h : ∀ x ∈ l, enc.size x ≤ B) : wt enc l ≤ l.length * (B + 1) := by
  induction l with
  | nil => simp [wt]
  | cons x l ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [wt, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    nlinarith

/-- Each member of a list is bounded by the weight. -/
theorem size_le_wt (l : List α) (x : α) (hx : x ∈ l) : enc.size x + 1 ≤ wt enc l := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [wt, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h; simp only [wt] at this; omega

/-- The size of an entry is bounded by the weight. -/
theorem size_getD_le (l : List α) (i : ℕ) (d : α) : enc.size (l.getD i d) ≤ wt enc l + enc.size d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp
  | some x =>
    have := size_le_wt enc l x (List.mem_of_getElem? h)
    simp; omega

/-- **Selection at distinct positions** weighs at most the list plus a default per position. -/
theorem wt_select_le (l : List α) (d : α) (idx : List ℕ) (hnd : idx.Nodup) :
    wt enc (idx.map fun i => l.getD i d) ≤ wt enc l + idx.length * (enc.size d + 1) := by
  classical
  let h : ℕ → ℕ := fun i => if hi : i < l.length then enc.size l[i] + 1 else 0
  have hpt : ∀ i, enc.size (l.getD i d) + 1 ≤ h i + (enc.size d + 1) := by
    intro i
    simp only [h]
    split_ifs with hi
    · rw [List.getD_eq_getElem _ _ hi]; omega
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  have hsum : wt enc (idx.map fun i => l.getD i d) ≤ (idx.map h).sum + idx.length * (enc.size d + 1) := by
    induction idx with
    | nil => simp [wt]
    | cons i rest ih =>
      have := ih (List.nodup_cons.mp hnd).2
      have := hpt i
      simp only [wt, List.map_cons, List.sum_cons, List.length_cons, List.map_map, Function.comp_def] at this ⊢
      simp only [wt, List.map_map, Function.comp_def] at *
      nlinarith
  have hsub : (idx.map h).sum ≤ wt enc l := by
    rw [← List.sum_toFinset h hnd]
    have hl : wt enc l = (Finset.range l.length).sum h := by
      simp only [wt, h]
      rw [Finset.sum_range (fun i => if hi : i < l.length then enc.size l[i] + 1 else 0)]
      simp only [Fin.is_lt, ↓reduceDIte]
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem <;> simp
    rw [hl]
    calc idx.toFinset.sum h = (idx.toFinset.filter fun i => i < l.length).sum h := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [h]; split_ifs <;> simp_all
      _ ≤ (Finset.range l.length).sum h := by
          refine Finset.sum_le_sum_of_subset fun i hi => ?_
          simp only [Finset.mem_filter] at hi
          exact Finset.mem_range.mpr hi.2
  omega

/-- The size of a sum of naturals is at most the weight of the list. -/
theorem natSize_sum_le (l : List ℕ) : natBitEncoding.size l.sum ≤ wt natBitEncoding l := by
  induction l with
  | nil =>
    simp only [List.sum_nil, wt, List.map_nil]
    rw [natBitEncoding_size_eq_natSize]
    simp
  | cons x l ih =>
    have := natBitEncoding_size_add_le x l.sum
    simp only [List.sum_cons, wt, List.map_cons] at this ih ⊢
    omega

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
