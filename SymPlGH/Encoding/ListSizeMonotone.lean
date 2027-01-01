module

public import SymPlGH.Encoding.List
public import Mathlib.Data.List.NodupEquivFin

/-!
# Framed-list bit size under deletion and pointwise compression

These two monotonicity facts isolate the physical token accounting
needed when a numeric graph state discards rows or reindexes each
surviving wire name by a no-larger binary numeral.
-/

@[expose] public section

namespace SymPlGH

/-- A physically present element's word fits inside the complete
framed-list word containing it. -/
theorem bitEncoding_size_le_listBitEncoding_size_of_mem
    {α : Type} (encoding : BitEncoding α)
    (values : List α) (value : α)
    (hvalue : value ∈ values) :
    encoding.size value ≤
      (listBitEncoding encoding).size values := by
  induction values with
  | nil => simp at hvalue
  | cons head tail ih =>
      simp only [List.mem_cons] at hvalue
      rw [listBitEncoding_size]
      simp only [listEncodingTokenCount]
      rcases hvalue with rfl | htail
      · omega
      · have htailSize := ih htail
        rw [listBitEncoding_size] at htailSize
        omega

/-- Deleting entries from a framed list cannot enlarge its encoded
bit length. -/
theorem listBitEncoding_size_le_of_sublist
    {α : Type} (encoding : BitEncoding α)
    {kept source : List α}
    (hsub : kept.Sublist source) :
    (listBitEncoding encoding).size kept ≤
      (listBitEncoding encoding).size source := by
  induction hsub with
  | slnil => simp [listBitEncoding_size, listEncodingTokenCount]
  | cons value hsub ih =>
      simp only [listBitEncoding_size] at ih ⊢
      simp only [listEncodingTokenCount]
      omega
  | cons_cons value hsub ih =>
      simp only [listBitEncoding_size] at ih ⊢
      simp only [listEncodingTokenCount]
      omega

/-- Mapping every list entry to a no-larger encoded entry cannot
enlarge the complete framed-list encoding. -/
theorem listBitEncoding_size_map_le
    {α β : Type}
    (oldEncoding : BitEncoding α)
    (newEncoding : BitEncoding β)
    (source : List α) (f : α → β)
    (hentry : ∀ value ∈ source,
      newEncoding.size (f value) ≤ oldEncoding.size value) :
    (listBitEncoding newEncoding).size (source.map f) ≤
      (listBitEncoding oldEncoding).size source := by
  induction source with
  | nil => simp [listBitEncoding_size, listEncodingTokenCount]
  | cons value tail ih =>
      have hhead := hentry value (by simp)
      have htail : ∀ x ∈ tail,
          newEncoding.size (f x) ≤ oldEncoding.size x := by
        intro x hx
        exact hentry x (by simp [hx])
      have htailSize := ih htail
      simp only [List.map_cons, listBitEncoding_size,
        listEncodingTokenCount] at ⊢ htailSize
      omega

end SymPlGH
