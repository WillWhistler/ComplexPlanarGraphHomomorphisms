module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKKCost

/-! Cost bounds for the operations on a list of occurrence keys. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

theorem kCost_append (a b : KeyList) : kCost (a ++ b) ≤ kCost a + kCost b := by
  apply kCost_le.mpr
  constructor
  · rw [List.length_append]
    exact Nat.add_le_add (kCost_length a) (kCost_length b)
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact (kCost_mem h).trans (Nat.le_add_right _ _)
    · exact (kCost_mem h).trans (Nat.le_add_left _ _)

theorem kCost_append_left (a b : KeyList) : kCost a ≤ kCost (a ++ b) := by
  apply kCost_le.mpr
  constructor
  · apply le_trans _ (kCost_length (a ++ b))
    rw [List.length_append]
    exact Nat.le_add_right _ _
  · exact fun _ h => kCost_mem (List.mem_append.mpr (.inl h))

theorem kCost_append_right (a b : KeyList) : kCost b ≤ kCost (a ++ b) := by
  apply kCost_le.mpr
  constructor
  · apply le_trans _ (kCost_length (a ++ b))
    rw [List.length_append]
    exact Nat.le_add_left _ _
  · exact fun _ h => kCost_mem (List.mem_append.mpr (.inr h))

theorem kCost_pref (p : List Step) (ks : KeyList) :
    kCost (prefK p ks) ≤ kCost ks + p.length := by
  apply kCost_le.mpr
  constructor
  · rw [prefK, List.length_map]
    exact (kCost_length ks).trans (Nat.le_add_right _ _)
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    have h := kCost_mem hw
    simp only [kCell, List.length_append] at h ⊢
    omega

/-- Translation changes only the first coordinate of the paired leaf counter. -/
theorem kCost_shift (u : ℕ) (ks : KeyList) :
    kCost (shiftK u ks) ≤ kCost ks + NB.size u + 2 := by
  apply kCost_le.mpr
  constructor
  · rw [shiftK, List.length_map]
    have := kCost_length ks
    omega
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    have h := kCost_mem hw
    have hadd := natBitEncoding_size_add_le u (Nat.unpair w.2.2.2).1
    simp only [kCell, shiftWrapKey, Nat.unpair_pair, NB] at h ⊢
    omega

theorem kkCost_disc (ks : KeyList) :
    kkCost (ks, prefK [Step.tens_l] ks) ≤ kCost ks + 1 :=
  max_le (Nat.le_succ _) (kCost_pref [Step.tens_l] ks)


end SymPlGH.Paper.Section14Composite
