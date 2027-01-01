module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvBelowDisk

/-!
# The unshaded bigon on records: lists of node sets without repetition (Theorem 14.10, `The content`)

A list of sets each made of a fresh part and an old part, the parts without repetition and pairwise disjoint, has no
repetition in its concatenation (`nodup_flatMap_parts`); conversely the sets of a concatenation without repetition
have none and are pairwise disjoint (`nodup_flatMap_parts_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

theorem nodup_flatMap_parts {β : Type} (L : List β) (g : β → List ℕ) (F O : ℕ → List ℕ)
    (hp : ∀ k (hk : k < L.length), (g L[k]).Perm (F k ++ O k))
    (hF : ∀ k < L.length, (F k).Nodup) (hO : ∀ k < L.length, (O k).Nodup)
    (hFO : ∀ k < L.length, ∀ l < L.length, ∀ x ∈ F k, x ∉ O l)
    (hFF : ∀ k < L.length, ∀ l < L.length, k ≠ l → ∀ x ∈ F k, x ∉ F l)
    (hOO : ∀ k < L.length, ∀ l < L.length, k ≠ l → ∀ x ∈ O k, x ∉ O l) : (L.flatMap g).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun x hx => ?_, List.pairwise_iff_getElem.mpr fun k l hk hl hkl a ha hb => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    exact (hp k hk).nodup_iff.mpr (List.nodup_append.mpr ⟨hF k hk, hO k hk,
      fun a ha b hb e => hFO k hk k hk a ha (e ▸ hb)⟩)
  · have hne : k ≠ l := Nat.ne_of_lt hkl
    rcases List.mem_append.mp ((hp k hk).subset ha) with h₁ | h₁ <;>
      rcases List.mem_append.mp ((hp l hl).subset hb) with h₂ | h₂
    · exact hFF k hk l hl hne a h₁ h₂
    · exact hFO k hk l hl a h₁ h₂
    · exact hFO l hl k hk a h₂ h₁
    · exact hOO k hk l hl hne a h₁ h₂

theorem nodup_flatMap_parts_of {β : Type} {L : List β} {g : β → List ℕ} (h : (L.flatMap g).Nodup) :
    (∀ k (hk : k < L.length), (g L[k]).Nodup) ∧
      ∀ k (hk : k < L.length) l (hl : l < L.length), k ≠ l → ∀ x ∈ g L[k], x ∉ g L[l] := by
  obtain ⟨h₁, h₂⟩ := List.nodup_flatMap.mp h
  have hp := List.pairwise_iff_getElem.mp h₂
  refine ⟨fun k hk => h₁ _ (List.getElem_mem hk), fun k hk l hl hkl x hx hx' => ?_⟩
  rcases Nat.lt_or_gt_of_ne hkl with h | h
  · exact hp k l hk hl h hx hx'
  · exact hp l k hl hk h hx' hx

end SymPlGH.Paper.Section14Record
