module

public import SymPlGH.Paper.Section14RecordPlusRunsWhole
public import SymPlGH.Paper.Section14RecordNorm

/-!
# Merging two crossings renames the letters of their sides (Lemma 14.39(d))

Two crossings `k₁` (outer, by the node `p₁` of `L₁` letters) and `k₂` (inner, by `p₂` of `L₂` letters) that follow
each other on a leg become one crossing `key` by a node `P` of `L₁ + L₂` letters (`NormStep.merge`): its near side is
the near side of `k₁` followed by that of `k₂`, its far side the far side of `k₂` followed by that of `k₁`; in the
readings the two near sides, which stand next to each other, become the near side of `key`, and so the far sides
(`Record.MergeItems`). On the letters of the diagram this is the exchange `mergeW` of the letter `j` of the near side
of `k₁` with the letter `j` of the near side of `key`, of the letter `j` of the near side of `k₂` with the letter
`L₁ + j`, and so on; the occurrences of the old nodes are moved along, and the new node `P` (with the dual written for
it) occurs only at the two sides of `key`. So merging keeps the runs of the diagram (`plusRunInvW_merge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The renaming of the letters -/

section Map

variable (key k₁ k₂ L₁ L₂ : ℕ)

/-- **The letters of the sides after merging**: the letters of the sides of `k₁` and `k₂` and those of the sides of
`key` exchanged, every other letter kept. -/
def mergeT (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if t.2.1 = 0 ∧ t.1 = k₁ ∧ t.2.2 < L₁ then (key, 0, t.2.2)
  else if t.2.1 = 0 ∧ t.1 = k₂ ∧ t.2.2 < L₂ then (key, 0, L₁ + t.2.2)
  else if t.2.1 = 1 ∧ t.1 = k₂ ∧ t.2.2 < L₂ then (key, 1, t.2.2)
  else if t.2.1 = 1 ∧ t.1 = k₁ ∧ t.2.2 < L₁ then (key, 1, L₂ + t.2.2)
  else if t.2.1 = 0 ∧ t.1 = key ∧ t.2.2 < L₁ + L₂ then
    (if t.2.2 < L₁ then (k₁, 0, t.2.2) else (k₂, 0, t.2.2 - L₁))
  else if t.2.1 = 1 ∧ t.1 = key ∧ t.2.2 < L₁ + L₂ then
    (if t.2.2 < L₂ then (k₂, 1, t.2.2) else (k₁, 1, t.2.2 - L₂))
  else t

variable {key k₁ k₂ L₁ L₂}

section Cases

variable (h₁ : key ≠ k₁) (h₂ : key ≠ k₂) (h₁₂ : k₁ ≠ k₂)
include h₁ h₂ h₁₂

theorem mergeT_k₁0 {j : ℕ} (hj : j < L₁) : mergeT key k₁ k₂ L₁ L₂ (k₁, 0, j) = (key, 0, j) := by
  simp [mergeT, hj]
theorem mergeT_key0₁ {j : ℕ} (hj : j < L₁) : mergeT key k₁ k₂ L₁ L₂ (key, 0, j) = (k₁, 0, j) := by
  simp [mergeT, hj, h₁, h₂, show j < L₁ + L₂ by omega]
theorem mergeT_k₂0 {j : ℕ} (hj : j < L₂) : mergeT key k₁ k₂ L₁ L₂ (k₂, 0, j) = (key, 0, L₁ + j) := by
  simp [mergeT, hj, Ne.symm h₁₂]
theorem mergeT_key0₂ {j : ℕ} (hj : j < L₂) : mergeT key k₁ k₂ L₁ L₂ (key, 0, L₁ + j) = (k₂, 0, j) := by
  simp [mergeT, hj, h₁, h₂]
theorem mergeT_k₂1 {j : ℕ} (hj : j < L₂) : mergeT key k₁ k₂ L₁ L₂ (k₂, 1, j) = (key, 1, j) := by
  simp [mergeT, hj, Ne.symm h₁₂]
theorem mergeT_key1₂ {j : ℕ} (hj : j < L₂) : mergeT key k₁ k₂ L₁ L₂ (key, 1, j) = (k₂, 1, j) := by
  simp [mergeT, hj, h₁, h₂, show j < L₁ + L₂ by omega]
theorem mergeT_k₁1 {j : ℕ} (hj : j < L₁) : mergeT key k₁ k₂ L₁ L₂ (k₁, 1, j) = (key, 1, L₂ + j) := by
  simp [mergeT, hj, h₁₂]
theorem mergeT_key1₁ {j : ℕ} (hj : j < L₁) : mergeT key k₁ k₂ L₁ L₂ (key, 1, L₂ + j) = (k₁, 1, j) := by
  simp [mergeT, hj, h₁, h₂]; omega

theorem mergeT_inv (t : ℕ × ℕ × ℕ) : mergeT key k₁ k₂ L₁ L₂ (mergeT key k₁ k₂ L₁ L₂ t) = t := by
  obtain ⟨κ, c, j⟩ := t
  by_cases a1 : c = 0 ∧ κ = k₁ ∧ j < L₁
  · obtain ⟨rfl, rfl, hj⟩ := a1
    rw [mergeT_k₁0 h₁ h₂ h₁₂ hj, mergeT_key0₁ h₁ h₂ h₁₂ hj]
  by_cases a2 : c = 0 ∧ κ = k₂ ∧ j < L₂
  · obtain ⟨rfl, rfl, hj⟩ := a2
    rw [mergeT_k₂0 h₁ h₂ h₁₂ hj, mergeT_key0₂ h₁ h₂ h₁₂ hj]
  by_cases a3 : c = 1 ∧ κ = k₂ ∧ j < L₂
  · obtain ⟨rfl, rfl, hj⟩ := a3
    rw [mergeT_k₂1 h₁ h₂ h₁₂ hj, mergeT_key1₂ h₁ h₂ h₁₂ hj]
  by_cases a4 : c = 1 ∧ κ = k₁ ∧ j < L₁
  · obtain ⟨rfl, rfl, hj⟩ := a4
    rw [mergeT_k₁1 h₁ h₂ h₁₂ hj, mergeT_key1₁ h₁ h₂ h₁₂ hj]
  by_cases a5 : c = 0 ∧ κ = key ∧ j < L₁ + L₂
  · obtain ⟨rfl, rfl, hj⟩ := a5
    by_cases hj₁ : j < L₁
    · rw [mergeT_key0₁ h₁ h₂ h₁₂ hj₁, mergeT_k₁0 h₁ h₂ h₁₂ hj₁]
    · obtain ⟨i, rfl⟩ : ∃ i, j = L₁ + i := ⟨j - L₁, by omega⟩
      rw [mergeT_key0₂ h₁ h₂ h₁₂ (by omega), mergeT_k₂0 h₁ h₂ h₁₂ (by omega)]
  by_cases a6 : c = 1 ∧ κ = key ∧ j < L₁ + L₂
  · obtain ⟨rfl, rfl, hj⟩ := a6
    by_cases hj₂ : j < L₂
    · rw [mergeT_key1₂ h₁ h₂ h₁₂ hj₂, mergeT_k₂1 h₁ h₂ h₁₂ hj₂]
    · obtain ⟨i, rfl⟩ : ∃ i, j = L₂ + i := ⟨j - L₂, by omega⟩
      rw [mergeT_key1₁ h₁ h₂ h₁₂ (by omega), mergeT_k₁1 h₁ h₂ h₁₂ (by omega)]
  have e : mergeT key k₁ k₂ L₁ L₂ (κ, c, j) = (κ, c, j) := by
    unfold mergeT; simp only [a1, a2, a3, a4, a5, a6, ite_false]
  rw [e, e]

end Cases

/-- The renaming on the letters of the diagram. -/
def mergeW (key k₁ k₂ L₁ L₂ : ℕ) : WPos → WPos
  | .content f x => .content f x
  | .side κ c j => .side (mergeT key k₁ k₂ L₁ L₂ (κ, c, j)).1 (mergeT key k₁ k₂ L₁ L₂ (κ, c, j)).2.1
      (mergeT key k₁ k₂ L₁ L₂ (κ, c, j)).2.2

theorem mergeW_inv (h₁ : key ≠ k₁) (h₂ : key ≠ k₂) (h₁₂ : k₁ ≠ k₂) (x : WPos) :
    mergeW key k₁ k₂ L₁ L₂ (mergeW key k₁ k₂ L₁ L₂ x) = x := by
  cases x with
  | content f x => rfl
  | side κ c j =>
    simp only [mergeW, Prod.mk.eta, mergeT_inv h₁ h₂ h₁₂]

theorem mergeT_off (t : ℕ × ℕ × ℕ) (h : t.1 ≠ k₁ ∧ t.1 ≠ k₂ ∧ t.1 ≠ key ∨ 2 ≤ t.2.1) :
    mergeT key k₁ k₂ L₁ L₂ t = t := by
  obtain ⟨κ, c, j⟩ := t
  unfold mergeT
  simp only at h ⊢
  rcases h with ⟨e₁, e₂, e₃⟩ | hc
  · simp [e₁, e₂, e₃]
  · simp [show c ≠ 0 by omega, show c ≠ 1 by omega]

end Map

/-! ## The readings -/

section Slots

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- The letters of a list of items, in order: key, side code and letter. -/
def slotsOf (r : Record) (l : List RItem) : List (ℕ × ℕ × ℕ) :=
  l.flatMap fun it => (List.range (Record.itemLen Cat r it.node)).map fun k => (it.key, it.sideCode, k)

theorem readingSlots_eq (r : Record) (f : ℕ) :
    Record.readingSlots Cat r f = slotsOf Cat r (Record.faceReading (r.faces.getD f ([], [], 0))) := rfl

/-- An item that the merging of `k₁` and `k₂` reads: a side of one of them. -/
def MergeTouch (k₁ k₂ : ℕ) (it : RItem) : Prop := (it.key = k₁ ∨ it.key = k₂) ∧ it.side.isSome

/-- **The items of an entry are in groups for the merging**: the entry is cut into segments, each either free of the
sides of `k₁` and `k₂`, or their two near sides, `k₁` first, or their two far sides, `k₂` first. -/
def MergeSegs (k₁ k₂ p₁ p₂ : ℕ) (l : List RItem) : Prop :=
  ∃ segs : List (List RItem), l = segs.flatten ∧ ∀ g ∈ segs, (∀ it ∈ g, ¬ MergeTouch k₁ k₂ it) ∨
    g = [⟨k₁, some false, p₁⟩, ⟨k₂, some false, p₂⟩] ∨ g = [⟨k₂, some true, p₂⟩, ⟨k₁, some true, p₁⟩]

variable {r r' : Record} {key k₁ k₂ n₁ n₂ p₁ p₂ P : ℕ}

theorem applyItems_merge_free {g : List RItem} (hg : ∀ it ∈ g, ¬ MergeTouch k₁ k₂ it) :
    (NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems g = g := by
  simp only [NormStep.applyItems]
  induction g with
  | nil => rfl
  | cons it g ih =>
    have h := hg it List.mem_cons_self
    unfold MergeTouch at h
    have e₁ : ¬ (it.key = k₁ ∧ it.side.isSome) := fun h' => h ⟨.inl h'.1, h'.2⟩
    have e₂ : ¬ (it.key = k₂ ∧ it.side.isSome) := fun h' => h ⟨.inr h'.1, h'.2⟩
    rw [List.filterMap_cons]
    simp only [e₁, e₂, if_false]
    rw [ih fun it' h' => hg it' (List.mem_cons_of_mem _ h')]

theorem slotsOf_append (r : Record) (a b : List RItem) :
    slotsOf Cat r (a ++ b) = slotsOf Cat r a ++ slotsOf Cat r b := by
  simp [slotsOf]

theorem slotsOf_flatten (r : Record) (L : List (List RItem)) :
    slotsOf Cat r L.flatten = L.flatMap (slotsOf Cat r) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.flatten_cons, slotsOf_append, ih, List.flatMap_cons]

/-- **The letters of an entry after merging** are its letters renamed. -/
theorem slotsOf_merge (hprog : r'.program = r.program) (hne₁ : key ≠ k₁) (hne₂ : key ≠ k₂) (h₁₂ : k₁ ≠ k₂)
    (hP : Record.itemLen Cat r P = Record.itemLen Cat r p₁ + Record.itemLen Cat r p₂) {l : List RItem}
    (hl : MergeSegs k₁ k₂ p₁ p₂ l) (hkey : ∀ it ∈ l, it.key ≠ key) :
    slotsOf Cat r' ((NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems l) =
      (slotsOf Cat r l).map (mergeT key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂)) := by
  have hlen : ∀ q, Record.itemLen Cat r' q = Record.itemLen Cat r q := fun q => by
    unfold Record.itemLen; rw [hprog]
  have hs' : ∀ m : List RItem, slotsOf Cat r' m = slotsOf Cat r m := fun m => by
    unfold slotsOf; simp only [hlen]
  rw [hs']
  obtain ⟨segs, rfl, hsegs⟩ := hl
  have happ : (NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems segs.flatten =
      (segs.map (NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems).flatten := by
    simp only [NormStep.applyItems]; rw [List.filterMap_flatten]; rfl
  rw [happ, slotsOf_flatten, slotsOf_flatten, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro g hg
  rcases hsegs g hg with hfree | rfl | rfl
  · rw [applyItems_merge_free hfree]
    symm
    have hid : ∀ t ∈ slotsOf Cat r g,
        mergeT key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) t = id t := by
      intro t ht
      apply mergeT_off
      unfold slotsOf at ht
      obtain ⟨it, hit, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
      have hk : it.key ≠ key := hkey it (List.mem_flatten.mpr ⟨g, hg, hit⟩)
      by_cases hs : it.side.isSome
      · have h1 : it.key ≠ k₁ := fun e => hfree it hit ⟨.inl e, hs⟩
        have h2 : it.key ≠ k₂ := fun e => hfree it hit ⟨.inr e, hs⟩
        exact .inl ⟨h1, h2, hk⟩
      · right
        have : it.side = none := by cases h : it.side <;> simp_all
        simp [RItem.sideCode, this, readSide]
    rw [List.map_congr_left hid, List.map_id]
  · have e : (NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems [⟨k₁, some false, p₁⟩, ⟨k₂, some false, p₂⟩] =
        [⟨key, some false, P⟩] := by
      simp [NormStep.applyItems, h₁₂, Ne.symm h₁₂]
    rw [e]
    simp only [slotsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, hP, List.range_add, List.map_append,
      List.map_map]
    congr 1
    · apply List.map_congr_left; intro j hj
      simp only [Function.comp, RItem.sideCode, nearSide]
      rw [mergeT_k₁0 hne₁ hne₂ h₁₂ (List.mem_range.mp hj)]
    · apply List.map_congr_left; intro j hj
      simp only [Function.comp, RItem.sideCode, nearSide]
      rw [mergeT_k₂0 hne₁ hne₂ h₁₂ (List.mem_range.mp hj)]
  · have e : (NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems [⟨k₂, some true, p₂⟩, ⟨k₁, some true, p₁⟩] =
        [⟨key, some true, P⟩] := by
      simp [NormStep.applyItems, h₁₂, Ne.symm h₁₂]
    rw [e]
    simp only [slotsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, hP,
      Nat.add_comm (Record.itemLen Cat r p₁), List.range_add, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left; intro j hj
      simp only [Function.comp, RItem.sideCode, farSide]
      rw [mergeT_k₂1 hne₁ hne₂ h₁₂ (List.mem_range.mp hj)]
    · apply List.map_congr_left; intro j hj
      simp only [Function.comp, RItem.sideCode, farSide]
      rw [mergeT_k₁1 hne₁ hne₂ h₁₂ (List.mem_range.mp hj)]

end Slots

end SymPlGH.Paper.Section14Record
