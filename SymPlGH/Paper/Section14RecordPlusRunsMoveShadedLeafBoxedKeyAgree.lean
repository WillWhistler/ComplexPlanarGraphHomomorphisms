module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSides
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexJoinBack
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalFirst
public import SymPlGH.Paper.Section14RecordNormRecItems

/-!
# Two records with a common tree agree on its keys (proof of Lemma 14.23)

When the trees of two records have distinct keys and a tree of the one is a tree of the other, a key of that tree
lies in no other tree of either record (`trees_filter_key`). So the two records, on one program, have the same
crossings and readout leaves of that key and the same passage of it (`Record.sideAgree_of_common`), and an item of
that key reads the same string in both (`Record.itemWord_of_common`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **In a list of trees with distinct keys, a key of one tree is a key of that tree only.** -/
theorem trees_filter_key : ∀ {l : List RTree}, (l.flatMap RTree.keys).Nodup → ∀ {T : RTree}, T ∈ l →
    ∀ {κ : ℕ}, κ ∈ T.keys → l.filter (fun t => decide (κ ∈ t.keys)) = [T]
  | [], _, _, hT, _, _ => by cases hT
  | t :: ts, hnd, T, hT, κ, hk => by
    rw [List.flatMap_cons] at hnd
    obtain ⟨-, hnd₂, hdis⟩ := List.nodup_append.mp hnd
    by_cases ht : κ ∈ t.keys
    · have hrest : ts.filter (fun t => decide (κ ∈ t.keys)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun t' ht' hk' => ?_
        exact hdis κ ht κ (List.mem_flatMap.mpr ⟨t', ht', of_decide_eq_true hk'⟩) rfl
      have hTt : T = t := by
        rcases List.mem_cons.mp hT with h | h
        · exact h
        · exact absurd (List.mem_flatMap.mpr ⟨T, h, hk⟩) fun hm => hdis κ ht κ hm rfl
      rw [List.filter_cons_of_pos (by simpa using ht), hrest, hTt]
    · have hT' : T ∈ ts := by
        rcases List.mem_cons.mp hT with h | h
        · exact absurd (h ▸ hk) ht
        · exact h
      rw [List.filter_cons_of_neg (by simpa using ht)]
      exact trees_filter_key hnd₂ hT' hk

/-- An entry of a list of trees keyed by a key lies in a tree of that key. -/
theorem mem_flatMap_filter_key {β : Type} (g : RTree → List β) (kf : β → ℕ) (hg : ∀ t, ∀ b ∈ g t, kf b ∈ t.keys)
    (l : List RTree) {κ : ℕ} {b : β} (hb : kf b = κ) :
    b ∈ l.flatMap g ↔ b ∈ (l.filter fun t => decide (κ ∈ t.keys)).flatMap g := by
  constructor
  · intro h
    obtain ⟨t, ht, hbt⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨ht, by simpa [← hb] using hg t b hbt⟩, hbt⟩
  · intro h
    obtain ⟨t, ht, hbt⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨t, (List.mem_filter.mp ht).1, hbt⟩

theorem lookup_append_or_ka {β : Type} : ∀ (l₁ l₂ : List (ℕ × β)) (a : ℕ),
    (l₁ ++ l₂).lookup a = (l₁.lookup a).or (l₂.lookup a)
  | [], _, _ => by simp [List.lookup]
  | (k, v) :: l₁, l₂, a => by
    simp only [List.cons_append, List.lookup]
    cases a == k
    · exact lookup_append_or_ka l₁ l₂ a
    · rfl

theorem lookup_none_of_ka {β : Type} : ∀ (l : List (ℕ × β)) (a : ℕ), (∀ x ∈ l, x.1 ≠ a) → l.lookup a = none
  | [], _, _ => rfl
  | (k, v) :: l, a, h => by
    simp only [List.lookup]
    have hk : (a == k) = false := by
      have h' : k ≠ a := h (k, v) List.mem_cons_self
      exact beq_false_of_ne fun e => h' e.symm
    rw [hk]
    exact lookup_none_of_ka l a fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- The lookup of a key in the entries of a list of trees is its lookup in the trees of that key. -/
theorem lookup_flatMap_filter_key {β : Type} (g : RTree → List (ℕ × β)) (hg : ∀ t, ∀ b ∈ g t, b.1 ∈ t.keys)
    (κ : ℕ) : ∀ l : List RTree,
    (l.flatMap g).lookup κ = ((l.filter fun t => decide (κ ∈ t.keys)).flatMap g).lookup κ
  | [] => rfl
  | t :: ts => by
    rw [List.flatMap_cons]
    by_cases ht : κ ∈ t.keys
    · rw [List.filter_cons_of_pos (by simpa using ht), List.flatMap_cons, lookup_append_or_ka,
        lookup_append_or_ka, lookup_flatMap_filter_key g hg κ ts]
    · rw [List.filter_cons_of_neg (by simpa using ht), lookup_append_or_ka,
        lookup_none_of_ka (g t) κ (fun x hx e => ht (e ▸ hg t x hx)), Option.none_or]
      exact lookup_flatMap_filter_key g hg κ ts

theorem reduceOption_map_filter_key (κ : ℕ) : ∀ l : List RTree,
    (l.map (RTree.invOf κ)).reduceOption = ((l.filter fun t => decide (κ ∈ t.keys)).map (RTree.invOf κ)).reduceOption
  | [] => rfl
  | t :: ts => by
    by_cases ht : κ ∈ t.keys
    · rw [List.filter_cons_of_pos (by simpa using ht), List.map_cons, List.map_cons]
      cases hv : RTree.invOf κ t with
      | none =>
        rw [List.reduceOption_cons_of_none, List.reduceOption_cons_of_none]
        exact reduceOption_map_filter_key κ ts
      | some v =>
        rw [List.reduceOption_cons_of_some, List.reduceOption_cons_of_some, reduceOption_map_filter_key κ ts]
    · rw [List.filter_cons_of_neg (by simpa using ht), List.map_cons, RTree.invOf_none t ht,
        List.reduceOption_cons_of_none]
      exact reduceOption_map_filter_key κ ts

theorem crossingsKI_key_ka (t : RTree) : ∀ b ∈ t.crossingsKI, b.1 ∈ t.keys := fun b hb =>
  crossingsKI_key_sl (κ := b.1) (v := b.2) hb

/-- **Two records whose trees have distinct keys and share a tree agree on its keys**: the same crossings, readout
leaves and passages of the key, on one program. -/
theorem Record.sideAgree_of_common {s s' : Record} (hp : s'.program = s.program)
    (hnd : (s.trees.flatMap RTree.keys).Nodup) (hnd' : (s'.trees.flatMap RTree.keys).Nodup) {T : RTree}
    (hT : T ∈ s.trees) (hT' : T ∈ s'.trees) {κ : ℕ} (hk : κ ∈ T.keys) : Record.SideAgree s s' κ := by
  have hf := trees_filter_key hnd hT hk
  have hf' := trees_filter_key hnd' hT' hk
  refine ⟨hp, fun p => ?_, fun p e => ?_, fun c => ?_⟩
  · unfold Record.crossingItems
    rw [mem_flatMap_filter_key RTree.crossingsKN Prod.fst (fun t b hb => crossingsKN_key (p := b.2) hb) _ rfl,
      hf', mem_flatMap_filter_key RTree.crossingsKN Prod.fst (fun t b hb => crossingsKN_key (p := b.2) hb) s.trees rfl,
      hf]
  · unfold Record.readoutItems
    rw [mem_flatMap_filter_key RTree.readoutsKND Prod.fst (fun t b hb => readoutsKND_key (p := b.2.1) (d := b.2.2) hb)
      _ rfl, hf', mem_flatMap_filter_key RTree.readoutsKND Prod.fst
      (fun t b hb => readoutsKND_key (p := b.2.1) (d := b.2.2) hb) s.trees rfl, hf]
  · unfold Record.sideDual Record.crossingInvs
    rw [lookup_flatMap_filter_key RTree.crossingsKI crossingsKI_key_ka κ s'.trees,
      lookup_flatMap_filter_key RTree.crossingsKI crossingsKI_key_ka κ s.trees, hf, hf']

/-- **An item of a key of a common tree reads the same string in two records** whose trees have distinct keys, on
one program. -/
theorem Record.itemWord_of_common {s s' : Record} (hp : s'.program = s.program)
    (hnd : (s.trees.flatMap RTree.keys).Nodup) (hnd' : (s'.trees.flatMap RTree.keys).Nodup) {T : RTree}
    (hT : T ∈ s.trees) (hT' : T ∈ s'.trees) {it : RItem} (hk : it.key ∈ T.keys) :
    s'.itemWord it = s.itemWord it := by
  have hf := trees_filter_key hnd hT hk
  have hf' := trees_filter_key hnd' hT' hk
  have e₁ : (s'.rtrees.map (RTree.invOf it.key)).reduceOption = (s.rtrees.map (RTree.invOf it.key)).reduceOption := by
    show (s'.trees.map _).reduceOption = (s.trees.map _).reduceOption
    rw [reduceOption_map_filter_key, hf', reduceOption_map_filter_key it.key s.trees, hf]
  rw [Record.itemWord_eq, Record.itemWord_eq, e₁, hp]

end SymPlGH.Paper.Section14Record
