module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesInsert

/-!
# The unshaded bigon on records: where the sides of a crossing stand in the readings (Theorem 14.10)

The items of the readings of a record are keyed (`ItemsKeyed`): no key and side occurs twice. So an item stands in
the entry of at most one dart (`entry_unique`), and two items of the trees that share a leg are one
(`treeItem_eq_of_leg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- In a list of lists whose flattening has no repetition under `g`, a member lies in one list only. -/
theorem idx_eq_of_mem_flatten_nodup {α β : Type} (g : α → β) {x : α} :
    ∀ (L : List (List α)), (L.flatten.map g).Nodup → ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      x ∈ L[a] → x ∈ L[b] → a = b
  | [], _, a, _, ha, _, _, _ => by simp at ha
  | l :: L, hnd, a, b, ha, hb, hxa, hxb => by
    simp only [List.flatten_cons, List.map_append, List.nodup_append] at hnd
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hxa hxb
      exact absurd rfl (hnd.2.2 (g x) (List.mem_map_of_mem hxa) (g x)
        (List.mem_map_of_mem (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hxb⟩)))
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hxa hxb
      exact absurd rfl (hnd.2.2 (g x) (List.mem_map_of_mem hxb) (g x)
        (List.mem_map_of_mem (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hxa⟩)))
    · simp only [List.getElem_cons_succ] at hxa hxb
      simp only [List.length_cons] at ha hb
      exact congrArg (· + 1) (idx_eq_of_mem_flatten_nodup g L hnd.2.1 a b (by omega) (by omega) hxa hxb)

/-- **An item stands in the entry of one dart only**: in faces with distinct darts, each with one entry per dart, and
items with distinct keys and sides, an item in the entries of two darts gives the same dart. -/
theorem entry_unique {x : RItem} :
    ∀ (F : List (List ℕ × List (List RItem) × ℕ)), (F.flatMap Prod.fst).Nodup →
      (∀ f ∈ F, f.2.1.length = f.1.length) →
      ((F.flatMap fun f => f.2.1.flatten).map fun it => (it.key, it.side)).Nodup →
      ∀ f ∈ F, ∀ g ∈ F, ∀ j₁ ∈ f.1, ∀ j₂ ∈ g.1,
        x ∈ f.2.1.getD (f.1.idxOf j₁) [] → x ∈ g.2.1.getD (g.1.idxOf j₂) [] → j₁ = j₂
  | [], _, _, _, f, hf, _, _, _, _, _, _, _, _ => by simp at hf
  | h :: F, hd, hl, hk, f, hf, g, hg, j₁, hj₁, j₂, hj₂, hx₁, hx₂ => by
    simp only [List.flatMap_cons, List.nodup_append, List.map_append] at hd hk
    have inner : ∀ {f' : List ℕ × List (List RItem) × ℕ}, f' ∈ h :: F → ∀ {j : ℕ}, j ∈ f'.1 →
        x ∈ f'.2.1.getD (f'.1.idxOf j) [] → x ∈ f'.2.1.flatten := by
      intro f' _ j hj hx
      have hlt : f'.1.idxOf j < f'.2.1.length := by
        rw [hl f' (by assumption)]; exact List.idxOf_lt_length_of_mem hj
      rw [List.getD_eq_getElem _ _ hlt] at hx
      exact List.mem_flatten.mpr ⟨_, List.getElem_mem _, hx⟩
    have inF : ∀ {f' : List ℕ × List (List RItem) × ℕ}, f' ∈ F → x ∈ f'.2.1.flatten →
        (x.key, x.side) ∈ (F.flatMap fun f => f.2.1.flatten).map fun it => (it.key, it.side) :=
      fun hf' hx => List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, hf', hx⟩)
    rcases List.mem_cons.mp hf with hfe | hf' <;> rcases List.mem_cons.mp hg with hge | hg'
    · -- both in the first face
      rw [hfe] at hx₁ hj₁
      rw [hge] at hx₂ hj₂
      have hlt₁ : h.1.idxOf j₁ < h.2.1.length := by rw [hl h List.mem_cons_self]; exact List.idxOf_lt_length_of_mem hj₁
      have hlt₂ : h.1.idxOf j₂ < h.2.1.length := by rw [hl h List.mem_cons_self]; exact List.idxOf_lt_length_of_mem hj₂
      rw [List.getD_eq_getElem _ _ hlt₁] at hx₁
      rw [List.getD_eq_getElem _ _ hlt₂] at hx₂
      have e := idx_eq_of_mem_flatten_nodup (fun it : RItem => (it.key, it.side)) h.2.1 hk.1 _ _ hlt₁ hlt₂ hx₁ hx₂
      rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hj₁),
        ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hj₂)]
      simp only [e]
    · rw [hfe] at hx₁ hj₁
      exact absurd rfl (hk.2.2 _ (List.mem_map_of_mem (inner List.mem_cons_self hj₁ hx₁)) _ (inF hg' (inner hg hj₂ hx₂)))
    · rw [hge] at hx₂ hj₂
      exact absurd rfl (hk.2.2 _ (List.mem_map_of_mem (inner List.mem_cons_self hj₂ hx₂)) _ (inF hf' (inner hf hj₁ hx₁)))
    · exact entry_unique F hd.2.1 (fun f' h' => hl f' (List.mem_cons_of_mem _ h')) hk.2.1 f hf' g hg' j₁ hj₁ j₂ hj₂
        hx₁ hx₂

end SymPlGH.Paper.Section14Record
