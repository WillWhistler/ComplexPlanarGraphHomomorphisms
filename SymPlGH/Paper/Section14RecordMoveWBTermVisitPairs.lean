module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitGeom

/-!
# Consecutive members of a joined list (proof of Theorem 14.10, `The diagram`)

Two consecutive members of the join of the groups of a list lie in one group one after the other, or the first is the
last of a group and the second the first of a later group, the groups between being empty (`consecutive_flatMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {α β : Type}

/-- **Two consecutive members of a joined list.** -/
theorem consecutive_flatMap (g : α → List β) : ∀ (xs : List α) (k : ℕ), k + 1 < (xs.flatMap g).length →
    (∃ a ∈ xs, ∃ j, j + 1 < (g a).length ∧
      (xs.flatMap g)[k]? = (g a)[j]? ∧ (xs.flatMap g)[k + 1]? = (g a)[j + 1]?) ∨
    (∃ pre a mid b post, xs = pre ++ a :: mid ++ b :: post ∧ (∀ c ∈ mid, g c = []) ∧
      (xs.flatMap g)[k]? = (g a).getLast? ∧ (xs.flatMap g)[k + 1]? = (g b).head?)
  | [], k, hk => by simp at hk
  | x :: xs, k, hk => by
    simp only [List.flatMap_cons, List.length_append] at hk ⊢
    by_cases h1 : k + 1 < (g x).length
    · refine .inl ⟨x, List.mem_cons_self, k, h1, ?_, ?_⟩
      · rw [List.getElem?_append_left (by omega)]
      · rw [List.getElem?_append_left h1]
    · by_cases h2 : k < (g x).length
      · have hk' : k = (g x).length - 1 := by omega
        have hrest : (xs.flatMap g) ≠ [] := by
          intro h; rw [h] at hk; simp at hk; omega
        obtain ⟨mid, b, post, hxs, hmid, hb⟩ : ∃ mid b post, xs = mid ++ b :: post ∧ (∀ c ∈ mid, g c = []) ∧
            g b ≠ [] := by
          clear hk h1 h2 hk'
          induction xs with
          | nil => simp at hrest
          | cons y ys ih =>
            by_cases hy : g y = []
            · have : ys.flatMap g ≠ [] := by simpa [List.flatMap_cons, hy] using hrest
              obtain ⟨mid, b, post, h₁, h₂, h₃⟩ := ih this
              exact ⟨y :: mid, b, post, by simp [h₁], fun c hc => by
                rcases List.mem_cons.mp hc with rfl | hc
                · exact hy
                · exact h₂ c hc, h₃⟩
            · exact ⟨[], y, ys, rfl, by simp, hy⟩
        refine .inr ⟨[], x, mid, b, post, by simp [hxs], hmid, ?_, ?_⟩
        · rw [List.getElem?_append_left h2, List.getLast?_eq_getElem?, hk']
        · rw [List.getElem?_append_right (by omega)]
          have hmid' : mid.flatMap g = [] := List.flatMap_eq_nil_iff.mpr hmid
          simp only [hxs, List.flatMap_append, List.flatMap_cons, hmid', List.nil_append]
          rw [show k + 1 - (g x).length = 0 by omega, List.head?_eq_getElem?]
          rw [List.getElem?_append_left (List.length_pos_of_ne_nil hb)]
      · have hk2 : k - (g x).length + 1 < (xs.flatMap g).length := by omega
        rcases consecutive_flatMap g xs (k - (g x).length) hk2 with
          ⟨a, ha, j, hj, e₁, e₂⟩ | ⟨pre, a, mid, b, post, hxs, hmid, e₁, e₂⟩
        · refine .inl ⟨a, List.mem_cons_of_mem _ ha, j, hj, ?_, ?_⟩
          · rw [List.getElem?_append_right (by omega)]; exact e₁
          · rw [List.getElem?_append_right (by omega), show k + 1 - (g x).length = k - (g x).length + 1 by omega]
            exact e₂
        · refine .inr ⟨x :: pre, a, mid, b, post, by simp [hxs], hmid, ?_, ?_⟩
          · rw [List.getElem?_append_right (by omega)]; exact e₁
          · rw [List.getElem?_append_right (by omega), show k + 1 - (g x).length = k - (g x).length + 1 by omega]
            exact e₂

/-! ## Cycle lists -/

/-- **The entry before in a cycle list** is the inverse image. -/
theorem IsCycleList.rotate_pred {D : Type} {p : Equiv.Perm D} {l : List D}
    (h : SymPlGH.Decision.Even.Open.IsCycleList p l) (k : ℕ) (hk : k < l.length) :
    (l.rotate (l.length - 1))[k]'(by simp; omega) = p⁻¹ (l[k]) := by
  have hpos := h.length_pos
  rw [List.getElem_rotate, eq_comm, Equiv.Perm.inv_eq_iff_eq]
  have := h.getElem_add ((k + (l.length - 1)) % l.length) (Nat.mod_lt _ hpos) 1
  rw [pow_one] at this
  rw [this]
  congr 1
  rw [Nat.mod_add_mod, show k + (l.length - 1) + 1 = k + l.length by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hk]

/-! ## Items of the trees -/

mutual
theorem RTree.visit_ritems_node_lt {b : ℕ} : ∀ (t : RTree), t.NodesBelow b → ∀ it ∈ t.ritems, it.node < b
  | .equality cs, h, it, hit => RForest.visit_ritems_node_lt cs h it hit
  | .crossing _ p _ c, h, it, hit => by
    simp only [RTree.NodesBelow] at h
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | hit | rfl
    · exact h.1
    · exact RTree.visit_ritems_node_lt c h.2 it hit
    · exact h.1
  | .readout _ _ p _, h, it, hit => by
    simp only [RTree.ritems, List.mem_singleton] at hit
    subst hit
    simp only [RTree.NodesBelow] at h
    exact h
  | .corner _, _, it, hit => by simp [RTree.ritems] at hit
theorem RForest.visit_ritems_node_lt {b : ℕ} : ∀ (cs : RForest), cs.NodesBelow b → ∀ it ∈ cs.ritems, it.node < b
  | .nil, _, it, hit => by simp [RForest.ritems] at hit
  | .cons t rest, h, it, hit => by
    simp only [RForest.NodesBelow] at h
    simp only [RForest.ritems, List.mem_append] at hit
    rcases hit with hit | hit
    · exact RTree.visit_ritems_node_lt t h.1 it hit
    · exact RForest.visit_ritems_node_lt rest h.2 it hit
end

end SymPlGH.Paper.Section14Record
