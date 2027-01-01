module

public import SymPlGH.Paper.Section14PlusDiscFamilyMapCost

/-! Bounding the cost of a form map by counting visits to its dependencies. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner

private theorem form_refs_cost {μ : ℕ → ℕ} {f : ℕ → List ℕ} {B : ℕ} (js : List ℕ)
    (h : ∀ j ∈ js, μ j ≤ (f j).length * B) :
    (js.map μ).sum ≤ (js.flatMap f).length * B := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, Nat.add_mul]
    exact Nat.add_le_add (h j List.mem_cons_self) (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

/-- Charge a node once per visit, before using separation to exclude repeated visits. -/
private theorem form_below_cost {r : Record} {μ : ℕ → ℕ} {B : ℕ}
    (h : DiscNodeCost r.exprs μ B) (hb : r.ExprsBackward) :
    ∀ k i, i < k → i < r.exprs.length →
      μ i ≤ (r.below k i).length * B ∧ r.below k i ⊆ List.range r.exprs.length
  | 0, i, hk, _ => by omega
  | k + 1, i, hk, hi => by
    have ih : ∀ j ∈ r.exprs[i].refs,
        μ j ≤ (r.below k j).length * B ∧ r.below k j ⊆ List.range r.exprs.length := by
      intro j hj
      have hji := hb i hi j hj
      exact form_below_cost h hb k j (by omega) (hji.trans hi)
    rw [Record.below.eq_2, List.getD_eq_getElem _ _ hi]
    constructor
    · rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact (h i _ (List.getElem?_eq_getElem hi)).trans
        (Nat.add_le_add_left (form_refs_cost _ fun j hj => (ih j hj).1) _)
    · intro j hj
      rcases List.mem_cons.mp hj with hj | hj
      · exact List.mem_range.mpr (hj.symm ▸ hi)
      · obtain ⟨a, ha, hj⟩ := List.mem_flatMap.mp hj
        exact (ih a ha).2 hj

/-- Separation makes the traversal of any form map visit each expression at most once. -/
theorem DiscNodeCost.form {r : Record} {μ : ℕ → ℕ} {B : ℕ} (h : DiscNodeCost r.exprs μ B)
    (hb : r.ExprsBackward) (hs : r.BelowSep) {fm : BVForm} (hf : fm ∈ r.forms)
    (hi : fm.map < r.exprs.length) : μ fm.map ≤ r.exprs.length * B := by
  have hn := (List.nodup_flatMap.mp hs.2.1).1 fm.map (List.mem_map.mpr ⟨fm, hf, rfl⟩)
  obtain ⟨hc, hsub⟩ := form_below_cost h hb (r.exprs.length + 1) fm.map (by omega) hi
  have hlen := hn.length_le_of_subset hsub
  rw [List.length_range] at hlen
  exact hc.trans (Nat.mul_le_mul_right _ hlen)


end SymPlGH.Paper.Section14Record
