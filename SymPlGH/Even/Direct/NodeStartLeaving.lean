module

public import SymPlGH.Even.Direct.RegionStepLabels

/-!
# A node starts strands at its leaving letters only

Lemma 14.34 (a strand starts at a leg of a node, where it leaves the node).

A place among the starts of a node (`nodeStartsAt`) is a place of one of its ports at which the labelled segment
leaves the node (`mem_nodeStartsAt_leaving`), when every port carries as many labelled segments as places: for a
coupon node through the pairing of its places with its segments, for an owner through the positions of the
concatenated places and segments of its ports (`exists_getElem?_flatMap_pair`). The length condition is needed at
the owners only (`ReplayTable.mem_nodeStartsAt_leaving_of_owners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **Two concatenations of lists of equal lengths read one member at every position.** -/
theorem exists_getElem?_flatMap_pair {α β γ : Type} (f : γ → List α) (g : γ → List β) :
    ∀ (l : List γ), (∀ q ∈ l, (f q).length = (g q).length) → ∀ (j : ℕ) (x : α) (y : β),
      (l.flatMap f)[j]? = some x → (l.flatMap g)[j]? = some y →
        ∃ q ∈ l, ∃ i : ℕ, (f q)[i]? = some x ∧ (g q)[i]? = some y
  | [], _, j, x, y, hx, _ => by simp at hx
  | q :: l, hlen, j, x, y, hx, hy => by
      rw [List.flatMap_cons] at hx hy
      have hq := hlen q List.mem_cons_self
      by_cases hj : j < (f q).length
      · rw [List.getElem?_append_left hj] at hx
        rw [List.getElem?_append_left (by rw [← hq]; exact hj)] at hy
        exact ⟨q, List.mem_cons_self, j, hx, hy⟩
      · rw [List.getElem?_append_right (by omega)] at hx
        rw [List.getElem?_append_right (by omega), ← hq] at hy
        obtain ⟨q', hq', i, h₁, h₂⟩ := exists_getElem?_flatMap_pair f g l
          (fun q' h' => hlen q' (List.mem_cons_of_mem _ h')) _ x y hx hy
        exact ⟨q', List.mem_cons_of_mem _ hq', i, h₁, h₂⟩

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

namespace ReplayTable

/-- **A node starts strands only at its leaving letters**, read with the lengths of the ports of an owner only: a coupon
node zips its places with its labelled segments. -/
theorem mem_nodeStartsAt_leaving_of_owners {p : MacroState} {v : MacroVertex}
    (hlen : ∀ recipe, v.1 = .inr recipe → ∀ q ∈ v.2, (portPlaces p q).length = (portLabels p q).length)
    {x : ℕ × ℕ} (hx : x ∈ nodeStartsAt T listOne tsrc p v) :
    ∃ q ∈ v.2, ∃ i : ℕ, ∃ z : LabelSeg, (portPlaces p q)[i]? = some x ∧ (portLabels p q)[i]? = some z ∧
      z.2.2 = true := by
  obtain ⟨v₁, ports⟩ := v
  cases v₁ with
  | inl l =>
      simp only [nodeStartsAt] at hx
      split_ifs at hx
      · exact absurd hx List.not_mem_nil
      · obtain ⟨q, hq, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨⟨z₁, z₂⟩, hz, hzx⟩ := List.mem_filterMap.mp hx
        split_ifs at hzx with hdir
        obtain rfl := Option.some.inj hzx
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hz
        rw [List.getElem?_zip_eq_some] at hi
        exact ⟨q, hq, i, z₂, hi.1, hi.2, hdir⟩
  | inr recipe =>
      simp only [nodeStartsAt] at hx
      obtain ⟨j, hj, hjx⟩ := List.mem_filterMap.mp hx
      have hcond := (List.mem_filter.mp hj).2
      simp only [decide_eq_true_eq] at hcond
      obtain ⟨z, hz, hdir⟩ := Option.map_eq_some_iff.mp hcond.1
      obtain ⟨q, hq, i, h₁, h₂⟩ :=
        exists_getElem?_flatMap_pair (portPlaces p) (portLabels p) ports (hlen recipe rfl) j x z hjx hz
      exact ⟨q, hq, i, z, h₁, h₂, hdir⟩

end ReplayTable

/-- **A node starts strands only at its leaving letters** (for Lemma 14.13): a place among its
starts is a place of one of its
ports at which the labelled segment leaves the node, when its ports carry as many labelled segments as places. -/
theorem mem_nodeStartsAt_leaving {p : MacroState} {v : MacroVertex}
    (hlen : ∀ q ∈ v.2, (portPlaces p q).length = (portLabels p q).length) {x : ℕ × ℕ}
    (hx : x ∈ nodeStartsAt T listOne tsrc p v) :
    ∃ q ∈ v.2, ∃ i : ℕ, ∃ z : LabelSeg, (portPlaces p q)[i]? = some x ∧ (portLabels p q)[i]? = some z ∧
      z.2.2 = true :=
  ReplayTable.mem_nodeStartsAt_leaving_of_owners T listOne tsrc (fun _ _ => hlen) hx

end SymPlGH.Record.Direct
