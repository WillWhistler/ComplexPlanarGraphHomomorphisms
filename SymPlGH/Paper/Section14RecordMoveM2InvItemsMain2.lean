module

public import SymPlGH.Paper.Section14RecordMoveM2InvItemsMain

/-!
# The items after the contraction are distinct: the old items and the steps (proof of Lemma 14.23)

The old items of the surviving darts are counted at most as the old items (`ksCount_m2OldKept`); re-labelled they
stay distinct (`m2OldKept_relab_nodup`). With the moved interval apart from them (`hloc`) and the new crossing
fresh, the entries before the steps are distinct (`m2Pre_nodup`), and the steps keep them distinct
(`fuse_merge_nodup`, `fuse_absorb_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-- **The old items of the surviving darts are counted at most as the old items.** -/
theorem ksCount_m2OldKept (hI : RunInvCore K r) (v : ℕ × Option Bool) :
    ksCount v (r.m2OldKept d) ≤ ksCount v r.allItems := by
  unfold Record.m2OldKept Record.allItems
  rw [ksCount_flatMap_eq_sum, ksCount_flatMap_eq_sum]
  refine List.sum_le_sum fun f hf => ?_
  have hnd : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
  have hlen := hI.facesNodup.2.2 f hf
  rw [← map_faceItems_entries hnd hlen, flatten_map_eq, ksCount_append]
  split
  · by_cases hrc : r.graph.R (r.graph.L (r.m2z d)) ∈ f.1
    · have hk : r.graph.m2Keep (r.m2z d) (r.graph.R (r.graph.L (r.m2z d))) = false := by
        cases hc : r.graph.m2Keep (r.m2z d) (r.graph.R (r.graph.L (r.m2z d)))
        · rfl
        · rw [DartCode.m2Keep_iff] at hc; exact absurd rfl hc.2.2.2
      have a1 := ksCount_filter_add (g := faceItems f) v (r.graph.m2Keep (r.m2z d)) f.1 hnd _ hrc hk
      have a2 := ksCount_drop_le v (r.stretchItems (r.graph.L (r.m2z d))).length
        (faceItems f (r.graph.R (r.graph.L (r.m2z d))))
      omega
    · rw [faceItems_of_not_mem hlen hrc]
      simp only [List.drop_nil, ksCount_nil, Nat.add_zero]
      exact ksCount_filter_le v _ f.1
  · simp only [ksCount_nil, Nat.add_zero]
    exact ksCount_filter_le v _ f.1

/-- The old items of the surviving darts are old items. -/
theorem mem_m2OldKept {it : RItem} (h : it ∈ r.m2OldKept d) : it ∈ r.allItems := by
  unfold Record.m2OldKept at h
  obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h
  unfold Record.allItems
  refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
  have sub : ∀ j, ∀ x ∈ faceItems f j, x ∈ f.2.1.flatten := by
    intro j x hx
    unfold faceItems at hx
    by_cases hj : f.1.idxOf j < f.2.1.length
    · rw [List.getD_eq_getElem _ _ hj] at hx
      exact List.mem_flatten.mpr ⟨_, List.getElem_mem hj, hx⟩
    · rw [List.getD_eq_default _ _ (by omega)] at hx; simp at hx
  rcases List.mem_append.mp h with h | h
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp h
    exact sub j _ hj
  · split at h
    · exact sub _ _ (List.mem_of_mem_drop h)
    · simp at h

/-- The keys of the old items lie below the bound. -/
theorem allItems_key_lt {it : RItem} (h : it ∈ r.allItems) : it.key < r.keyBound := by
  refine lt_keyBound_of_mem r ?_
  simp only [Record.usedKeys, List.mem_append, List.mem_map]
  exact Or.inr ⟨it, h, rfl⟩

theorem map_ks_nodup_of_inj (g : RItem → RItem) : ∀ (l : List RItem), (l.map RItem.kside).Nodup →
    (∀ a ∈ l, ∀ b ∈ l, (g a).kside = (g b).kside → a.kside = b.kside) → ((l.map g).map RItem.kside).Nodup
  | [], _, _ => by simp
  | x :: l, h, hg => by
    rw [List.map_cons, List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, map_ks_nodup_of_inj g l h.2 fun a ha b hb => hg a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb)⟩
    rintro ⟨y, ⟨z, hz, rfl⟩, e⟩
    exact h.1 (List.mem_map.mpr ⟨z, hz, (hg z (List.mem_cons_of_mem _ hz) x List.mem_cons_self e).trans rfl⟩)

/-- **The old items of the surviving darts, re-labelled, are distinct.** -/
theorem m2OldKept_relab_nodup (hI : RunInvCore K r) : (((r.m2OldKept d).map (r.m2RelabItem d)).map RItem.kside).Nodup := by
  refine map_ks_nodup_of_inj _ _ (nodup_ks_of_count fun v => (ksCount_m2OldKept hI v).trans
    (count_ks_of_nodup hI.keyed.1 v)) fun a ha b hb e => ?_
  exact relabel_keySide_inj _ _ (allItems_key_lt (mem_m2OldKept ha)) (allItems_key_lt (mem_m2OldKept hb)) e

end SymPlGH.Paper.Section14Record
