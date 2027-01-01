module

public import SymPlGH.Paper.Section14RecordMoveM2InvItemsCount
public import SymPlGH.Paper.Section14RecordMoveM2InvRunKeysNodup
public import SymPlGH.Paper.Section14RecordMoveM2FacesSteps

/-!
# The items after the contraction are distinct (Lemma 14.8 on records, proof of Lemma 14.23)

The items after the move are the entries of the surviving darts, before the steps of the normal form
(`Record.m2Pre`), through those steps (`m2Core_allItems`). Before the steps they are counted at most as the old items
of the surviving darts (with the rest of `R (L z)`), re-labelled, the moved interval, and the two sides of the new
crossing (`ksCount_m2Pre`). These are distinct: the old items are distinct and re-labelling keeps them apart
(`relabel_keySide_inj`); the items of the moved interval are those of trees with distinct keys (`ritems_ks_nodup`), apart
from the old items of the surviving darts by `M2IntervalItemsAt` (`hloc`); the new crossing has a fresh key. The steps
of the normal form keep the items distinct, writing a fresh key (`fuse_ks_nodup`). So the items after the move are
distinct (`m2Core_items_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-! ## Distinct items -/

theorem nodup_ks_of_count {l : List RItem} (h : ∀ v, ksCount v l ≤ 1) : (l.map RItem.kside).Nodup :=
  List.nodup_iff_count_le_one.mpr h

theorem count_ks_of_nodup {l : List RItem} (h : (l.map RItem.kside).Nodup) (v : ℕ × Option Bool) : ksCount v l ≤ 1 :=
  List.nodup_iff_count_le_one.mp h v

theorem ksCount_eq_zero {l : List RItem} {v : ℕ × Option Bool} (h : ∀ it ∈ l, it.kside ≠ v) : ksCount v l = 0 := by
  unfold ksCount
  rw [List.count_eq_zero]
  intro hm
  obtain ⟨it, hit, e⟩ := List.mem_map.mp hm
  exact h it hit e

theorem ksCount_pos {l : List RItem} {v : ℕ × Option Bool} (h : 0 < ksCount v l) : ∃ it ∈ l, it.kside = v := by
  unfold ksCount at h
  obtain ⟨it, hit, e⟩ := List.mem_map.mp (List.count_pos_iff.mp h)
  exact ⟨it, hit, e⟩

mutual
/-- **The items of a tree with distinct keys are distinct.** -/
theorem RTree.ritems_ks_nodup : ∀ t : RTree, t.keys.Nodup → (t.ritems.map RItem.kside).Nodup
  | .equality cs, h => RForest.ritems_ks_nodup cs h
  | .crossing key p _ c, h => by
    simp only [RTree.keys, List.nodup_cons] at h
    have ih := RTree.ritems_ks_nodup c h.2
    have hkey : ∀ it ∈ c.ritems, it.key ≠ key := fun it hit e => h.1 (e ▸ RTree.ritems_key_mem c it hit)
    simp only [RTree.ritems, List.map_cons, List.map_append, List.map_nil]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_append.mpr ⟨ih, List.nodup_singleton _, fun a ha b hb e => ?_⟩⟩
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨it, hit, e⟩ := List.mem_map.mp hm
        exact hkey it hit (congrArg Prod.fst e)
      · simp [RItem.kside] at hm
    · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_singleton] at hb
      subst hb
      exact hkey it hit (congrArg Prod.fst e)
  | .readout _ _ _ _, _ => by simp [RTree.ritems]
  | .corner _, _ => by simp [RTree.ritems]

/-- The items of a forest with distinct keys are distinct. -/
theorem RForest.ritems_ks_nodup : ∀ cs : RForest, cs.keys.Nodup → (cs.ritems.map RItem.kside).Nodup
  | .nil, _ => by simp [RForest.ritems]
  | .cons t rest, h => by
    simp only [RForest.keys, List.nodup_append] at h
    simp only [RForest.ritems, List.map_append, List.nodup_append]
    refine ⟨RTree.ritems_ks_nodup t h.1, RForest.ritems_ks_nodup rest h.2.1, ?_⟩
    rintro a ha b hb rfl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hb
    exact h.2.2 _ (RTree.ritems_key_mem t x hx) _ (RForest.ritems_key_mem rest y hy) (congrArg Prod.fst e).symm
end

/-- The items of a list of hanging trees with distinct keys are distinct. -/
theorem intervalItems_ks_nodup : ∀ fs : List (Bool × RTree), (kf fs).Nodup →
    ((intervalItems fs).map RItem.kside).Nodup
  | [], _ => by simp [intervalItems]
  | t :: fs, h => by
    simp only [kf, List.flatMap_cons, List.nodup_append] at h
    simp only [intervalItems, List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨RTree.ritems_ks_nodup t.2 h.1, intervalItems_ks_nodup fs h.2.1, ?_⟩
    rintro a ha b hb rfl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hb
    obtain ⟨u, hu, hyu⟩ := List.mem_flatMap.mp hy
    exact h.2.2 _ (RTree.ritems_key_mem t.2 x hx) _ (List.mem_flatMap.mpr ⟨u, hu, RTree.ritems_key_mem u.2 y hyu⟩)
      (congrArg Prod.fst e).symm

/-- The keys of the items of a list of hanging trees are keys of the trees. -/
theorem intervalItems_key {fs : List (Bool × RTree)} {it : RItem} (h : it ∈ intervalItems fs) :
    it.key ∈ intervalKeys fs := by
  obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨t, ht, RTree.ritems_key_mem t.2 it hit⟩

/-! ## Re-labelling keeps items apart -/

/-- **Re-labelling is injective on keys and sides below the bound.** -/
theorem relabel_keySide_inj (B : ℕ) (N : List ℕ) {a b : RItem} (ha : a.key < B) (hb : b.key < B)
    (e : (relabel B N a).kside = (relabel B N b).kside) : a.kside = b.kside := by
  unfold relabel at e
  unfold RItem.kside at e ⊢
  split at e <;> split at e <;> simp only [Prod.mk.injEq] at e
  · obtain ⟨e1, e2⟩ := e
    have : a.key = b.key := by omega
    rw [this]
    congr 1
    cases ha' : a.side <;> cases hb' : b.side <;> simp_all
  · omega
  · omega
  · rw [e.1, e.2]

/-- The keys after re-labelling. -/
theorem relabel_key (B : ℕ) (N : List ℕ) (a : RItem) :
    (relabel B N a).key = a.key ∨ ((relabel B N a).key = B + a.key ∧ B + a.key ∈ N) := by
  unfold relabel
  split
  · rename_i h; exact Or.inr ⟨rfl, h⟩
  · exact Or.inl rfl

end SymPlGH.Paper.Section14Record
