module

public import SymPlGH.Paper.Section14RecordMoveM2FacesPath

/-!
# The items of a re-rooted tree, all of them (Lemma 14.8)

Re-rooting a tree at a corner leaf (`RTree.rerootIn`) moves its items: the items of the attached tree, then the items
of the tree, those of the crossings on the path flipped onto `b + key` (`RItem.pathFlip`), up to order
(`RTree.ritems_rerootIn_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

attribute [local instance] Classical.propDecidable in
/-- Permutations of concatenated blocks, by counting. -/
theorem perm_of_counts {l l' : List RItem} (h : ∀ a : RItem, l.count a = l'.count a) : l.Perm l' :=
  List.perm_iff_count.mpr h

/-- An item flipped onto `b + key` when its key is one of `P`. -/
def RItem.pathFlip (b : ℕ) (P : List ℕ) (it : RItem) : RItem := if it.key ∈ P then it.flipTo b else it

theorem RItem.pathFlip_of_not {b : ℕ} {P : List ℕ} {it : RItem} (h : it.key ∉ P) : it.pathFlip b P = it := by
  simp [RItem.pathFlip, h]

theorem map_pathFlip_of_not {b : ℕ} {P : List ℕ} {l : List RItem} (h : ∀ it ∈ l, it.key ∉ P) :
    l.map (RItem.pathFlip b P) = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun it hit => RItem.pathFlip_of_not (h it hit)

mutual
/-- **The items of a re-rooted tree** are those of the attached tree and those of the tree, flipped on the path. -/
theorem RTree.ritems_rerootIn_perm (b k : ℕ) : ∀ (t H : RTree), k ∈ t.cornerNames → t.keys.Nodup →
    (t.rerootIn b k H).ritems.Perm (H.ritems ++ t.ritems.map (RItem.pathFlip b (t.pathKeys k)))
  | .equality cs, H, hk, hn => by
    have := RForest.ritems_rerootIn_perm b k cs H [] (by simpa [RTree.cornerNames] using hk)
      (by simpa [RTree.keys] using hn)
    simpa [RTree.rerootIn, RTree.ritems, RTree.pathKeys] using this
  | .crossing key p inv c, H, hk, hn => by
    simp only [RTree.keys, List.nodup_cons] at hn
    have ih := RTree.ritems_rerootIn_perm b k c (.crossing (b + key) p (!inv) H)
      (by simpa [RTree.cornerNames] using hk) hn.2
    simp only [RTree.rerootIn, RTree.ritems, RTree.pathKeys]
    refine ih.trans ?_
    have hc : c.ritems.map (RItem.pathFlip b (c.pathKeys k)) = c.ritems.map (RItem.pathFlip b (key :: c.pathKeys k)) := by
      refine List.map_congr_left fun it hit => ?_
      have hne : it.key ≠ key := fun e => hn.1 (e ▸ RTree.key_mem_of_ritems_path c it hit)
      simp [RItem.pathFlip, hne]
    rw [hc]
    simp only [List.map_cons, List.map_append, List.map_nil, RItem.pathFlip, List.mem_cons, true_or, if_true,
      RItem.flipTo, Option.map_some, Bool.not_false, Bool.not_true]
    classical
    exact perm_of_counts fun a => by
      simp only [RTree.ritems, List.count_append, List.count_cons, List.count_nil, List.cons_append,
        List.nil_append]
      omega
  | .readout _ _ _ _, H, hk, _ => by simp [RTree.cornerNames] at hk
  | .corner _, H, _, _ => by simp [RTree.rerootIn, RTree.ritems, RTree.pathKeys, RItem.pathFlip]

/-- The items of a re-rooted forest, the trees `pre` before the leaf already passed. -/
theorem RForest.ritems_rerootIn_perm (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree),
    k ∈ cs.cornerNames → cs.keys.Nodup →
    (RForest.rerootIn b k cs H pre).ritems.Perm
      (H.ritems ++ pre.flatMap RTree.ritems ++ cs.ritems.map (RItem.pathFlip b (cs.pathKeys k)))
  | .nil, _, _, hk, _ => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk, hn => by
    simp only [RForest.keys] at hn
    have hdis := (List.nodup_append.mp hn).2.2
    simp only [RForest.rerootIn, RForest.pathKeys, RForest.ritems, List.map_append]
    split_ifs with hkt
    · have ih := RTree.ritems_rerootIn_perm b k t
        (.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse))) hkt (List.nodup_append.mp hn).1
      refine ih.trans ?_
      have hr : rest.ritems.map (RItem.pathFlip b (t.pathKeys k)) = rest.ritems :=
        map_pathFlip_of_not fun it hit h =>
          hdis _ (RTree.pathKeys_sub k t _ h) _ (RForest.key_mem_of_ritems_path rest it hit) rfl
      rw [hr]
      simp only [RTree.ritems, RForest.ritems_ofTrees, List.flatMap_append, List.flatMap_cons,
        RForest.ritems_trees]
      classical
      exact perm_of_counts fun a => by
        simp only [List.count_append, List.count_flatMap, List.map_reverse, List.sum_reverse]
        omega
    · have hkr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk
        exact hk.resolve_left hkt
      have ih := RForest.ritems_rerootIn_perm b k rest H (t :: pre) hkr (List.nodup_append.mp hn).2.1
      refine ih.trans ?_
      have ht : t.ritems.map (RItem.pathFlip b (rest.pathKeys k)) = t.ritems :=
        map_pathFlip_of_not fun it hit h =>
          hdis _ (RTree.key_mem_of_ritems_path t it hit) _ (RForest.pathKeys_sub k rest _ h) rfl
      rw [ht]
      classical
      exact perm_of_counts fun a => by
        simp only [List.count_append, List.flatMap_cons]
        omega
end

end SymPlGH.Paper.Section14Record
