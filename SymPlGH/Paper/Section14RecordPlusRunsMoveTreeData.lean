module

public import SymPlGH.Paper.Section14RecordMoveM2FacesPerm
public import SymPlGH.Paper.Section14RecordPlusRuns

/-!
# The crossings and readout leaves of a re-rooted tree

The crossings of a tree, with key, node and passage (`RTree.crossData`), give its crossings with their nodes
(`crossingsKN_eq`) and with their passages (`crossingsKI_eq`). Re-rooting a tree at a corner leaf (`RTree.rerootIn`)
keeps its crossings and readout leaves and those of the tree attached at the old root leg: a crossing on the path
to the leaf goes to the key `b + key` with the inverse passage (`crossData_rerootIn_perm`); the readout leaves stay
(`readoutsKND_rerootIn_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

mutual
/-- **The crossings of a tree**: key, node and passage. -/
def RTree.crossData : RTree → List (ℕ × ℕ × Bool)
  | .equality cs => cs.crossData
  | .crossing key p inv c => (key, p, inv) :: c.crossData
  | .readout _ _ _ _ => []
  | .corner _ => []

/-- The crossings of a forest: key, node and passage. -/
def RForest.crossData : RForest → List (ℕ × ℕ × Bool)
  | .nil => []
  | .cons t rest => t.crossData ++ rest.crossData
end

mutual
theorem RTree.crossingsKN_eq : ∀ t : RTree, t.crossingsKN = t.crossData.map fun c => (c.1, c.2.1)
  | .equality cs => by simp only [RTree.crossingsKN, RTree.crossData]; exact RForest.crossingsKN_eq cs
  | .crossing key p inv c => by simp [RTree.crossingsKN, RTree.crossData, RTree.crossingsKN_eq c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.crossingsKN_eq : ∀ cs : RForest, cs.crossingsKN = cs.crossData.map fun c => (c.1, c.2.1)
  | .nil => rfl
  | .cons t rest => by
      simp [RForest.crossingsKN, RForest.crossData, RTree.crossingsKN_eq t, RForest.crossingsKN_eq rest]
end

mutual
theorem RTree.crossingsKI_eq : ∀ t : RTree, t.crossingsKI = t.crossData.map fun c => (c.1, c.2.2)
  | .equality cs => by simp only [RTree.crossingsKI, RTree.crossData]; exact RForest.crossingsKI_eq cs
  | .crossing key p inv c => by simp [RTree.crossingsKI, RTree.crossData, RTree.crossingsKI_eq c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.crossingsKI_eq : ∀ cs : RForest, cs.crossingsKI = cs.crossData.map fun c => (c.1, c.2.2)
  | .nil => rfl
  | .cons t rest => by
      simp [RForest.crossingsKI, RForest.crossData, RTree.crossingsKI_eq t, RForest.crossingsKI_eq rest]
end

mutual
theorem RTree.key_mem_of_crossData : ∀ t : RTree, ∀ c ∈ t.crossData, c.1 ∈ t.keys
  | .equality cs, c, h => RForest.key_mem_of_crossData cs c h
  | .crossing key p inv t, c, h => by
      simp only [RTree.crossData, List.mem_cons] at h
      rcases h with rfl | h
      · simp [RTree.keys]
      · simp [RTree.keys, RTree.key_mem_of_crossData t c h]
  | .readout _ _ _ _, c, h => by simp [RTree.crossData] at h
  | .corner _, c, h => by simp [RTree.crossData] at h

theorem RForest.key_mem_of_crossData : ∀ cs : RForest, ∀ c ∈ cs.crossData, c.1 ∈ cs.keys
  | .nil, c, h => by simp [RForest.crossData] at h
  | .cons t rest, c, h => by
      simp only [RForest.crossData, List.mem_append] at h
      simp only [RForest.keys, List.mem_append]
      rcases h with h | h
      · exact Or.inl (RTree.key_mem_of_crossData t c h)
      · exact Or.inr (RForest.key_mem_of_crossData rest c h)
end

mutual
theorem RTree.key_mem_of_readouts : ∀ t : RTree, ∀ c ∈ t.readoutsKND, c.1 ∈ t.keys
  | .equality cs, c, h => RForest.key_mem_of_readouts cs c h
  | .crossing key p inv t, c, h => by
      simp only [RTree.readoutsKND] at h
      simp [RTree.keys, RTree.key_mem_of_readouts t c h]
  | .readout key _ _ _, c, h => by
      simp only [RTree.readoutsKND, List.mem_singleton] at h; subst h; simp [RTree.keys]
  | .corner _, c, h => by simp [RTree.readoutsKND] at h

theorem RForest.key_mem_of_readouts : ∀ cs : RForest, ∀ c ∈ cs.readoutsKND, c.1 ∈ cs.keys
  | .nil, c, h => by simp [RForest.readoutsKND] at h
  | .cons t rest, c, h => by
      simp only [RForest.readoutsKND, List.mem_append] at h
      simp only [RForest.keys, List.mem_append]
      rcases h with h | h
      · exact Or.inl (RTree.key_mem_of_readouts t c h)
      · exact Or.inr (RForest.key_mem_of_readouts rest c h)
end

theorem RForest.crossData_ofTrees : ∀ ts : List RTree, (RForest.ofTrees ts).crossData = ts.flatMap RTree.crossData
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.crossData, RForest.crossData_ofTrees ts]

theorem RForest.crossData_trees : ∀ cs : RForest, cs.trees.flatMap RTree.crossData = cs.crossData
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.crossData, RForest.crossData_trees rest]

theorem RForest.readouts_ofTrees : ∀ ts : List RTree, (RForest.ofTrees ts).readoutsKND = ts.flatMap RTree.readoutsKND
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.readoutsKND, RForest.readouts_ofTrees ts]

theorem RForest.readouts_trees : ∀ cs : RForest, cs.trees.flatMap RTree.readoutsKND = cs.readoutsKND
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.readoutsKND, RForest.readouts_trees rest]

/-- **A crossing flipped onto the key `b + key`** when its key is on the path `S`. -/
def crossFlip (b : ℕ) (S : List ℕ) (c : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  if c.1 ∈ S then (b + c.1, c.2.1, !c.2.2) else c

theorem map_crossFlip_of_not {b : ℕ} {S : List ℕ} {l : List (ℕ × ℕ × Bool)} (h : ∀ c ∈ l, c.1 ∉ S) :
    l.map (crossFlip b S) = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun c hc => by simp [crossFlip, h c hc]

mutual
/-- **The crossings of a re-rooted tree**: those of the attached tree, and those of the tree, flipped on the path. -/
theorem RTree.crossData_rerootIn_perm (b k : ℕ) : ∀ (t H : RTree), k ∈ t.cornerNames → t.keys.Nodup →
    (t.rerootIn b k H).crossData.Perm (H.crossData ++ t.crossData.map (crossFlip b (t.pathKeys k)))
  | .equality cs, H, hk, hn => by
    have := RForest.crossData_rerootIn_perm b k cs H [] (by simpa [RTree.cornerNames] using hk)
      (by simpa [RTree.keys] using hn)
    simpa [RTree.rerootIn, RTree.crossData, RTree.pathKeys] using this
  | .crossing key p inv c, H, hk, hn => by
    simp only [RTree.keys, List.nodup_cons] at hn
    have ih := RTree.crossData_rerootIn_perm b k c (.crossing (b + key) p (!inv) H)
      (by simpa [RTree.cornerNames] using hk) hn.2
    simp only [RTree.rerootIn, RTree.crossData, RTree.pathKeys]
    refine ih.trans ?_
    have hc : c.crossData.map (crossFlip b (c.pathKeys k)) = c.crossData.map (crossFlip b (key :: c.pathKeys k)) := by
      refine List.map_congr_left fun x hx => ?_
      have hne : x.1 ≠ key := fun e => hn.1 (e ▸ RTree.key_mem_of_crossData c x hx)
      simp [crossFlip, hne]
    rw [hc]
    simp only [List.map_cons, crossFlip, List.mem_cons, true_or, if_true, List.cons_append]
    exact List.perm_middle.symm
  | .readout _ _ _ _, H, hk, _ => by simp [RTree.cornerNames] at hk
  | .corner _, H, _, _ => by simp [RTree.rerootIn, RTree.crossData]

theorem RForest.crossData_rerootIn_perm (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree),
    k ∈ cs.cornerNames → cs.keys.Nodup →
    (RForest.rerootIn b k cs H pre).crossData.Perm
      (H.crossData ++ pre.flatMap RTree.crossData ++ cs.crossData.map (crossFlip b (cs.pathKeys k)))
  | .nil, _, _, hk, _ => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk, hn => by
    simp only [RForest.keys] at hn
    have hdis := (List.nodup_append.mp hn).2.2
    simp only [RForest.rerootIn, RForest.pathKeys, RForest.crossData, List.map_append]
    split_ifs with hkt
    · have ih := RTree.crossData_rerootIn_perm b k t
        (.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse))) hkt (List.nodup_append.mp hn).1
      refine ih.trans ?_
      have hr : rest.crossData.map (crossFlip b (t.pathKeys k)) = rest.crossData :=
        map_crossFlip_of_not fun c hc h =>
          hdis _ (RTree.pathKeys_sub k t _ h) _ (RForest.key_mem_of_crossData rest c hc) rfl
      rw [hr]
      simp only [RTree.crossData, RForest.crossData_ofTrees, List.flatMap_append, List.flatMap_cons,
        RForest.crossData_trees]
      classical
      exact List.perm_iff_count.mpr fun a => by
        simp only [List.count_append, List.count_flatMap, List.map_reverse, List.sum_reverse]
        omega
    · have hkr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk
        exact hk.resolve_left hkt
      have ih := RForest.crossData_rerootIn_perm b k rest H (t :: pre) hkr (List.nodup_append.mp hn).2.1
      refine ih.trans ?_
      have ht : t.crossData.map (crossFlip b (rest.pathKeys k)) = t.crossData :=
        map_crossFlip_of_not fun c hc h =>
          hdis _ (RTree.key_mem_of_crossData t c hc) _ (RForest.pathKeys_sub k rest _ h) rfl
      rw [ht]
      classical
      exact List.perm_iff_count.mpr fun a => by
        simp only [List.count_append, List.flatMap_cons]
        omega
end

mutual
/-- **The readout leaves of a re-rooted tree** are those of the attached tree and those of the tree. -/
theorem RTree.readoutsKND_rerootIn_perm (b k : ℕ) : ∀ (t H : RTree), k ∈ t.cornerNames →
    (t.rerootIn b k H).readoutsKND.Perm (H.readoutsKND ++ t.readoutsKND)
  | .equality cs, H, hk => by
    have := RForest.readoutsKND_rerootIn_perm b k cs H [] (by simpa [RTree.cornerNames] using hk)
    simpa [RTree.rerootIn, RTree.readoutsKND] using this
  | .crossing key p inv c, H, hk => by
    have ih := RTree.readoutsKND_rerootIn_perm b k c (.crossing (b + key) p (!inv) H)
      (by simpa [RTree.cornerNames] using hk)
    simpa [RTree.rerootIn, RTree.readoutsKND] using ih
  | .readout _ _ _ _, H, hk => by simp [RTree.cornerNames] at hk
  | .corner _, H, _ => by simp [RTree.rerootIn, RTree.readoutsKND]

theorem RForest.readoutsKND_rerootIn_perm (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree),
    k ∈ cs.cornerNames →
    (RForest.rerootIn b k cs H pre).readoutsKND.Perm (H.readoutsKND ++ pre.flatMap RTree.readoutsKND ++ cs.readoutsKND)
  | .nil, _, _, hk => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk => by
    simp only [RForest.rerootIn, RForest.readoutsKND]
    split_ifs with hkt
    · have ih := RTree.readoutsKND_rerootIn_perm b k t
        (.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse))) hkt
      refine ih.trans ?_
      simp only [RTree.readoutsKND, RForest.readouts_ofTrees, List.flatMap_append, List.flatMap_cons,
        RForest.readouts_trees]
      classical
      exact List.perm_iff_count.mpr fun a => by
        simp only [List.count_append, List.count_flatMap, List.map_reverse, List.sum_reverse]
        omega
    · have hkr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk
        exact hk.resolve_left hkt
      have ih := RForest.readoutsKND_rerootIn_perm b k rest H (t :: pre) hkr
      refine ih.trans ?_
      classical
      exact List.perm_iff_count.mpr fun a => by
        simp only [List.count_append, List.flatMap_cons]
        omega
end

end SymPlGH.Paper.Section14Record
