module

public import SymPlGH.Paper.Section14RecordMoveWBDarts
public import SymPlGH.Paper.Section14RecordPlusClose

/-!
# A tree of a record re-rooted at one of its corner leaves (Theorem 14.10)

Before the unshaded bigon the trees of its two vertices are seen from the corners that survive the move. On a tree
of the diagram this is `CTree.rerootIn`: the tree seen from the leaf `k`, the old root side attached at the place
of the leaf; a strip on the path from the root to `k` is then read from its other side, through the dual word.

On a tree of a record (`RTree.rerootIn`) a crossing on that path becomes the crossing by the same node with the
inverse passage, under the key `b + key` for a bound `b` above all keys, whose near side is the old far side and
whose far side is the old near side. With the naming `rerootNaming nm b`, which agrees with `nm` below `b` and names
the sides of `b + key` by the exchanged sides of `key`, the tree of the diagram of the re-rooted tree is the
re-rooted tree of the diagram (`RTree.toCTree_rerootIn`). No node of the program is written.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Forests from lists -/

/-- The forest of a list of trees. -/
def RForest.ofTrees : List RTree → RForest
  | [] => .nil
  | t :: ts => .cons t (RForest.ofTrees ts)

/-- The trees of a forest, in order. -/
def RForest.trees : RForest → List RTree
  | .nil => []
  | .cons t rest => t :: rest.trees

theorem RForest.toCForest_ofTrees (ws : WordProgram) (nm : Naming) :
    ∀ ts : List RTree, (RForest.ofTrees ts).toCForest ws nm = CForest.ofList (ts.map fun t => t.toCTree ws nm)
  | [] => rfl
  | t :: ts => by
    simp only [RForest.ofTrees, RForest.toCForest, List.map_cons, CForest.ofList,
      RForest.toCForest_ofTrees ws nm ts]

theorem RForest.toList_toCForest (ws : WordProgram) (nm : Naming) :
    ∀ cs : RForest, (cs.toCForest ws nm).toList = cs.trees.map fun t => t.toCTree ws nm
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.toCForest, CForest.toList, RForest.trees, List.map_cons,
      RForest.toList_toCForest ws nm rest]

theorem RForest.mem_keys_of_mem_trees {κ : ℕ} : ∀ {cs : RForest} {t : RTree}, t ∈ cs.trees → κ ∈ t.keys →
    κ ∈ cs.keys
  | .nil, _, ht, _ => by simp [RForest.trees] at ht
  | .cons u rest, t, ht, hκ => by
    simp only [RForest.trees, List.mem_cons] at ht
    simp only [RForest.keys, List.mem_append]
    rcases ht with rfl | ht
    · exact .inl hκ
    · exact .inr (RForest.mem_keys_of_mem_trees ht hκ)

/-! ## Corner names -/

mutual
/-- The names of the corner leaves of a tree, in contour order. -/
def RTree.cornerNames : RTree → List ℕ
  | .equality cs => cs.cornerNames
  | .crossing _ _ _ c => c.cornerNames
  | .readout _ _ _ _ => []
  | .corner c => [c]

/-- The names of the corner leaves of a forest, in contour order. -/
def RForest.cornerNames : RForest → List ℕ
  | .nil => []
  | .cons t rest => t.cornerNames ++ rest.cornerNames
end

theorem readoutC_leaves (nm : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (start len : ℕ), (readoutC nm key k Xs start len).leaves = []
  | [], _, _ => by simp [readoutC, CTree.leaves]
  | X :: Xs, start, len => by
    simp only [readoutC, CTree.leaves]
    exact readoutC_leaves nm key k Xs _ _

mutual
/-- The leaves of the tree of the diagram are the corner leaves of the tree of the record. -/
theorem RTree.leaves_toCTree (ws : WordProgram) (nm : Naming) :
    ∀ t : RTree, (t.toCTree ws nm).leaves = t.cornerNames
  | .equality cs => by
    simp only [RTree.toCTree, CTree.leaves, RTree.cornerNames]
    exact RForest.leaves_toCForest ws nm cs
  | .crossing _ _ _ c => by
    simp only [RTree.toCTree, CTree.leaves, RTree.cornerNames]
    exact RTree.leaves_toCTree ws nm c
  | .readout _ _ _ _ => by
    simp only [RTree.toCTree, RTree.cornerNames]
    exact readoutC_leaves _ _ _ _ _ _
  | .corner _ => rfl

/-- The leaves of the forest of the diagram are the corner leaves of the forest of the record. -/
theorem RForest.leaves_toCForest (ws : WordProgram) (nm : Naming) :
    ∀ cs : RForest, (cs.toCForest ws nm).leaves = cs.cornerNames
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.toCForest, CForest.leaves, RForest.cornerNames]
    rw [RTree.leaves_toCTree ws nm t, RForest.leaves_toCForest ws nm rest]
end

/-! ## Namings that agree on the keys of a tree -/

mutual
/-- **The tree of the diagram reads the naming only at the keys of the tree.** -/
theorem RTree.toCTree_congr (ws : WordProgram) (nm nm' : Naming) :
    ∀ t : RTree, (∀ κ ∈ t.keys, nm' κ = nm κ) → t.toCTree ws nm' = t.toCTree ws nm
  | .equality cs, h => by
    simp only [RTree.toCTree]
    rw [RForest.toCForest_congr ws nm nm' cs (by simpa [RTree.keys] using h)]
  | .crossing key p inv c, h => by
    have hk : nm' key = nm key := h key (by simp [RTree.keys])
    have hc : ∀ κ ∈ c.keys, nm' κ = nm κ := fun κ hκ => h κ (by simp [RTree.keys, hκ])
    simp only [RTree.toCTree, names, hk, RTree.toCTree_congr ws nm nm' c hc]
  | .readout key k p d, h => by
    have hk : nm' key = nm key := h key (by simp [RTree.keys])
    simp only [RTree.toCTree]
    exact readoutC_congr nm nm' key k (fun i => by rw [hk]) _ _ _
  | .corner _, _ => rfl

/-- The forest of the diagram reads the naming only at the keys of the forest. -/
theorem RForest.toCForest_congr (ws : WordProgram) (nm nm' : Naming) :
    ∀ cs : RForest, (∀ κ ∈ cs.keys, nm' κ = nm κ) → cs.toCForest ws nm' = cs.toCForest ws nm
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [RForest.toCForest]
    rw [RTree.toCTree_congr ws nm nm' t fun κ hκ => h κ (by simp [RForest.keys, hκ]),
      RForest.toCForest_congr ws nm nm' rest fun κ hκ => h κ (by simp [RForest.keys, hκ])]
end

/-! ## Re-rooting -/

mutual
/-- **Re-root a tree of a record at the corner leaf `k`, attaching `H` at the old root leg**: a crossing on the path
becomes the crossing by the same node with the inverse passage, under the key `b + key`. -/
def RTree.rerootIn (b k : ℕ) : RTree → RTree → RTree
  | .equality cs, H => RForest.rerootIn b k cs H []
  | .crossing key p inv c, H => RTree.rerootIn b k c (.crossing (b + key) p (!inv) H)
  | .readout _ _ _ _, H => H
  | .corner _, H => H

/-- Re-rooting at an equality tensor with the further legs `cs`, the legs `pre` before them already passed. -/
def RForest.rerootIn (b k : ℕ) : RForest → RTree → List RTree → RTree
  | .nil, H, _ => H
  | .cons t rest, H, pre =>
    if k ∈ t.cornerNames then RTree.rerootIn b k t (.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse)))
    else RForest.rerootIn b k rest H (t :: pre)
end

/-- The naming after re-rooting below the bound `b`: the keys `b + key` name the exchanged sides of `key`. -/
def rerootNaming (nm : Naming) (b : ℕ) : Naming := fun κ s i =>
  if b ≤ κ then (if s = nearSide then nm (κ - b) farSide i else if s = farSide then nm (κ - b) nearSide i
    else nm (κ - b) s i)
  else nm κ s i

theorem rerootNaming_lt (nm : Naming) {b κ : ℕ} (h : κ < b) : rerootNaming nm b κ = nm κ := by
  funext s i
  simp [rerootNaming, Nat.not_le.mpr h]

theorem rerootNaming_near (nm : Naming) (b key i : ℕ) :
    rerootNaming nm b (b + key) nearSide i = nm key farSide i := by
  simp [rerootNaming]

theorem rerootNaming_far (nm : Naming) (b key i : ℕ) :
    rerootNaming nm b (b + key) farSide i = nm key nearSide i := by
  simp [rerootNaming, nearSide, farSide]

theorem crossWord_not (ws : WordProgram) (p : ℕ) (inv : Bool) :
    crossWord ws p (!inv) = WordNode.dualWord (crossWord ws p inv) := by
  cases inv <;> simp [crossWord, dualWord_dualWord]

theorem toCTree_crossing_reroot (ws : WordProgram) (nm : Naming) (b key p : ℕ) (inv : Bool) (H : RTree) :
    (RTree.crossing (b + key) p (!inv) H).toCTree ws (rerootNaming nm b) =
      .strip (WordNode.dualWord (crossWord ws p inv)) (names nm key farSide 0 (crossWord ws p inv).length)
        (names nm key nearSide 0 (crossWord ws p inv).length) (H.toCTree ws (rerootNaming nm b)) := by
  simp only [RTree.toCTree, crossWord_not, Decision.Even.Open.length_dualWord]
  congr 1 <;> simp [names, rerootNaming_near, rerootNaming_far]

mutual
/-- **The tree of the diagram of a re-rooted tree is the re-rooted tree of the diagram**, for a tree whose keys lie
below `b` and that has the corner leaf `k`, with the naming `rerootNaming nm b`. -/
theorem RTree.toCTree_rerootIn (ws : WordProgram) (nm : Naming) (b k : ℕ) :
    ∀ (t H : RTree), (∀ κ ∈ t.keys, κ < b) → k ∈ t.cornerNames →
      (t.rerootIn b k H).toCTree ws (rerootNaming nm b) =
        (t.toCTree ws nm).rerootIn k (H.toCTree ws (rerootNaming nm b))
  | .equality cs, H, h, hk => by
    simp only [RTree.rerootIn, RTree.toCTree, CTree.rerootIn]
    have := RForest.toCTree_rerootIn ws nm b k cs H [] (by simpa [RTree.keys] using h) (by simp)
      (by simpa [RTree.cornerNames] using hk)
    simpa using this
  | .crossing key p inv c, H, h, hk => by
    simp only [RTree.rerootIn, RTree.toCTree, CTree.rerootIn]
    rw [RTree.toCTree_rerootIn ws nm b k c _ (fun κ hκ => h κ (by simp [RTree.keys, hκ]))
      (by simpa [RTree.cornerNames] using hk), toCTree_crossing_reroot]
  | .readout _ _ _ _, H, _, hk => by simp [RTree.cornerNames] at hk
  | .corner _, H, _, _ => rfl

/-- Re-rooting at an equality tensor, with the legs already passed. -/
theorem RForest.toCTree_rerootIn (ws : WordProgram) (nm : Naming) (b k : ℕ) :
    ∀ (cs : RForest) (H : RTree) (pre : List RTree), (∀ κ ∈ cs.keys, κ < b) →
      (∀ t ∈ pre, ∀ κ ∈ t.keys, κ < b) → k ∈ cs.cornerNames →
      (RForest.rerootIn b k cs H pre).toCTree ws (rerootNaming nm b) =
        (cs.toCForest ws nm).rerootIn k (H.toCTree ws (rerootNaming nm b)) (pre.map fun t => t.toCTree ws nm)
  | .nil, H, pre, _, _, hk => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, h, hpre, hk => by
    have ht : ∀ κ ∈ t.keys, κ < b := fun κ hκ => h κ (by simp [RForest.keys, hκ])
    have hrest : ∀ κ ∈ rest.keys, κ < b := fun κ hκ => h κ (by simp [RForest.keys, hκ])
    simp only [RForest.rerootIn, RForest.toCForest, CForest.rerootIn, RTree.leaves_toCTree]
    split_ifs with hkt
    · rw [RTree.toCTree_rerootIn ws nm b k t _ ht hkt]
      congr 1
      simp only [RTree.toCTree, RForest.toCForest_ofTrees, List.map_append, List.map_cons, List.map_reverse,
        RForest.toList_toCForest]
      congr 3
      · exact List.map_congr_left fun u hu => RTree.toCTree_congr ws nm (rerootNaming nm b) u fun κ hκ =>
          rerootNaming_lt nm (hrest κ (RForest.mem_keys_of_mem_trees hu hκ))
      · rw [List.map_congr_left fun u hu => RTree.toCTree_congr ws nm (rerootNaming nm b) u fun κ hκ =>
          rerootNaming_lt nm (hpre u hu κ hκ)]
    · have hkr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk
        exact hk.resolve_left hkt
      rw [RForest.toCTree_rerootIn ws nm b k rest H (t :: pre) hrest (by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ht
        · exact hpre u hu) hkr]
      simp only [List.map_cons]
end

end SymPlGH.Paper.Section14Record
