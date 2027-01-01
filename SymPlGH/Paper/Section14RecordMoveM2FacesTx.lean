module

public import SymPlGH.Paper.Section14RecordMoveM2FacesPerm
public import SymPlGH.Paper.Section14RecordMoveM2FacesHead
public import SymPlGH.Paper.Section14RecordMoveM2InvRunKeys

/-!
# The items of the re-rooted neighbours (Lemma 14.8)

The tree of a neighbour of the contracted vertex, re-rooted (`Record.rerootAt`), has the items of the old tree
re-labelled as `m2Op` re-labels them (`relabel`), up to order (`rerootAt_ritems_perm`): a crossing on the path is read
under the key `B + key` with its sides exchanged, every other item is kept. Under the naming of the contraction these
items read the legs of the old tree (`readingLegs_rerootAt_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **Re-labelling on a re-rooted tree flips exactly the items of the path.** -/
theorem relabel_eq_pathFlip (b k k₀ : ℕ) (t : RTree) (hk : k ∈ t.cornerNames) (hb : ∀ κ ∈ t.keys, κ < b)
    (N' : List ℕ) (hN : ∀ κ ∈ t.keys, b + κ ∉ N') :
    ∀ it ∈ t.ritems, relabel b ((t.rerootIn b k (.corner k₀)).keys ++ N') it = it.pathFlip b (t.pathKeys k) := by
  intro it hit
  have hkey := RTree.key_mem_of_ritems_path t it hit
  unfold relabel RItem.pathFlip
  by_cases hp : it.key ∈ t.pathKeys k
  · have hin : b + it.key ∈ (t.rerootIn b k (.corner k₀)).keys ++ N' :=
      List.mem_append_left _ ((RTree.keys_rerootIn_sup b k t (.corner k₀) hk).2 _ hp)
    rw [if_pos hin, if_pos hp]
    rfl
  · have hout : b + it.key ∉ (t.rerootIn b k (.corner k₀)).keys ++ N' := by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases RTree.keys_rerootIn_mem b k t (.corner k₀) hk _ hm with h | ⟨κ', hκ', he⟩ | h
        · simp [RTree.keys] at h
        · have : it.key = κ' := by omega
          exact hp (this ▸ hκ')
        · have := hb _ h; omega
      · exact hN _ hkey hm
    rw [if_neg hout, if_neg hp]

variable {K : RecordKit} {r : Record}

/-- Two distinct vertex trees of a record of the run have no key in common. -/
theorem vertexTrees_keys_disjoint (hI : RunInvCore K r) {w w' : ℕ × RTree} (hw : w ∈ r.vertexTrees)
    (hw' : w' ∈ r.vertexTrees) (hne : w ≠ w') {κ : ℕ} (h₁ : κ ∈ w.2.keys) (h₂ : κ ∈ w'.2.keys) : False := by
  have hn := hI.keysNodup
  simp only [Record.rtrees, List.flatMap_append, List.nodup_append, List.flatMap_map] at hn
  have hp := (List.nodup_flatMap.mp hn.1).2
  haveI : Std.Symm (Function.onFun List.Disjoint fun w : ℕ × RTree => w.2.keys) :=
    ⟨fun _ _ h => List.Disjoint.symm h⟩
  exact hp.forall hw hw' hne h₁ h₂

/-- **The items of a re-rooted neighbour are the re-labelled items of its tree**, up to order. -/
theorem rerootAt_ritems_perm (hI : RunInvCore K r) {j j' : ℕ} (hm : r.treeAt j ∈ r.vertexTrees)
    (hm' : r.treeAt j' ∈ r.vertexTrees) (hne : r.treeAt j ≠ r.treeAt j')
    (hk : (r.treeAt j).1 ≠ j → r.graph.cornerNames.getD j 0 ∈ (r.treeAt j).2.cornerNames) :
    (r.rerootAt r.keyBound j).ritems.Perm ((r.treeAt j).2.ritems.map
      (relabel r.keyBound ((r.rerootAt r.keyBound j).keys ++ (r.rerootAt r.keyBound j').keys))) := by
  have hb : ∀ κ ∈ (r.treeAt j).2.keys, κ < r.keyBound := fun κ hκ => treeAt_keys_lt hκ
  have hN : ∀ κ ∈ (r.treeAt j).2.keys, r.keyBound + κ ∉ (r.rerootAt r.keyBound j').keys := by
    intro κ hκ h
    rcases (rerootAt_keys_facts hI j').2 _ h with ⟨-, hlt⟩ | ⟨κ', hκ', he⟩
    · omega
    · have e : κ = κ' := by omega
      subst e
      exact vertexTrees_keys_disjoint hI hm hm' hne hκ hκ'
  by_cases hr : (r.treeAt j).1 = j
  · have htx : r.rerootAt r.keyBound j = (r.treeAt j).2 := by unfold Record.rerootAt; rw [if_pos hr]
    rw [htx]
    have := relabel_of_keys r.keyBound (r.treeAt j).2 hb _ hN
    rw [List.map_congr_left this, List.map_id']
  · have htx : r.rerootAt r.keyBound j = (r.treeAt j).2.rerootIn r.keyBound (r.graph.cornerNames.getD j 0)
        (.corner (r.graph.cornerNames.getD (r.treeAt j).1 0)) := by
      unfold Record.rerootAt; rw [if_neg hr]
    have hkt := hk hr
    have hP := RTree.ritems_rerootIn_perm r.keyBound _ (r.treeAt j).2
      (.corner (r.graph.cornerNames.getD (r.treeAt j).1 0)) hkt (treeAt_keys_nodup hI j)
    rw [htx]
    refine hP.trans ?_
    simp only [RTree.ritems, List.nil_append]
    rw [List.map_congr_left (relabel_eq_pathFlip r.keyBound _ _ (r.treeAt j).2 hkt hb _ hN)]

end SymPlGH.Paper.Section14Record
