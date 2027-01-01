module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageFaces

/-!
# The unshaded bigon on records: the items name the trees after the merge (Theorem 14.10)

After the merge with the dead root closed (`Record.mergeCloseRoot`) the items of the readings are items of the trees,
with distinct keys and sides, and name the trees (`Record.mergeCloseRoot_keyed`); every item is an item before the
merge or the near side of the root crossing, and the crossings of the trees are a sublist of those before the merge.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

theorem closeShape_allItems (s : Record) (more : WordProgram) (es : List ENode) (j c κ : ℕ) (fs : List BVForm)
    (v : ℕ) : (closeShape s more es j c κ fs v).allItems = s.allItems.filter fun it => decide (it.key ≠ κ) := by
  show ((s.faces.modify j (fun f => (f.1, f.2.1, c))).map
    fun f => (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ κ)), f.2.2)).flatMap (fun f => f.2.1.flatten) =
      (s.faces.flatMap fun f => f.2.1.flatten).filter _
  rw [List.flatMap_map, List.filter_flatMap]
  simp only [← List.filter_flatten]
  rw [flatMap_modify_of (fun f : List ℕ × List (List RItem) × ℕ => (f.2.1.flatten.filter fun it => decide (it.key ≠ κ)))
    (fun f => (f.1, f.2.1, c)) (fun _ => rfl)]

theorem closeShape_trees_perm {s : Record} (more : WordProgram) (es : List ENode) (j c κ : ℕ) (fs : List BVForm)
    {v : ℕ} {T₀ : RTree} (hnd : (s.vertexTrees.map Prod.fst).Nodup) (hm : (v, T₀) ∈ s.vertexTrees)
    (h : RTree → List RItem) (h0 : h (.equality .nil) = []) :
    ((closeShape s more es j c κ fs v).trees.flatMap h ++ h T₀).Perm (s.trees.flatMap h) := by
  show (((s.vertexTrees.map fun w => if w.1 = v then (w.1, RTree.equality .nil) else w).map Prod.snd ++
    s.stretches.flatMap fun s => s.2.map Prod.snd).flatMap h ++ h T₀).Perm
      ((s.vertexTrees.map Prod.snd ++ s.stretches.flatMap fun s => s.2.map Prod.snd).flatMap h)
  simp only [List.flatMap_append, List.map_map, List.flatMap_map]
  have hvv : (s.vertexTrees.flatMap (fun w => h (if w.1 = v then (w.1, RTree.equality .nil) else w).2) ++ h T₀).Perm
      (s.vertexTrees.flatMap fun w => h w.2) := by
    refine perm_flatMap_one _ _ _ (fun w : ℕ × RTree => w.1 = v) _
      (filter_fst_length_one hnd (List.mem_map.mpr ⟨_, hm, rfl⟩)) (fun w hw hwv => ?_) (fun w hw hwv => ?_)
    · have e := List.inj_on_of_nodup_map hnd hw hm hwv
      rw [e]; simp [h0]
    · simp [hwv]
  refine List.Perm.trans ?_ (hvv.append_right _)
  simp only [Function.comp_def, List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

/-- **The items after the merge with the dead root closed.** -/
theorem Record.mergeCloseRoot_keyed (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) :
    (r.mergeCloseRoot ops i vis).ItemsKeyed ∧
      (∀ it ∈ (r.mergeCloseRoot ops i vis).allItems, it ∈ (r.mergeCloseRoot ops i vis).rtrees.flatMap RTree.ritems) ∧
      (∀ it ∈ (r.mergeCloseRoot ops i vis).allItems, it ∈ r.allItems ∨ it ∈ rootItems (r.mgRoot i vis)) ∧
      List.Sublist ((r.mergeCloseRoot ops i vis).trees.flatMap RTree.crossInvs) (r.trees.flatMap RTree.crossInvs) := by
  obtain ⟨cL, hperm, hc_l⟩ := Record.mergeOp_allItems_perm hK hdim PL ops M hbl hS hF hsh
  obtain ⟨⟨A, hAp, hA⟩, hsubM⟩ := Record.mergeOp_ritems_perm hK hdim PL ops M hbl hS hF hsh ht
  set Mr := r.mergeOp i vis ops with hMr
  have hndr := hS.keyed.1
  have hndM : (Mr.allItems.map fun i => (i.key, i.side)).Nodup := by
    have := (hperm.map fun i : RItem => (i.key, i.side)).nodup_iff.mpr hndr
    rw [List.map_append, List.map_append] at this
    exact this.sublist ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
  have hsubr : ∀ it ∈ Mr.allItems, it ∈ r.allItems := fun it h =>
    hperm.subset (List.mem_append_left _ (List.mem_append_left _ h))
  -- an item after the merge is not a side of the crossing of `P`
  have hnotA : ∀ it ∈ Mr.allItems, it ∉ A := by
    intro it h hA'
    obtain ⟨κ, hκ, hk, hs⟩ := hA it hA'
    rcases hc_l with ⟨-, -, hn⟩ | ⟨κ', p, hκ', rfl, hS'⟩
    · rw [hκ] at hn; cases hn
    · rw [hκ] at hκ'; cases hκ'
      have hnd := (hperm.map fun i : RItem => (i.key, i.side)).nodup_iff.mpr hndr
      rw [hS'] at hnd
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append] at hnd
      rcases ho : it.side with _ | ⟨_ | _⟩
      · rw [ho] at hs; cases hs
      · have hm : (it.key, it.side) ∈ Mr.allItems.map fun i => (i.key, i.side) := List.mem_map.mpr ⟨it, h, rfl⟩
        rw [hk, ho] at hm
        have := List.nodup_append.mp hnd
        exact this.2.2 _ hm _ (by simp) rfl
      · have hm : (it.key, it.side) ∈ Mr.allItems.map fun i => (i.key, i.side) := List.mem_map.mpr ⟨it, h, rfl⟩
        rw [hk, ho] at hm
        have := List.nodup_append.mp hnd
        exact this.2.2 _ hm _ (by simp) rfl
  have hitM : ∀ it ∈ Mr.allItems, it ∈ Mr.rtrees.flatMap RTree.ritems := by
    intro it h
    have h1 := hS.itemsOfTrees it (hsubr it h)
    have h2 := hAp.symm.subset h1
    rcases List.mem_append.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 (hnotA it h)
  by_cases hdead : ∃ ρ, r.mgRoot i vis = some ρ ∧ ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0
  · obtain ⟨ρ, hρ, hd⟩ := hdead
    obtain ⟨more, es, c, fs, hshc⟩ := Record.mergeCloseRoot_dead_shape hK hdim PL ops M hbl hS hF hsh ht hρ hd
    have e : r.mergeCloseRoot ops i vis = closeShape Mr more es
        (if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then r.faceIdx (r.graph.mgKz i) - 1
          else r.faceIdx (r.graph.mgKz i)) c ρ.1 fs (rankBelow (ubKeep r.graph i) (r.graph.mgKz i)) := hshc
    generalize hjB : (if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then r.faceIdx (r.graph.mgKz i) - 1
      else r.faceIdx (r.graph.mgKz i)) = jB at e
    rw [e]
    obtain ⟨hmemX, -⟩ := Record.mergeOp_vertex_kz hK hdim PL ops M hbl hS hF hsh ht
    have hsome : (r.mgRoot i vis).isSome = true := by rw [hρ]; rfl
    rw [hsome] at hmemX
    have hndV := Record.mergeOp_roots_nodup hK hdim PL ops M hbl hS hF hsh ht
    have hTk := (ht.dead ρ hρ hd).1
    have hall := closeShape_allItems Mr more es jB c ρ.1 fs (rankBelow (ubKeep r.graph i) (r.graph.mgKz i))
    have hZp := closeShape_trees_perm more es jB c ρ.1 fs hndV hmemX RTree.ritems rfl
    have hit : ∀ it ∈ (closeShape Mr more es jB c ρ.1 fs (rankBelow (ubKeep r.graph i) (r.graph.mgKz i))).allItems,
        it ∈ (closeShape Mr more es jB c ρ.1 fs
          (rankBelow (ubKeep r.graph i) (r.graph.mgKz i))).rtrees.flatMap RTree.ritems := by
      intro it h
      rw [hall] at h
      obtain ⟨h1, h2⟩ := List.mem_filter.mp h
      have h3 := hZp.symm.subset (hitM it h1)
      rcases List.mem_append.mp h3 with h4 | h4
      · exact h4
      · have := RTree.key_mem_keys_of_ritems _ it h4
        rw [hTk] at this
        simp at h2 this; exact absurd this h2
    refine ⟨itemsKeyed_of_trees_mg ?_ hit, hit, fun it h => ?_, ?_⟩
    · rw [hall]; exact hndM.sublist ((List.filter_sublist).map _)
    · rw [hall] at h; exact Or.inl (hsubr it (List.mem_filter.mp h).1)
    · refine List.Sublist.trans ?_ hsubM
      show List.Sublist (((Mr.vertexTrees.map fun w => if w.1 = rankBelow (ubKeep r.graph i) (r.graph.mgKz i) then
        (w.1, RTree.equality .nil) else w).map Prod.snd ++ Mr.stretches.flatMap fun s => s.2.map Prod.snd).flatMap
          RTree.crossInvs) ((Mr.vertexTrees.map Prod.snd ++ Mr.stretches.flatMap fun s => s.2.map Prod.snd).flatMap
          RTree.crossInvs)
      rw [List.flatMap_append, List.flatMap_append, List.map_map, List.flatMap_map, List.flatMap_map]
      refine List.Sublist.append (flatMap_sublist_pointwise _ fun w _ => ?_) (List.Sublist.refl _)
      simp only [Function.comp_apply]
      split
      · simp [RTree.crossInvs, RForest.crossInvs]
      · exact List.Sublist.refl _
  · have hl : r.mergeCloseRoot ops i vis = r.mergeOp i vis ops :=
      Record.mergeCloseRoot_live r ops i vis fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩
    rw [hl]
    exact ⟨itemsKeyed_of_trees_mg hndM hitM, hitM, fun it h => Or.inl (hsubr it h), hsubM⟩

end SymPlGH.Paper.Section14Record
