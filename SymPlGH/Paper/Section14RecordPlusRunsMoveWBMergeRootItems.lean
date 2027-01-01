module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeJoins
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRootClose

/-!
# The items after the dead root is closed (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

When the tree of the vertex `v` keeps only the root crossing `κ` after the merge, the merge closes its near side
against its far side in the content of a face, removes its two items from the readings and empties the tree
(`Record.rootCloseOp`). On the items and the trees:

* the readings lose the items of the key `κ` (`faceReading_rootCloseOp`), the faces keep their number;
* the trees are those before with the tree of `v` emptied (`trees_rootCloseOp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section RootClose

variable (s : Record) (fi pos v : ℕ) (ρ : ℕ × ℕ × Bool)

theorem rootCloseOp_program : (s.rootCloseOp fi pos v ρ).program = (s.mgClose fi pos ρ.2.1 (!ρ.2.2)).program := rfl

theorem rootCloseOp_exprs : (s.rootCloseOp fi pos v ρ).exprs = (s.mgClose fi pos ρ.2.1 (!ρ.2.2)).exprs := rfl

theorem rootCloseOp_stretches : (s.rootCloseOp fi pos v ρ).stretches = s.stretches :=
  (mgClose_agree s fi pos ρ.2.1 (!ρ.2.2)).stretches

theorem rootCloseOp_graph : (s.rootCloseOp fi pos v ρ).graph = s.graph :=
  (mgClose_agree s fi pos ρ.2.1 (!ρ.2.2)).graph

theorem rootCloseOp_faces_length : (s.rootCloseOp fi pos v ρ).faces.length = s.faces.length := by
  show ((s.mgClose fi pos ρ.2.1 (!ρ.2.2)).faces.map _).length = _
  rw [List.length_map]; exact (mgClose_agree s fi pos ρ.2.1 (!ρ.2.2)).faces_length

/-- **After the close the readings lose the items of the key of the root.** -/
theorem faceReading_rootCloseOp (f : ℕ) :
    Record.faceReading ((s.rootCloseOp fi pos v ρ).faces.getD f ([], [], 0)) =
      (Record.faceReading (s.faces.getD f ([], [], 0))).filter fun it => decide (it.key ≠ ρ.1) := by
  have hA := mgClose_agree s fi pos ρ.2.1 (!ρ.2.2)
  show Record.faceReading (((s.mgClose fi pos ρ.2.1 (!ρ.2.2)).faces.map
      fun f => (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ ρ.1)), f.2.2)).getD f ([], [], 0)) = _
  have e : ∀ L : List (List ℕ × List (List RItem) × ℕ),
      (L.map fun f => (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ ρ.1)), f.2.2)).getD f ([], [], 0) =
        ((L.getD f ([], [], 0)).1, (L.getD f ([], [], 0)).2.1.map (List.filter fun it => decide (it.key ≠ ρ.1)),
          (L.getD f ([], [], 0)).2.2) := by
    intro L
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases L[f]? <;> rfl
  rw [e]
  unfold Record.faceReading
  simp only
  rw [hA.face_entries f, List.filter_flatten, List.map_reverse]

/-- **The trees after the close**: the tree of `v` the empty equality tensor. -/
theorem trees_rootCloseOp :
    (s.rootCloseOp fi pos v ρ).trees = s.vertexTrees.map (fun w => if w.1 = v then RTree.equality .nil else w.2) ++
      s.stretches.flatMap (fun t => t.2.map Prod.snd) := by
  have hA := mgClose_agree s fi pos ρ.2.1 (!ρ.2.2)
  show ((s.mgClose fi pos ρ.2.1 (!ρ.2.2)).vertexTrees.map fun w => if w.1 = v then (w.1, RTree.equality .nil) else w).map
      Prod.snd ++ (s.mgClose fi pos ρ.2.1 (!ρ.2.2)).stretches.flatMap (fun t => t.2.map Prod.snd) = _
  rw [hA.vertexTrees, hA.stretches, List.map_map]
  congr 1
  apply List.map_congr_left
  intro w _
  simp only [Function.comp]
  split <;> rfl

end RootClose

/-! ## The crossings and readout leaves after the close -/

section RootTrees

variable (s : Record) (fi pos v : ℕ) (ρ : ℕ × ℕ × Bool)
  (hv : ∀ w ∈ s.vertexTrees, w.1 = v → ∀ k ∈ w.2.keys, k = ρ.1)
include hv

theorem rootClose_lists {β : Type} {F : RTree → List β} {key : β → ℕ} (hF0 : F (.equality .nil) = [])
    (hFk : ∀ t, ∀ x ∈ F t, key x ∈ t.keys) :
    ((s.rootCloseOp fi pos v ρ).trees.flatMap F).Sublist (s.trees.flatMap F) ∧
      ∀ x ∈ s.trees.flatMap F, x ∉ (s.rootCloseOp fi pos v ρ).trees.flatMap F → key x = ρ.1 := by
  rw [trees_rootCloseOp]
  unfold Record.trees
  simp only [List.flatMap_append, List.flatMap_map]
  have hsub : ∀ w ∈ s.vertexTrees, (F (if w.1 = v then RTree.equality .nil else w.2)).Sublist (F w.2) := by
    intro w _; split
    · rw [hF0]; exact List.nil_sublist _
    · exact List.Sublist.refl _
  refine ⟨(flatMap_sublist_of_forall hsub).append (List.Sublist.refl _), fun x hx hn => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨w, hw, hxw⟩ := List.mem_flatMap.mp hx
    by_cases hwv : w.1 = v
    · exact hv w hw hwv _ (hFk _ x hxw)
    · exact absurd (List.mem_append_left _ (List.mem_flatMap.mpr ⟨w, hw, by simpa [hwv] using hxw⟩)) hn
  · exact absurd (List.mem_append_right _ hx) hn

theorem crossingItems_rootCloseOp_sub {x : ℕ × ℕ} (h : x ∈ Record.crossingItems (s.rootCloseOp fi pos v ρ)) :
    x ∈ Record.crossingItems s :=
  (rootClose_lists s fi pos v ρ hv (F := RTree.crossingsKN) (key := Prod.fst) rfl RTree.crossingsKN_keys).1.subset h

theorem crossingItems_rootCloseOp_kept {x : ℕ × ℕ} (h : x ∈ Record.crossingItems s) (hk : x.1 ≠ ρ.1) :
    x ∈ Record.crossingItems (s.rootCloseOp fi pos v ρ) := by
  by_contra hn
  exact hk ((rootClose_lists s fi pos v ρ hv (F := RTree.crossingsKN) (key := Prod.fst) rfl
    RTree.crossingsKN_keys).2 x h hn)

theorem crossingInvs_rootCloseOp_sub {x : ℕ × Bool} (h : x ∈ Record.crossingInvs (s.rootCloseOp fi pos v ρ)) :
    x ∈ Record.crossingInvs s :=
  (rootClose_lists s fi pos v ρ hv (F := RTree.crossingsKI) (key := Prod.fst) rfl RTree.crossingsKI_keys).1.subset h

theorem crossingInvs_rootCloseOp_kept {x : ℕ × Bool} (h : x ∈ Record.crossingInvs s) (hk : x.1 ≠ ρ.1) :
    x ∈ Record.crossingInvs (s.rootCloseOp fi pos v ρ) := by
  by_contra hn
  exact hk ((rootClose_lists s fi pos v ρ hv (F := RTree.crossingsKI) (key := Prod.fst) rfl
    RTree.crossingsKI_keys).2 x h hn)

theorem readoutItems_rootCloseOp_sub {x : ℕ × ℕ × ℕ} (h : x ∈ Record.readoutItems (s.rootCloseOp fi pos v ρ)) :
    x ∈ Record.readoutItems s :=
  (rootClose_lists s fi pos v ρ hv (F := RTree.readoutsKND) (key := Prod.fst) rfl RTree.readoutsKND_keys).1.subset h

theorem readoutItems_rootCloseOp_kept {x : ℕ × ℕ × ℕ} (h : x ∈ Record.readoutItems s) (hk : x.1 ≠ ρ.1) :
    x ∈ Record.readoutItems (s.rootCloseOp fi pos v ρ) := by
  by_contra hn
  exact hk ((rootClose_lists s fi pos v ρ hv (F := RTree.readoutsKND) (key := Prod.fst) rfl
    RTree.readoutsKND_keys).2 x h hn)

omit hv in
/-- **The key of the root names nothing after the close**, the keys of the trees being distinct and the key being
one of the tree of `v`. -/
theorem rootClose_gone_absent (hk : (s.trees.flatMap RTree.keys).Nodup)
    (hκ : ∃ w ∈ s.vertexTrees, w.1 = v ∧ ρ.1 ∈ w.2.keys) :
    ρ.1 ∉ (s.rootCloseOp fi pos v ρ).trees.flatMap RTree.keys := by
  rw [trees_rootCloseOp]
  unfold Record.trees at hk
  simp only [List.flatMap_append, List.flatMap_map] at hk ⊢
  obtain ⟨w, hw, hwv, hkw⟩ := hκ
  have hsub : ∀ w ∈ s.vertexTrees, ((if w.1 = v then RTree.equality .nil else w.2).keys).Sublist w.2.keys := by
    intro w _; split
    · exact List.nil_sublist _
    · exact List.Sublist.refl _
  refine not_mem_flatMap_of_removed (f := fun w : ℕ × RTree => w.2.keys) hsub hk hw hkw ?_
  simp [hwv, RTree.keys, RForest.keys]

theorem lookup_crossingInvs_rootCloseOp (hk : (s.trees.flatMap RTree.keys).Nodup) {κ : ℕ} (hne : κ ≠ ρ.1) :
    (Record.crossingInvs (s.rootCloseOp fi pos v ρ)).lookup κ = (Record.crossingInvs s).lookup κ := by
  have hk' : ((s.rootCloseOp fi pos v ρ).trees.flatMap RTree.keys).Nodup :=
    hk.sublist (rootClose_lists s fi pos v ρ hv (F := RTree.keys) (key := id) rfl (fun _ _ h => h)).1
  exact lookup_congr (crossingInvs_keys_nodup hk) (crossingInvs_keys_nodup hk') fun b =>
    ⟨crossingInvs_rootCloseOp_sub s fi pos v ρ hv, fun h => crossingInvs_rootCloseOp_kept s fi pos v ρ hv h hne⟩

end RootTrees

/-! ## The sides and the shared leaves after the close -/

mutual
theorem RTree.ritems_node_mem : ∀ (t : RTree) {it : RItem}, it ∈ t.ritems →
    (it.side.isSome → (it.key, it.node) ∈ t.crossingsKN) ∧ (it.side = none → ∃ d, (it.key, it.node, d) ∈ t.readoutsKND)
  | .equality cs, _, h => RForest.ritems_node_mem cs h
  | .crossing κ p i c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · simp [RTree.crossingsKN]
    · obtain ⟨a, b⟩ := RTree.ritems_node_mem c h
      exact ⟨fun hs => by simp only [RTree.crossingsKN]; exact List.mem_cons_of_mem _ (a hs),
        fun hs => by simpa [RTree.readoutsKND] using b hs⟩
    · simp [RTree.crossingsKN]
  | .readout κ _ p d, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h; exact ⟨fun h => by simp at h, fun _ => ⟨d, by simp [RTree.readoutsKND]⟩⟩
  | .corner _, _, h => by simp [RTree.ritems] at h
theorem RForest.ritems_node_mem : ∀ (cs : RForest) {it : RItem}, it ∈ cs.ritems →
    (it.side.isSome → (it.key, it.node) ∈ cs.crossingsKN) ∧ (it.side = none → ∃ d, (it.key, it.node, d) ∈ cs.readoutsKND)
  | .nil, _, h => by simp [RForest.ritems] at h
  | .cons t rest, it, h => by
    simp only [RForest.ritems, List.mem_append] at h
    simp only [RForest.crossingsKN, RForest.readoutsKND, List.mem_append]
    rcases h with h | h
    · obtain ⟨a, b⟩ := RTree.ritems_node_mem t h
      exact ⟨fun hs => .inl (a hs), fun hs => by obtain ⟨d, hd⟩ := b hs; exact ⟨d, .inl hd⟩⟩
    · obtain ⟨a, b⟩ := RForest.ritems_node_mem rest h
      exact ⟨fun hs => .inr (a hs), fun hs => by obtain ⟨d, hd⟩ := b hs; exact ⟨d, .inr hd⟩⟩
end

mutual
theorem RTree.crossingKeys_map : ∀ t : RTree, t.crossingsKN.map Prod.fst = t.crossingKeys
  | .equality cs => RForest.crossingKeys_map cs
  | .crossing κ p i c => by simp [RTree.crossingsKN, RTree.crossingKeys, RTree.crossingKeys_map c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.crossingKeys_map : ∀ cs : RForest, cs.crossingsKN.map Prod.fst = cs.crossingKeys
  | .nil => rfl
  | .cons t rest => by
    simp [RForest.crossingsKN, RForest.crossingKeys, RTree.crossingKeys_map t, RForest.crossingKeys_map rest]
end

mutual
theorem RTree.readoutKeys_map : ∀ t : RTree, t.readoutsKND.map Prod.fst = t.readoutKeys
  | .equality cs => RForest.readoutKeys_map cs
  | .crossing κ p i c => by simp [RTree.readoutsKND, RTree.readoutKeys, RTree.readoutKeys_map c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.readoutKeys_map : ∀ cs : RForest, cs.readoutsKND.map Prod.fst = cs.readoutKeys
  | .nil => rfl
  | .cons t rest => by
    simp [RForest.readoutsKND, RForest.readoutKeys, RTree.readoutKeys_map t, RForest.readoutKeys_map rest]
end

/-- No key is that of a crossing and of a readout leaf, the keys of the trees being distinct. -/
theorem cross_read_disjoint {s : Record} (hk : (s.trees.flatMap RTree.keys).Nodup) {κ p p' d : ℕ}
    (hc : (κ, p) ∈ Record.crossingItems s) (hr : (κ, p', d) ∈ Record.readoutItems s) : False := by
  unfold Record.crossingItems at hc
  unfold Record.readoutItems at hr
  obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
  obtain ⟨t', ht', hrt⟩ := List.mem_flatMap.mp hr
  have hperm : ∀ u : RTree, u.keys.Perm ((u.crossingsKN.map Prod.fst) ++ (u.readoutsKND.map Prod.fst)) := by
    intro u
    refine (RTree.keys_perm_cross_read u).trans ?_
    rw [RTree.crossingKeys_map, RTree.readoutKeys_map]
  have hp := (flatMap_perm_of hperm s.trees).trans (flatMap_append_perm_of _ _ _)
  have hnd := hp.nodup_iff.mp hk
  exact List.disjoint_of_nodup_append hnd (a := κ)
    (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨_, hct, rfl⟩⟩)
    (List.mem_flatMap.mpr ⟨t', ht', List.mem_map.mpr ⟨_, hrt, rfl⟩⟩)

section RootSides

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (s : Record) (fi pos v : ℕ) (ρ : ℕ × ℕ × Bool)
  (hv : ∀ w ∈ s.vertexTrees, w.1 = v → ∀ k ∈ w.2.keys, k = ρ.1) (hk : (s.trees.flatMap RTree.keys).Nodup)
include hv hk

/-- **Every key other than that of the root keeps its side letters after the close**, against the record before it
with the program of the close. -/
theorem sideAgree_rootCloseOp {κ : ℕ} (hne : κ ≠ ρ.1) :
    Record.SideAgree ({ s with program := (s.rootCloseOp fi pos v ρ).program } : Record) (s.rootCloseOp fi pos v ρ) κ := by
  refine ⟨rfl, fun p => ?_, fun p d => ?_, fun c => ?_⟩
  · show (κ, p) ∈ Record.crossingItems (s.rootCloseOp fi pos v ρ) ↔ (κ, p) ∈ Record.crossingItems s
    exact ⟨crossingItems_rootCloseOp_sub s fi pos v ρ hv, fun h => crossingItems_rootCloseOp_kept s fi pos v ρ hv h hne⟩
  · show (κ, p, d) ∈ Record.readoutItems (s.rootCloseOp fi pos v ρ) ↔ (κ, p, d) ∈ Record.readoutItems s
    exact ⟨readoutItems_rootCloseOp_sub s fi pos v ρ hv, fun h => readoutItems_rootCloseOp_kept s fi pos v ρ hv h hne⟩
  · show Record.sideDual (s.rootCloseOp fi pos v ρ) κ c = Record.sideDual s κ c
    unfold Record.sideDual
    rw [lookup_crossingInvs_rootCloseOp s fi pos v ρ hv hk hne]

omit hv in
/-- **The key of the root names no crossing and no readout leaf after the close.** -/
theorem rootCloseOp_gone_items (hκ : ∃ w ∈ s.vertexTrees, w.1 = v ∧ ρ.1 ∈ w.2.keys) :
    (∀ p, (ρ.1, p) ∉ Record.crossingItems (s.rootCloseOp fi pos v ρ)) ∧
      ∀ p d, (ρ.1, p, d) ∉ Record.readoutItems (s.rootCloseOp fi pos v ρ) := by
  have habs := rootClose_gone_absent s fi pos v ρ hk hκ
  refine ⟨fun p hp => habs ?_, fun p d hp => habs ?_⟩
  · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hp
    exact List.mem_flatMap.mpr ⟨t, ht, RTree.crossingsKN_keys t _ hx⟩
  · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hp
    exact List.mem_flatMap.mpr ⟨t, ht, RTree.readoutsKND_keys t _ hx⟩

omit hv in
theorem rootCloseOp_gone_letter (hκ : ∃ w ∈ s.vertexTrees, w.1 = v ∧ ρ.1 ∈ w.2.keys) (c k : ℕ) :
    ¬ Record.WLetter Cat K (s.rootCloseOp fi pos v ρ) (.side ρ.1 c k) := by
  obtain ⟨h1, h2⟩ := rootCloseOp_gone_items s fi pos v ρ hk hκ
  rintro (⟨p, hp, -⟩ | ⟨p, d, hp, -⟩)
  · exact h1 p hp
  · exact h2 p d hp

omit hv in
theorem rootCloseOp_gone_occ (hκ : ∃ w ∈ s.vertexTrees, w.1 = v ∧ ρ.1 ∈ w.2.keys) (q p c k : ℕ) :
    ¬ Record.WOcc Cat K (s.rootCloseOp fi pos v ρ) q p (.side ρ.1 c k) := by
  obtain ⟨h1, h2⟩ := rootCloseOp_gone_items s fi pos v ρ hk hκ
  rintro ⟨-, (⟨p', hp, -⟩ | ⟨p', d, hp, -⟩), -⟩
  · exact h1 p' hp
  · exact h2 p' d hp

omit hv in
theorem rootCloseOp_gone_join (hκ : ∃ w ∈ s.vertexTrees, w.1 = v ∧ ρ.1 ∈ w.2.keys) (c k : ℕ) (b : WPos) :
    ¬ Record.WJoin Cat K (s.rootCloseOp fi pos v ρ) (.side ρ.1 c k) b := by
  obtain ⟨h1, h2⟩ := rootCloseOp_gone_items s fi pos v ρ hk hκ
  cases b with
  | content f x => exact fun h => h
  | side κ' c' k' =>
    rintro ⟨-, (⟨p, hp, -⟩ | ⟨p, d, hp, -⟩)⟩
    · exact h1 p hp
    · exact h2 p d hp

omit hv in
theorem rootCloseOp_gone_end (hκ : ∃ w ∈ s.vertexTrees, w.1 = v ∧ ρ.1 ∈ w.2.keys) (c k : ℕ) :
    ¬ Record.WEnd Cat K (s.rootCloseOp fi pos v ρ) (.side ρ.1 c k) := by
  obtain ⟨-, h2⟩ := rootCloseOp_gone_items s fi pos v ρ hk hκ
  rintro ⟨p, d, hp, -⟩
  exact h2 p d hp

end RootSides

/-! ## The shared leaves after the close -/

/-- **The close writes its two nodes**, when the content has a stored form. -/
theorem mgClose_form (s : Record) (fi pos p : ℕ) (inv : Bool) {fm : BVForm}
    (hform : s.formOfNode (s.contentOf fi) = some fm) :
    (s.mgClose fi pos p inv).program = (if inv then s.program ++ [.dual p] else s.program) ∧
      (s.mgClose fi pos p inv).exprs = s.exprs ++ [.close fm.map pos (if inv then s.program.length else p),
        .close fm.node pos (if inv then s.program.length else p)] := by
  cases inv
  · unfold Record.mgClose
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hform]
    exact ⟨Record.pushExprs_program _ _, Record.pushExprs_exprs _ _⟩
  · unfold Record.mgClose
    simp only [↓reduceIte]
    rw [show ({ s with program := s.program ++ [.dual p] } : Record).formOfNode
      (({ s with program := s.program ++ [.dual p] } : Record).contentOf fi) = some fm from hform]
    exact ⟨Record.pushExprs_program _ _, Record.pushExprs_exprs _ _⟩

section RootShared

variable (K : RecordKit) (s : Record) (fi pos v : ℕ) (ρ : ℕ × ℕ × Bool)

/-- **A leaf of the old program lies below a root after the close exactly when before**: the removed items of the
key of the root and its crossing have the node of the crossing, below the port of the close. -/
theorem roots_rootCloseOp_iff (hB : Backward s.program) (hE : ∀ e ∈ s.exprs, e.NodesBelow s.program.length)
    (hT : ∀ t ∈ s.trees, t.NodesBelow s.program.length) (hIn : ∀ it ∈ s.allItems, it.node < s.program.length)
    (hIT : ∀ it ∈ s.allItems, it ∈ s.rtrees.flatMap RTree.ritems)
    (hv : ∀ w ∈ s.vertexTrees, w.1 = v → ∀ k ∈ w.2.keys, k = ρ.1) (hk : (s.trees.flatMap RTree.keys).Nodup)
    (hc : (ρ.1, ρ.2.1) ∈ Record.crossingItems s) {fm : BVForm} (hform : s.formOfNode (s.contentOf fi) = some fm)
    {q : ℕ} (hq : q < s.program.length) :
    (∃ p ∈ Record.roots (s.rootCloseOp fi pos v ρ), ProgReach (s.rootCloseOp fi pos v ρ).program p q) ↔
      ∃ p ∈ Record.roots s, ProgReach s.program p q := by
  set t := s.rootCloseOp fi pos v ρ with ht
  set p := ρ.2.1 with hpdef
  have hpl : p < s.program.length := by
    obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hc
    exact RTree.crossKN_below u (hT u hu) _ hx
  obtain ⟨hprog, hexprs⟩ := mgClose_form s fi pos p (!ρ.2.2) hform
  have htp : t.program = if (!ρ.2.2) then s.program ++ [.dual p] else s.program := hprog
  have hte : t.exprs = s.exprs ++ [.close fm.map pos (if (!ρ.2.2) then s.program.length else p),
      .close fm.node pos (if (!ρ.2.2) then s.program.length else p)] := hexprs
  set p₀ := if (!ρ.2.2) then s.program.length else p with hp₀
  have hBt : Backward t.program := by
    rw [htp]; split
    · exact backward_snoc_dual hB hpl
    · exact hB
  obtain ⟨more, hmore⟩ : ∃ more, t.program = s.program ++ more := by
    rw [htp]; split
    · exact ⟨_, rfl⟩
    · exact ⟨[], by simp⟩
  have hlen : s.program.length ≤ t.program.length := by rw [hmore, List.length_append]; omega
  -- reaches through the port of the close
  have hp₀p : ∀ {x}, ProgReach t.program p x → ProgReach t.program p₀ x := by
    intro x hx
    rw [hp₀]; split
    · rename_i hi
      have hg : t.program.getD s.program.length .empty = .dual p := by rw [htp]; simp only [hi, ↓reduceIte]; exact getD_snoc_self
      exact .dual hg hx
    · exact hx
  have hp₀down : ∀ {x}, x < s.program.length → ProgReach t.program p₀ x → ProgReach s.program p x := by
    intro x hx hr
    rw [hp₀] at hr; split at hr
    · rename_i hi
      have hg : t.program.getD s.program.length .empty = .dual p := by rw [htp]; simp only [hi, ↓reduceIte]; exact getD_snoc_self
      rw [progReach_dual_iff hg] at hr
      rcases hr with h | hr
      · omega
      · rw [hmore] at hr; exact progReach_of_append hB hpl hr
    · rw [hmore] at hr; exact progReach_of_append hB hpl hr
  have hcross : ∀ {κ p' : ℕ}, (κ, p') ∈ Record.crossingItems s → p' ∈ Record.roots s := fun h => by
    unfold Record.roots; exact List.mem_append_left _ (mem_itemNodes.mpr (.inr (.inl ⟨_, h⟩)))
  have hrootlt : ∀ p' ∈ Record.roots s, p' < s.program.length := by
    intro p' hp'
    unfold Record.roots at hp'
    rcases List.mem_append.mp hp' with hp' | hp'
    · rcases mem_itemNodes.mp hp' with hp' | ⟨κ, hp'⟩ | ⟨κ, d, hp'⟩
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hp'; exact hIn it hit
      · obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hp'; exact RTree.crossKN_below u (hT u hu) _ hx
      · obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hp'; exact RTree.readKND_below u (hT u hu) _ hx
    · obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp'
      exact portRoots_lt (hE e he) p' hpe
  have down : ∀ p' ∈ Record.roots s, ProgReach t.program p' q → ∃ p'' ∈ Record.roots s, ProgReach s.program p'' q :=
    fun p' hp' hr => ⟨p', hp', by rw [hmore] at hr; exact progReach_of_append hB (hrootlt p' hp') hr⟩
  have hrootT : ∀ {x}, x ∈ Record.itemNodes t → x ∈ Record.roots t := fun h => by
    unfold Record.roots; exact List.mem_append_left _ h
  have hp₀T : p₀ ∈ Record.roots t := by
    unfold Record.roots; refine List.mem_append_right _ ?_
    rw [hte, List.flatMap_append]; exact List.mem_append_right _ (by simp [ENode.portRoots])
  have hallT : ∀ {it : RItem}, it ∈ t.allItems → it ∈ s.allItems := by
    intro it h
    obtain ⟨g, -, hg⟩ := mem_allItems_iff.mp h
    rw [faceReading_rootCloseOp] at hg
    exact mem_allItems_of_faceReading (List.mem_filter.mp hg).1
  constructor
  · rintro ⟨x, hx, hr⟩
    unfold Record.roots at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases mem_itemNodes.mp hx with hx | ⟨κ, hx⟩ | ⟨κ, d, hx⟩
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
        exact down _ (item_root (hallT hit)) hr
      · exact down _ (hcross (crossingItems_rootCloseOp_sub s fi pos v ρ hv hx)) hr
      · have h₅ := readoutItems_rootCloseOp_sub s fi pos v ρ hv hx
        have hro : x ∈ Record.roots s := by
          unfold Record.roots; exact List.mem_append_left _ (mem_itemNodes.mpr (.inr (.inr ⟨κ, d, h₅⟩)))
        exact down _ hro hr
    · rw [hte, List.flatMap_append] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have hro : x ∈ Record.roots s := by unfold Record.roots; exact List.mem_append_right _ hx
        exact down _ hro hr
      · have hx' : x = p₀ := by simpa [ENode.portRoots] using hx
        subst hx'
        exact ⟨p, hcross hc, hp₀down hq hr⟩
  · rintro ⟨x, hx, hr⟩
    have hr' : ProgReach t.program x q := by rw [hmore]; exact (progReach_append hB more (hrootlt x hx)).mpr hr
    have viaP : ProgReach t.program p q → ∃ y ∈ Record.roots t, ProgReach t.program y q :=
      fun h => ⟨p₀, hp₀T, hp₀p h⟩
    unfold Record.roots at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases mem_itemNodes.mp hx with hx | ⟨κ, hx⟩ | ⟨κ, d, hx⟩
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
        by_cases hkey : it.key = ρ.1
        · obtain ⟨u, hu, hiu⟩ := List.mem_flatMap.mp (hIT it hit)
          obtain ⟨h1, h2⟩ := RTree.ritems_node_mem u hiu
          cases hside : it.side with
          | none =>
            obtain ⟨d, hd⟩ := h2 hside
            rw [hkey] at hd
            exact absurd (cross_read_disjoint hk hc (List.mem_flatMap.mpr ⟨u, hu, hd⟩)) id
          | some b =>
            have hcu := h1 (by simp [hside])
            rw [hkey] at hcu
            have := crossing_node_unique hk hc (List.mem_flatMap.mpr ⟨u, hu, hcu⟩)
            rw [← this] at hr'
            exact viaP hr'
        · obtain ⟨g, hg, hitg⟩ := mem_allItems_iff.mp hit
          have hitg' : it ∈ Record.faceReading (t.faces.getD g ([], [], 0)) := by
            rw [faceReading_rootCloseOp]; exact List.mem_filter.mpr ⟨hitg, by simpa using hkey⟩
          exact ⟨it.node, hrootT (mem_itemNodes.mpr (.inl (List.mem_map.mpr ⟨it, mem_allItems_of_faceReading hitg', rfl⟩))),
            hr'⟩
      · by_cases hkey : κ = ρ.1
        · subst hkey
          rw [crossing_node_unique hk hx hc] at hr'
          exact viaP hr'
        · exact ⟨x, hrootT (mem_itemNodes.mpr (.inr (.inl ⟨κ, crossingItems_rootCloseOp_kept s fi pos v ρ hv hx hkey⟩))),
            hr'⟩
      · by_cases hkey : κ = ρ.1
        · subst hkey; exact absurd (cross_read_disjoint hk hc hx) id
        · exact ⟨x, hrootT (mem_itemNodes.mpr (.inr (.inr ⟨κ, d,
            readoutItems_rootCloseOp_kept s fi pos v ρ hv hx hkey⟩))), hr'⟩
    · refine ⟨x, ?_, hr'⟩
      unfold Record.roots; refine List.mem_append_right _ ?_
      rw [hte, List.flatMap_append]; exact List.mem_append_left _ hx

/-- **A leaf of the old program is shared after the close exactly when it was shared before.** -/
theorem sharedLeaf_rootCloseOp (hB : Backward s.program) (hE : ∀ e ∈ s.exprs, e.NodesBelow s.program.length)
    (hT : ∀ t ∈ s.trees, t.NodesBelow s.program.length) (hIn : ∀ it ∈ s.allItems, it.node < s.program.length)
    (hIT : ∀ it ∈ s.allItems, it ∈ s.rtrees.flatMap RTree.ritems)
    (hv : ∀ w ∈ s.vertexTrees, w.1 = v → ∀ k ∈ w.2.keys, k = ρ.1) (hk : (s.trees.flatMap RTree.keys).Nodup)
    (hc : (ρ.1, ρ.2.1) ∈ Record.crossingItems s) {fm : BVForm} (hform : s.formOfNode (s.contentOf fi) = some fm)
    {q : ℕ} (hq : q < s.program.length) :
    Record.SharedLeaf K (s.rootCloseOp fi pos v ρ) q ↔ Record.SharedLeaf K s q := by
  have hpl : ρ.2.1 < s.program.length := by
    obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hc
    exact RTree.crossKN_below u (hT u hu) _ hx
  refine sharedLeaf_congr_roots ?_ fun _ => roots_rootCloseOp_iff s fi pos v ρ hB hE hT hIn hIT hv hk hc hform hq
  obtain ⟨hprog, -⟩ := mgClose_form s fi pos ρ.2.1 (!ρ.2.2) hform
  show (s.mgClose fi pos ρ.2.1 (!ρ.2.2)).program.getD q .empty = s.program.getD q .empty
  rw [hprog]; split
  · exact List.getD_append _ _ _ _ hq
  · rfl

end RootShared

/-- **The letters of the readings after the close**: those of the items other than the two of the root. -/
theorem readingSlots_rootCloseOp {P : PlusData} (Cat : PlusCatalogue P) (s : Record) (fi pos v : ℕ)
    (ρ : ℕ × ℕ × Bool) (hIn : ∀ it ∈ s.allItems, it.node < s.program.length) (f : ℕ) :
    Record.readingSlots Cat (s.rootCloseOp fi pos v ρ) f =
      Record.itemSlots Cat s ((Record.faceReading (s.faces.getD f ([], [], 0))).filter fun it => decide (it.key ≠ ρ.1)) := by
  rw [readingSlots_eq_itemSlots, faceReading_rootCloseOp]
  obtain ⟨more, hm⟩ := (mgClose_agree s fi pos ρ.2.1 (!ρ.2.2)).program
  exact itemSlots_congr Cat fun it hit =>
    itemLen_append Cat (r' := s.rootCloseOp fi pos v ρ) hm (hIn it (mem_allItems_of_faceReading (List.mem_filter.mp hit).1))

end SymPlGH.Paper.Section14Record
