module

public import SymPlGH.Paper.Section14RecordNodesShadedLeafItems
public import SymPlGH.Paper.Section14RecordNodesShadedBigonFinal

/-!
# The nodes whose duals the shaded doubled leaf writes (Lemma 14.39 (b))

Every node whose dual the pipeline of the shaded doubled leaf writes (`Record.slDualNodes`) is the node of an item of a
reading of the record before the move, the node of the string of `I`, or the node of the string of a tree of the left
side (`Record.slDualNodes_slNode`): the items of the closed trees are those of the re-rooted vertex trees, whose
crossings and readout leaves are those of the trees before the move, and those of the grafts, which are the crossings
by these strings and the items of the hanging trees; every crossing and every readout leaf of a tree of a record
denoting a state is read in a reading (`Record.treeNodes_read`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-- The node is the node of an item of a reading of the record. -/
def Record.ItemNode (r : Record) (a : ℕ) : Prop := ∃ f ∈ r.faces, ∃ it ∈ Record.faceReading f, it.node = a

mutual
/-- An item of a tree is a side of one of its crossings or one of its readout leaves. -/
theorem RTree.ritems_cross_or_read : ∀ t : RTree, ∀ it ∈ t.ritems,
    (∃ c ∈ t.crossT, c.2.1 = it.node) ∨ ∃ q ∈ t.readoutsKND, q.2.1 = it.node
  | .equality cs, it, h => RForest.ritems_cross_or_read cs it h
  | .crossing key p inv c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | h | rfl
    · exact .inl ⟨(key, p, inv), by simp [RTree.crossT], rfl⟩
    · rcases RTree.ritems_cross_or_read c it h with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
      · exact .inl ⟨x, by simp [RTree.crossT, hx], e⟩
      · exact .inr ⟨x, by simpa [RTree.readoutsKND] using hx, e⟩
    · exact .inl ⟨(key, p, inv), by simp [RTree.crossT], rfl⟩
  | .readout key k p dd, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h
    exact .inr ⟨(key, p, dd), by simp [RTree.readoutsKND], rfl⟩
  | .corner _, it, h => by simp [RTree.ritems] at h
theorem RForest.ritems_cross_or_read : ∀ cs : RForest, ∀ it ∈ cs.ritems,
    (∃ c ∈ cs.crossT, c.2.1 = it.node) ∨ ∃ q ∈ cs.readoutsKND, q.2.1 = it.node
  | .nil, it, h => by simp [RForest.ritems] at h
  | .cons t rest, it, h => by
    simp only [RForest.ritems, List.mem_append] at h
    rcases h with h | h
    · rcases RTree.ritems_cross_or_read t it h with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
      · exact .inl ⟨x, by simp [RForest.crossT, hx], e⟩
      · exact .inr ⟨x, by simp [RForest.readoutsKND, hx], e⟩
    · rcases RForest.ritems_cross_or_read rest it h with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
      · exact .inl ⟨x, by simp [RForest.crossT, hx], e⟩
      · exact .inr ⟨x, by simp [RForest.readoutsKND, hx], e⟩
end

mutual
/-- A readout leaf of a tree stands in its contour. -/
theorem RTree.readout_mem_citems : ∀ t : RTree, ∀ q ∈ t.readoutsKND,
    (Sum.inl (⟨q.1, none, q.2.1⟩ : RItem) : RItem ⊕ ℕ) ∈ t.citems
  | .equality cs, q, hq => RForest.readout_mem_citems cs q hq
  | .crossing key p inv t, q, hq => by
    simp only [RTree.readoutsKND] at hq
    simp only [RTree.citems, List.mem_cons, List.mem_append]
    exact .inr (.inl (RTree.readout_mem_citems t q hq))
  | .readout key k p dd, q, hq => by
    simp only [RTree.readoutsKND, List.mem_singleton] at hq
    subst hq; simp [RTree.citems]
  | .corner _, q, hq => by simp [RTree.readoutsKND] at hq
theorem RForest.readout_mem_citems : ∀ cs : RForest, ∀ q ∈ cs.readoutsKND,
    (Sum.inl (⟨q.1, none, q.2.1⟩ : RItem) : RItem ⊕ ℕ) ∈ cs.citems
  | .nil, q, hq => by simp [RForest.readoutsKND] at hq
  | .cons t rest, q, hq => by
    simp only [RForest.readoutsKND, List.mem_append] at hq
    simp only [RForest.citems, List.mem_append]
    rcases hq with hq | hq
    · exact .inl (RTree.readout_mem_citems t q hq)
    · exact .inr (RForest.readout_mem_citems rest q hq)
end

mutual
theorem RTree.mem_contour_clearStubs : ∀ t : RTree, ∀ x ∈ t.clearStubs.contour, x ∈ t.contour
  | .equality cs, x, h => RForest.mem_contour_clearStubs cs x h
  | .crossing key p inv c, x, h => by
    simp only [RTree.clearStubs] at h
    split at h
    · simp [RTree.contour, RForest.contour] at h
    · simp only [RTree.contour, List.mem_cons, List.mem_append, List.mem_singleton] at h ⊢
      rcases h with h | h | h
      · exact .inl h
      · exact .inr (.inl (RTree.mem_contour_clearStubs c x h))
      · exact .inr (.inr h)
  | .readout _ _ _ _, x, h => h
  | .corner _, x, h => h
theorem RForest.mem_contour_clearStubs : ∀ cs : RForest, ∀ x ∈ cs.clearStubs.contour, x ∈ cs.contour
  | .nil, x, h => h
  | .cons t rest, x, h => by
    simp only [RForest.clearStubs, RForest.contour, List.mem_append] at h ⊢
    rcases h with h | h
    · exact .inl (RTree.mem_contour_clearStubs t x h)
    · exact .inr (RForest.mem_contour_clearStubs rest x h)
end

theorem RTree.contour_node_item (t : RTree) {x : ℕ × Bool} (hx : x ∈ t.contour) : ∃ it ∈ t.ritems, it.node = x.1 := by
  have h := RTree.ritems_node_contour t
  have : x.1 ∈ t.contour.map (·.1) := List.mem_map_of_mem hx
  rw [← h] at this
  obtain ⟨it, hit, e⟩ := List.mem_map.mp this
  exact ⟨it, hit, e⟩

/-- **Every crossing and every readout leaf of a tree of a record denoting a state is read in a reading.** -/
theorem Record.treeNodes_read {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
    [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt} (hd : DenotesE Kt K r nm e st)
    (hu : UInv Kt letters decs PM st) (hng : NoGhost st) (hs : StageInv K letters r) :
    ∀ t ∈ r.trees, (∀ c ∈ t.crossT, r.ItemNode c.2.1) ∧ ∀ q ∈ t.readoutsKND, r.ItemNode q.2.1 := by
  intro t ht
  refine ⟨fun c hc => ?_, fun q hq => ?_⟩
  · obtain ⟨f, hf, its, hits, hm⟩ := Record.crossSides_read hd hu hng hs t ht c hc false
    exact ⟨f, hf, _, (infix_faceReading_of_mem hits).subset hm, rfl⟩
  · have hm := RTree.readout_mem_citems t q hq
    have hm' : (⟨q.1, none, q.2.1⟩ : RItem) ∈ (contourRuns t.citems).flatten := by
      rw [← filterMap_left_runs]; exact List.mem_filterMap.mpr ⟨_, hm, rfl⟩
    obtain ⟨G, hG, hiG⟩ := List.mem_flatten.mp hm'
    obtain ⟨f, hf, its, hits, hGi⟩ := runs_in_entries hd hu hng hs t ht G hG (List.ne_nil_of_mem hiG)
    exact ⟨f, hf, _, (infix_faceReading_of_mem hits).subset (hGi.subset hiG), rfl⟩

namespace Record

variable {K : RecordKit} {r : Record} {d : ℕ}

section Class

variable (hI : RunInv K r) (h : SLShape r d)
  (hcov : ∀ t ∈ r.trees, (∀ c ∈ t.crossT, r.ItemNode c.2.1) ∧ ∀ q ∈ t.readoutsKND, r.ItemNode q.2.1)
include hI h hcov

omit hI h in
theorem slItem_of_tree {t : RTree} (ht : t ∈ r.trees) {it : RItem} (hit : it ∈ t.ritems) : r.ItemNode it.node := by
  rcases RTree.ritems_cross_or_read t it hit with ⟨c, hc, e⟩ | ⟨q, hq, e⟩
  · rw [← e]; exact (hcov t ht).1 c hc
  · rw [← e]; exact (hcov t ht).2 q hq

omit h in
/-- An item of a re-rooted vertex tree has the node of an item of a reading before the move. -/
theorem slItem_of_reroot {i r' : ℕ} (hi : i < r.vertexTrees.length)
    (hk : (r.vertexTrees.getD i (0, .equality .nil)).1 ≠ r' →
      r.graph.sbCname r' ∈ (r.vertexTrees.getD i (0, .equality .nil)).2.cornerNames) {it : RItem}
    (hit : it ∈ (sbRerootAt r.graph r.sbKeyBound (r.vertexTrees.getD i (0, .equality .nil)) r').1.2.ritems) :
    r.ItemNode it.node := by
  have hXr : (r.vertexTrees.getD i (0, .equality .nil)).2 ∈ r.trees := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi))
  have hnX := flatMap_nodup_mem hI.keysNodup _ hXr
  rcases RTree.ritems_cross_or_read _ it hit with ⟨c, hc, e⟩ | ⟨q, hq, e⟩
  · have hp := sbRerootAt_crossData_perm r.graph r.sbKeyBound (r.vertexTrees.getD i (0, .equality .nil)) r' hk hnX
    rw [RTree.crossData_eq_crossT] at hp
    obtain ⟨y, hy, hyc⟩ := List.mem_map.mp (hp.subset hc)
    rw [RTree.crossData_eq_crossT] at hy
    have hn : y.2.1 = c.2.1 := by
      rw [← hyc]; unfold crossFlip; split <;> rfl
    rw [← e, ← hn]; exact (hcov _ hXr).1 y hy
  · have hp := sbRerootAt_readouts_perm r.graph r.sbKeyBound (r.vertexTrees.getD i (0, .equality .nil)) r' hk
    rw [← e]; exact (hcov _ hXr).2 q (hp.subset hq)

omit hI h in
/-- An item of a hanging tree of the bigon has the node of an item of a reading before the move. -/
theorem slItem_of_hang {g : Bool × RTree} (hg : g ∈ (r.sbParts d).J ++ (r.sbParts d).I) {it : RItem}
    (hit : it ∈ g.2.ritems) : r.ItemNode it.node := by
  refine slItem_of_tree hcov ?_ hit
  rcases List.mem_append.mp hg with hg | hg
  · exact r.mem_trees_lookup (r.graph.sbE₂ d) g hg
  · exact r.mem_trees_lookup (r.graph.sbE₁ d) g hg

omit hI h in
/-- An item of a graft has the node of an item before the move, of the string of `I`, or of a string of a tree of
the left side. -/
theorem slItem_of_graft {it : RItem} (hit : it ∈ (r.sbParts d).xg.ritems ∨ it ∈ (r.sbParts d).yg.ritems) :
    r.SlNode d it.node := by
  rcases hit with hit | hit
  · rw [sb_xg_ritems] at hit
    simp only [List.mem_append] at hit
    rcases hit with (hit | hit) | hit
    · unfold sbSide2b at hit
      cases hs : (r.sbParts d).sI.1 with
      | none => rw [hs] at hit; simp at hit
      | some p => rw [hs] at hit; simp at hit; subst hit; exact .inr (.inl hs)
    · obtain ⟨g, hg, hit⟩ := List.mem_flatMap.mp hit
      exact .inl (slItem_of_hang hcov (List.mem_filter.mp hg).1 hit)
    · unfold sbSide2b at hit
      cases hs : (r.sbParts d).sI.1 with
      | none => rw [hs] at hit; simp at hit
      | some p => rw [hs] at hit; simp at hit; subst hit; exact .inr (.inl hs)
  · rcases ygR_node _ _ _ it hit with ⟨g, hg, hit⟩ | hn
    · exact .inl (slItem_of_hang hcov hg hit)
    · exact .inr (.inr hn)

/-- An item of a vertex tree of the bigon, re-rooted, with its graft beside or in it. -/
theorem slItem_of_vx {it : RItem} (hit : it ∈ (r.sbParts d).vx.1.2.ritems) : r.ItemNode it.node := by
  rw [Record.sbParts_vx] at hit
  exact slItem_of_reroot hI hcov h.ix_lt h.rootX hit

theorem slItem_of_vy {it : RItem} (hit : it ∈ (r.sbParts d).vy.1.2.ritems) : r.ItemNode it.node := by
  rw [Record.sbParts_vy] at hit
  exact slItem_of_reroot hI hcov h.iy_lt h.rootY hit

omit hI h hcov in
theorem closedWith_ritems (t g : RTree) : (closedWith t g).ritems = t.ritems ++ g.ritems := by
  simp [closedWith, RTree.ritems, RForest.ritems]

/-- **An item of a closed tree of the move.** -/
theorem slItem_of_closed {it : RItem} (hit : it ∈ (r.slTu₀ d).ritems ∨ it ∈ (r.slTh₀ d).ritems) :
    r.SlNode d it.node := by
  have hv : ∀ b : Bool, it ∈ (closedWith (if b then (r.slParts d).vy else (r.slParts d).vx).1.2
      (if b then (r.slParts d).yg else (r.slParts d).xg)).ritems ∨
      it ∈ (closedWith (if b then (r.slParts d).vx else (r.slParts d).vy).1.2
      (if b then (r.slParts d).xg else (r.slParts d).yg)).ritems → r.SlNode d it.node := by
    intro b hb
    have e₁ : (r.slParts d).vx = (r.sbParts d).vx := rfl
    have e₂ : (r.slParts d).vy = (r.sbParts d).vy := rfl
    have e₃ : (r.slParts d).xg = (r.sbParts d).xg := rfl
    have e₄ : (r.slParts d).yg = (r.sbParts d).yg := rfl
    rw [e₁, e₂, e₃, e₄] at hb
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb <;>
    rw [closedWith_ritems, closedWith_ritems] at hb <;> simp only [List.mem_append] at hb <;>
    rcases hb with (hb | hb) | (hb | hb)
    all_goals first
      | exact .inl (slItem_of_vx hI h hcov hb)
      | exact .inl (slItem_of_vy hI h hcov hb)
      | exact slItem_of_graft hcov (.inl hb)
      | exact slItem_of_graft hcov (.inr hb)
  exact hv (r.graph.slSide d) (by unfold Record.slTu₀ Record.slTh₀ at hit; exact hit)

/-- **A crossing of a tree of the move before its normal form.** -/
theorem slCross_of_pre {c : ℕ × ℕ × Bool} (hc : c ∈ (r.slTx d).crossT ∨ c ∈ (r.slTy d).crossT) :
    r.SlNode d c.2.1 := by
  have near : ∀ t : RTree, c ∈ t.crossT → ∃ it ∈ t.ritems, it.node = c.2.1 :=
    fun t ht => ⟨_, RTree.near_mem_ritems t c ht, rfl⟩
  have hcl : ∀ (t g : RTree), c ∈ (closedWith t g).crossT → c ∈ t.crossT ∨ c ∈ g.crossT := by
    intro t g h'; simpa [closedWith, RTree.crossT, RForest.crossT] using h'
  have fromX : c ∈ (r.sbParts d).vx.1.2.crossT ∨ c ∈ (r.sbParts d).xg.crossT → r.SlNode d c.2.1 := by
    rintro (h' | h')
    · obtain ⟨it, hit, e⟩ := near _ h'; rw [← e]; exact .inl (slItem_of_vx hI h hcov hit)
    · obtain ⟨it, hit, e⟩ := near _ h'; rw [← e]; exact slItem_of_graft hcov (.inl hit)
  have fromY : c ∈ (r.sbParts d).vy.1.2.crossT ∨ c ∈ (r.sbParts d).yg.crossT → r.SlNode d c.2.1 := by
    rintro (h' | h')
    · obtain ⟨it, hit, e⟩ := near _ h'; rw [← e]; exact .inl (slItem_of_vy hI h hcov hit)
    · obtain ⟨it, hit, e⟩ := near _ h'; rw [← e]; exact slItem_of_graft hcov (.inr hit)
  rcases hc with hc | hc
  · unfold Record.slTx at hc
    split at hc
    · exact fromX (hcl _ _ hc)
    · rcases (RTree.mem_crossT_substCorner _ _ _ c).mp hc with h' | ⟨-, h'⟩
      · exact fromX (.inl h')
      · exact fromX (.inr h')
  · unfold Record.slTy at hc
    split at hc
    · exact fromY (hcl _ _ hc)
    · rcases (RTree.mem_crossT_substCorner _ _ _ c).mp hc with h' | ⟨-, h'⟩
      · exact fromY (.inl h')
      · exact fromY (.inr h')

/-- **Every node whose dual the pipeline writes is of `SlNode`.** -/
theorem slDualNodes_slNode {a : ℕ} (ha : r.slDualNodes d a) : r.SlNode d a := by
  have hW : ∀ it ∈ (r.slW d).2.1.flatten, r.ItemNode it.node := by
    intro it hit
    unfold Record.slW at hit
    by_cases hlt : SymPlGH.Paper.Section14Record.faceOf r (r.graph.L d) < r.faces.length
    · exact ⟨_, getD_mem_face _ _ _ hlt, it, mem_faceReading_of_flatten hit, rfl⟩
    · rw [List.getD_eq_default _ _ (by omega)] at hit; simp at hit
  rcases ha with ⟨it, hit, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · simp only [List.mem_append] at hit
    rcases hit with (hit | hit) | hit
    · exact .inl (hW it (mem_flatten_of_dropRev hit))
    · unfold Record.slA at hit
      obtain ⟨g, hg, hit⟩ := List.mem_flatMap.mp hit
      exact .inl (slItem_of_tree hcov (r.mem_trees_lookup _ g hg) hit)
    · unfold Record.slSegR at hit
      have hm := List.mem_of_mem_drop hit
      have hm' : it ∈ (r.slEn d).flatten := mem_flatten_of_getDNil hm
      unfold Record.slEn endAt at hm'
      simp only at hm'
      obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hm'
      exact .inl (hW it (List.mem_flatten.mpr ⟨l, (List.mem_rotate).mp hl, hil⟩))
  · simp only [List.mem_append] at hx
    have hcont : ∀ t : RTree, (∀ it ∈ t.ritems, r.SlNode d it.node) → x ∈ t.contour → r.SlNode d x.1 := by
      intro t ht hxt
      obtain ⟨it, hit, e⟩ := RTree.contour_node_item t hxt
      rw [← e]; exact ht it hit
    have hu : ∀ it ∈ (r.slTu₀ d).ritems, r.SlNode d it.node := fun it h' => slItem_of_closed hI h hcov (.inl h')
    have hh : ∀ it ∈ (r.slTh₀ d).ritems, r.SlNode d it.node := fun it h' => slItem_of_closed hI h hcov (.inr h')
    have hhang : ∀ fs : List (Bool × RTree), (∀ g ∈ fs, g ∈ (r.sbParts d).J ++ (r.sbParts d).I) →
        ∀ y ∈ stretchContour fs, r.SlNode d y.1 := by
      intro fs hfs y hy
      obtain ⟨g, hg, hyg⟩ := List.mem_flatMap.mp hy
      obtain ⟨it, hit, e⟩ := RTree.contour_node_item g.2 hyg
      rw [← e]; exact .inl (slItem_of_hang hcov (hfs g hg) hit)
    have hdl : ∀ (l : List (ℕ × Bool)) (y : ℕ × Bool), y ∈ dualList l → ∃ z ∈ l, z.1 = y.1 := by
      intro l y hy
      unfold dualList at hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact ⟨z, List.mem_reverse.mp hz, rfl⟩
    have hlefts : ∀ g ∈ ((r.slParts d).J ++ (r.slParts d).I).filter (fun f => !f.1),
        g ∈ (r.sbParts d).J ++ (r.sbParts d).I := fun g hg => (List.mem_filter.mp hg).1
    have hIs : ∀ g ∈ (r.slParts d).I, g ∈ (r.sbParts d).J ++ (r.sbParts d).I :=
      fun g hg => List.mem_append_right _ hg
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact hcont _ hu (RTree.mem_contour_clearStubs _ x hx)
    · exact hcont _ hh (RTree.mem_contour_clearStubs _ x hx)
    · exact hcont _ hh hx
    · unfold Record.slCfine at hx
      split at hx <;> simp only [List.mem_append] at hx
      · rcases hx with hx | hx
        · exact hhang _ hlefts x hx
        · obtain ⟨z, hz, e⟩ := hdl _ x hx; rw [← e]; exact hhang _ hIs z hz
      · rcases hx with hx | hx
        · exact hhang _ hIs x hx
        · obtain ⟨z, hz, e⟩ := hdl _ x hx; rw [← e]; exact hhang _ hlefts z hz
    · unfold Record.slV at hx
      exact hcont _ hu (List.mem_of_mem_take hx)
  · unfold Record.slStubs at hx
    have e : (r.slParts d).steps = ((r.slTx d).norm (r.sbS₀ d)).2.2 ++
        ((r.slTy d).norm ((r.slTx d).norm (r.sbS₀ d)).2.1).2.2 := rfl
    rw [e, stubs_append, RTree.stubs_norm, RTree.stubs_norm] at hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨c, hc, hck⟩ := List.mem_map.mp ((RTree.crossT_kn _).symm ▸ RTree.deadCross_kn _ x hx)
      have := slCross_of_pre hI h hcov (.inl hc)
      rw [show c.2.1 = x.2.1 from congrArg Prod.snd hck] at this; exact this
    · obtain ⟨c, hc, hck⟩ := List.mem_map.mp ((RTree.crossT_kn _).symm ▸ RTree.deadCross_kn _ x hx)
      have := slCross_of_pre hI h hcov (.inr hc)
      rw [show c.2.1 = x.2.1 from congrArg Prod.snd hck] at this; exact this

end Class

end Record

end SymPlGH.Paper.Section14Record
