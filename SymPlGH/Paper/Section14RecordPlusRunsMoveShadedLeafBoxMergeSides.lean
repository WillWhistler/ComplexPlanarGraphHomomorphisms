module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxMergeTrees
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPostSteps
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsCloses
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergePost
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedFresh

/-!
# The runs of the shaded doubled leaf: the keys across the merge after the box (proof of Lemma 14.23)

Away from the final digon, the record after the box (`Record.slBoxRec`) and the record after the merge
(`Record.slPostMerge`) agree on every key other than those of the fresh crossings and of the removed crossings of the
hub: the same crossings, readout leaves and passages (`Record.slBoxMerge_kept`), since the trees after the box without
the fresh crossings carry the crossings and readout leaves of the trees after the merge
(`Record.slBox_post_cross`). The keys of the fresh crossings and of the removed crossings of the hub are gone after the
merge and are keys of no readout leaf after the box (`Record.slBoxMerge_goneNew`, `Record.slBoxMerge_goneRead`); the
removed crossings stand after the box with their passages (`Record.slBoxMerge_stubInvs`); and the crossings and readout
leaves after the merge lie on the program of the content before the closings (`Record.slBoxMerge_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- A lookup of a key whose entries all carry one value. -/
theorem lookup_eq_of_unique {l : List (ℕ × Bool)} {a : ℕ} {v : Bool} (hm : (a, v) ∈ l)
    (hu : ∀ w, (a, w) ∈ l → w = v) : l.lookup a = some v := by
  obtain ⟨w, hw⟩ := lookup_some_of_mem_sb l hm
  rw [hw, hu w (mem_of_lookup_sb l hw)]

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) {r : Record} (R : Record) {d : ℕ} (N : ℕ)

set_option hygiene false in
local notation "SB" => r.slBoxRec ops scale R d N
set_option hygiene false in
local notation "PS" => r.slBoxPs ops scale R d N
set_option hygiene false in
local notation "PM" => r.slPostMerge d ops scale N
set_option hygiene false in
local notation "T0" => (r.slBoxTrees₀ d).map Prod.snd ++ (r.slBoxStretches d).flatMap fun s => s.2.map Prod.snd

theorem crossT_fresh (ps : List (ℕ × ℕ)) :
    (ps.map (fun x => RTree.crossing x.1 x.2 true (.equality .nil))).flatMap RTree.crossT =
      ps.map fun x => (x.1, x.2, true) := by
  induction ps with
  | nil => rfl
  | cons x ps ih => simp [RTree.crossT, RForest.crossT, ih]

/-- The crossings after the box: those of the trees without the fresh crossings, and the fresh crossings. -/
theorem slBoxRec_crossT (c : ℕ × ℕ × Bool) :
    c ∈ (SB).trees.flatMap RTree.crossT ↔ c ∈ (T0).flatMap RTree.crossT ∨ c ∈ (PS).map fun x => (x.1, x.2, true) := by
  rw [slBoxRec_trees_fin, List.flatMap_append, List.flatMap_append, crossT_fresh, List.flatMap_append]
  simp only [List.mem_append]
  tauto

/-- The readout leaves after the box: those of the trees without the fresh crossings. -/
theorem slBoxRec_readsT (x : ℕ × ℕ × ℕ) :
    x ∈ (SB).trees.flatMap RTree.readoutsKND ↔ x ∈ (T0).flatMap RTree.readoutsKND := by
  rw [slBoxRec_trees_fin, List.flatMap_append, List.flatMap_append, readoutsKND_fresh, List.append_nil,
    List.flatMap_append]

theorem slPostMerge_crossT (c : ℕ × ℕ × Bool) :
    c ∈ ((treesState (r.slPostTrees d) (r.slHubS d)).dropKeys (r.slHubStubKeys d)).cross ↔
      c ∈ (r.slPostTrees d).flatMap RTree.crossT ∧ c.1 ∉ r.slHubStubKeys d := by
  unfold NState.dropKeys treesState
  simp [List.mem_filter]

omit ops scale R N in
theorem slPostTrees_cross_keys (hI : RunInv K r) (h : SLShape r d)
    (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1)) :
    (((r.slPostTrees d).flatMap RTree.crossT).map Prod.fst).Nodup := by
  have hk := (slPostTrees_keys hI h hcnt).1
  have hperm : ∀ u : RTree, u.keys.Perm ((u.crossT.map Prod.fst) ++ (u.readoutsKND.map Prod.fst)) := by
    intro u; refine (RTree.keys_perm u).trans ?_; rw [RTree.crossData_eq_crossT]
  have hp := (flatMap_perm_of hperm (r.slPostTrees d)).trans (flatMap_append_perm_of _ _ _)
  have hnd := (List.nodup_append.mp (hp.nodup_iff.mp hk)).1
  rwa [List.map_flatMap]

variable (hI : RunInv K r) (h : SLShape r d)
  (hU : ubKeep r.graph d (r.graph.sbE₁ d) = false ∧ ubKeep r.graph d (r.graph.sbE₂ d) = false)
  (hfin : r.graph.slFinal d = false)
  (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
  (hfresh : ∀ κ ∈ (PS).map Prod.fst, κ ∉ (T0).flatMap RTree.keys)
include hI h hU hfin hcnt hfresh

omit hfresh in
/-- A crossing after the box off the fresh keys is a crossing after the merge, and conversely. -/
theorem slBox_cross_post (c : ℕ × ℕ × Bool) (hc : c.1 ∉ (PS).map Prod.fst) :
    c ∈ (SB).trees.flatMap RTree.crossT ↔ c ∈ (r.slPostTrees d).flatMap RTree.crossT := by
  rw [slBoxRec_crossT, ← slBox_post_cross hI h hU hfin hcnt]
  constructor
  · rintro (h' | h')
    · exact h'
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h'
      exact absurd (List.mem_map_of_mem hx) hc
  · exact .inl

/-- No key of a crossing after the merge is a fresh key. -/
theorem slPost_cross_notFresh {c : ℕ × ℕ × Bool} (hc : c ∈ (r.slPostTrees d).flatMap RTree.crossT) :
    c.1 ∉ (PS).map Prod.fst := by
  intro hκ
  obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp ((slBox_post_cross hI h hU hfin hcnt c).mpr hc)
  exact hfresh _ hκ (List.mem_flatMap.mpr ⟨t, ht, RTree.crossT_keys t c hct⟩)

theorem slPost_reads_notFresh {x : ℕ × ℕ × ℕ} (hx : x ∈ (r.slPostTrees d).flatMap RTree.readoutsKND) :
    x.1 ∉ (PS).map Prod.fst := by
  intro hκ
  obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp ((slBox_post_reads hI h hU hfin hcnt x).mpr hx)
  obtain ⟨a, b, c⟩ := x
  exact hfresh _ hκ (List.mem_flatMap.mpr ⟨t, ht, readoutsKND_key hxt⟩)

omit hI hU hfin hcnt hfresh in
theorem slHubPre_mem_post : r.slHubPre d ∈ r.slPostTrees d := by
  obtain ⟨A, B, hAB⟩ := Record.slTreesWithHub_split r d
    (by unfold slIh; split <;> [exact h.ix_lt; exact h.iy_lt])
    (by unfold slIl; split <;> [exact h.iy_lt; exact h.ix_lt])
    (by unfold slIh slIl; split <;> [exact h.ix_ne; exact h.ix_ne.symm])
  rw [show r.slPostTrees d = r.slTreesWithHub d (r.slHubPre d) from rfl, hAB]
  simp

omit hU hfin hcnt hfresh in
/-- The removed crossings of the hub are crossings of the trees after the merge. -/
theorem slStubsH_post {e : ℕ × ℕ × Bool} (he : e ∈ r.slStubsH d) : e ∈ (r.slPostTrees d).flatMap RTree.crossT := by
  rw [sl_stubsH_eq hI h] at he
  exact List.mem_flatMap.mpr ⟨_, slHubPre_mem_post h, RTree.deadCross_crossT _ e he⟩

omit hfresh in
/-- **A key other than a fresh key or the key of a removed crossing of the hub keeps its crossings, readout leaves
and side letters across the merge.** -/
theorem slBoxMerge_kept (hRp : (PM).program = (SB).program) :
    ∀ κ, κ ∉ (PS).map Prod.fst → κ ∉ (r.slStubsH d).map Prod.fst → Record.SideAgree (SB) (PM) κ := by
  intro κ hκ hκs
  have hκs' : κ ∉ r.slHubStubKeys d := fun hm => hκs ((slStubsH_mem hI h).mpr hm)
  have both : ∀ p v, (κ, p, v) ∈ ((treesState (r.slPostTrees d) (r.slHubS d)).dropKeys (r.slHubStubKeys d)).cross ↔
      (κ, p, v) ∈ (SB).trees.flatMap RTree.crossT := by
    intro p v
    rw [slPostMerge_crossT, slBox_cross_post ops scale R N hI h hU hfin hcnt _ hκ]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', hκs'⟩⟩
  refine ⟨hRp, fun p => ?_, fun p d' => ?_, fun c => ?_⟩
  · unfold slPostMerge
    rw [Record.withState_cross, mem_crossingItems_iff_sb]
    simp only [List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨c, hc, e₁, e₂⟩; exact ⟨c.2.2, (both _ _).mp (by subst e₁ e₂; exact hc)⟩
    · rintro ⟨v, hv⟩; exact ⟨_, (both p v).mpr hv, rfl, rfl⟩
  · unfold slPostMerge
    rw [Record.withState_reads]
    show (κ, p, d') ∈ (r.slPostTrees d).flatMap RTree.readoutsKND ↔ (κ, p, d') ∈ (SB).trees.flatMap RTree.readoutsKND
    rw [slBoxRec_readsT, slBox_post_reads hI h hU hfin hcnt]
  · unfold Record.sideDual
    have hl : (Record.crossingInvs (PM)).lookup κ = (Record.crossingInvs (SB)).lookup κ := by
      unfold slPostMerge
      rw [Record.withState_invs]
      refine lookup_congr_sb (fun v => ?_) (fun v w hv hw => ?_)
      · rw [mem_crossingInvs_iff_sb]
        simp only [List.mem_map, Prod.mk.injEq]
        constructor
        · rintro ⟨c, hc, e₁, e₂⟩; exact ⟨c.2.1, (both _ _).mp (by subst e₁ e₂; exact hc)⟩
        · rintro ⟨p, hp⟩; exact ⟨_, (both p v).mpr hp, rfl, rfl⟩
      · obtain ⟨c, hc, e₁⟩ := List.mem_map.mp hv
        obtain ⟨c', hc', e₂⟩ := List.mem_map.mp hw
        simp only [Prod.mk.injEq] at e₁ e₂
        have hc₀ := ((slPostMerge_crossT c).mp hc).1
        have hc₀' := ((slPostMerge_crossT c').mp hc').1
        have := eq_of_mem_of_fst_nodup (slPostTrees_cross_keys hI h hcnt) hc₀ hc₀' (e₁.1.trans e₂.1.symm)
        rw [← e₁.2, ← e₂.2, this]
    rw [hl]

omit hU hfin hfresh in
/-- A removed crossing of the hub is a key of no readout leaf after the merge. -/
theorem slStubsH_not_read {κ : ℕ} (hκ : κ ∈ (r.slStubsH d).map Prod.fst) {p d' : ℕ}
    (hx : (κ, p, d') ∈ (r.slPostTrees d).flatMap RTree.readoutsKND) : False := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hκ
  exact trees_cross_read_disjoint (slPostTrees_keys hI h hcnt).1
    (List.mem_map.mpr ⟨e, slStubsH_post hI h he, rfl⟩) (List.mem_map.mpr ⟨_, hx, rfl⟩)

/-- **The fresh keys and the keys of the removed crossings of the hub are gone after the merge.** -/
theorem slBoxMerge_goneNew : ∀ κ, (κ ∈ (PS).map Prod.fst ∨ κ ∈ (r.slStubsH d).map Prod.fst) →
    (∀ p, (κ, p) ∉ Record.crossingItems (PM)) ∧ ∀ p d', (κ, p, d') ∉ Record.readoutItems (PM) := by
  intro κ hκ
  refine ⟨fun p hp => ?_, fun p d' hp => ?_⟩
  · unfold slPostMerge at hp
    rw [Record.withState_cross] at hp
    obtain ⟨c, hc, ec⟩ := List.mem_map.mp hp
    simp only [Prod.mk.injEq] at ec
    obtain ⟨hc, hcs⟩ := (slPostMerge_crossT c).mp hc
    rcases hκ with hκ | hκ
    · exact slPost_cross_notFresh ops scale R N hI h hU hfin hcnt hfresh hc (by rw [ec.1]; exact hκ)
    · exact hcs (by rw [ec.1]; exact (slStubsH_mem hI h).mp hκ)
  · unfold slPostMerge at hp
    rw [Record.withState_reads] at hp
    have hr : (κ, p, d') ∈ (r.slPostTrees d).flatMap RTree.readoutsKND := hp
    rcases hκ with hκ | hκ
    · exact slPost_reads_notFresh ops scale R N hI h hU hfin hcnt hfresh hr hκ
    · exact slStubsH_not_read hI h hcnt hκ hr

/-- **The fresh keys and the keys of the removed crossings of the hub are keys of no readout leaf after the box.** -/
theorem slBoxMerge_goneRead : ∀ κ, (κ ∈ (PS).map Prod.fst ∨ κ ∈ (r.slStubsH d).map Prod.fst) →
    ∀ p d', (κ, p, d') ∉ Record.readoutItems (SB) := by
  intro κ hκ p d' hp
  have hr : (κ, p, d') ∈ (r.slPostTrees d).flatMap RTree.readoutsKND :=
    (slBox_post_reads hI h hU hfin hcnt _).mp ((slBoxRec_readsT ops scale R N _).mp hp)
  rcases hκ with hκ | hκ
  · exact slPost_reads_notFresh ops scale R N hI h hU hfin hcnt hfresh hr hκ
  · exact slStubsH_not_read hI h hcnt hκ hr

/-- **The removed crossings of the hub stand after the box with their passages.** -/
theorem slBoxMerge_stubInvs : ∀ e ∈ r.slStubsH d, (Record.crossingInvs (SB)).lookup e.1 = some e.2.2 := by
  intro e he
  have hp := slStubsH_post hI h he
  have hnf := slPost_cross_notFresh ops scale R N hI h hU hfin hcnt hfresh hp
  refine lookup_eq_of_unique ((mem_crossingInvs_iff_sb _ _ _).mpr ⟨e.2.1,
    (slBox_cross_post ops scale R N hI h hU hfin hcnt _ hnf).mpr hp⟩) fun w hw => ?_
  obtain ⟨p, hp'⟩ := (mem_crossingInvs_iff_sb _ _ _).mp hw
  have hq := (slBox_cross_post ops scale R N hI h hU hfin hcnt (e.1, p, w) hnf).mp hp'
  have := eq_of_mem_of_fst_nodup (slPostTrees_cross_keys hI h hcnt) hq hp rfl
  exact congrArg (fun c : ℕ × ℕ × Bool => c.2.2) this

/-- **The fresh keys and the keys of the removed crossings of the hub are distinct.** -/
theorem slBoxMerge_keys : ((PS).map Prod.fst ++ (r.slStubsH d).map Prod.fst).Nodup := by
  refine List.nodup_append.mpr ⟨slBoxPs_keys_nodup ops scale r R d N, ?_, ?_⟩
  · rw [sl_stubsH_eq hI h]
    exact subperm_nodup (RTree.deadCross_subperm _)
      ((List.nodup_flatMap.mp (slPostTrees_keys hI h hcnt).1).1 _ (slHubPre_mem_post h))
  · intro a ha b hb hab
    subst hab
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    exact slPost_cross_notFresh ops scale R N hI h hU hfin hcnt hfresh (slStubsH_post hI h he) ha

end Record

end SymPlGH.Paper.Section14Record
