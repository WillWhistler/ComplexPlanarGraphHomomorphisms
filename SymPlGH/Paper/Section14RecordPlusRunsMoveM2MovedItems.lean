module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivRelab
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFlat
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2PieceItems
public import SymPlGH.Paper.Section14RecordMoveM2FacesY

/-!
# The moved items after the re-rooting (Lemma 14.8, Lemma 14.40, the moved interval)

The re-rooting flips the crossings on the two paths onto keys above the key bound (`M2RelabFacts.path_newKeys`). The
items of the moved interval keep their keys under the re-rooting (`M2SlotFacts.relabId`), so no crossing of the
interval lies on the paths (`M2RelabFacts.moved_off_path`): every crossing of the interval is a crossing of the
re-rooted record with its node and its passage, every readout leaf of the interval one of its readout leaves
(`M2RelabFacts.moved_cross`, `M2RelabFacts.moved_read`), and the passages of the crossings of the interval are those
the re-rooted record reads (`M2RelabFacts.moved_invs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Items and crossings of a tree -/

mutual
/-- **An item of a tree is the side of one of its crossings or one of its readout leaves.** -/
theorem RTree.ritems_data : ∀ (t : RTree), ∀ it ∈ t.ritems,
    (∀ b, it.side = some b → ∃ inv, (it.key, it.node, inv) ∈ t.crossData) ∧
    (it.side = none → ∃ e, (it.key, it.node, e) ∈ t.readoutsKND)
  | .equality cs, it, h => by
    simpa [RTree.ritems, RTree.crossData, RTree.readoutsKND] using RForest.ritems_data cs it (by simpa [RTree.ritems] using h)
  | .crossing key p inv c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · exact ⟨fun _ _ => ⟨inv, by simp [RTree.crossData]⟩, fun h => by simp at h⟩
    · obtain ⟨h1, h2⟩ := RTree.ritems_data c it h
      refine ⟨fun b hb => ?_, fun hn => ?_⟩
      · obtain ⟨i, hi⟩ := h1 b hb; exact ⟨i, by simp [RTree.crossData, hi]⟩
      · obtain ⟨e, he⟩ := h2 hn; exact ⟨e, by simpa [RTree.readoutsKND] using he⟩
    · exact ⟨fun _ _ => ⟨inv, by simp [RTree.crossData]⟩, fun h => by simp at h⟩
  | .readout key k p e, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h
    exact ⟨fun b hb => by simp at hb, fun _ => ⟨e, by simp [RTree.readoutsKND]⟩⟩
  | .corner _, it, h => by simp [RTree.ritems] at h

theorem RForest.ritems_data : ∀ (cs : RForest), ∀ it ∈ cs.ritems,
    (∀ b, it.side = some b → ∃ inv, (it.key, it.node, inv) ∈ cs.crossData) ∧
    (it.side = none → ∃ e, (it.key, it.node, e) ∈ cs.readoutsKND)
  | .nil, it, h => by simp [RForest.ritems] at h
  | .cons t rest, it, h => by
    simp only [RForest.ritems, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := RTree.ritems_data t it h
      refine ⟨fun b hb => ?_, fun hn => ?_⟩
      · obtain ⟨i, hi⟩ := h1 b hb; exact ⟨i, by simp [RForest.crossData, hi]⟩
      · obtain ⟨e, he⟩ := h2 hn; exact ⟨e, by simp [RForest.readoutsKND, he]⟩
    · obtain ⟨h1, h2⟩ := RForest.ritems_data rest it h
      refine ⟨fun b hb => ?_, fun hn => ?_⟩
      · obtain ⟨i, hi⟩ := h1 b hb; exact ⟨i, by simp [RForest.crossData, hi]⟩
      · obtain ⟨e, he⟩ := h2 hn; exact ⟨e, by simp [RForest.readoutsKND, he]⟩
end

mutual
/-- **Every crossing of a tree has an item.** -/
theorem RTree.crossData_ritem : ∀ (t : RTree), ∀ c ∈ t.crossData, ∃ it ∈ t.ritems, it.key = c.1
  | .equality cs, c, h => by
    simpa [RTree.ritems] using RForest.crossData_ritem cs c (by simpa [RTree.crossData] using h)
  | .crossing key p inv t, c, h => by
    simp only [RTree.crossData, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨⟨key, some false, p⟩, by simp [RTree.ritems], rfl⟩
    · obtain ⟨it, hit, e⟩ := RTree.crossData_ritem t c h
      exact ⟨it, by simp [RTree.ritems, hit], e⟩
  | .readout _ _ _ _, c, h => by simp [RTree.crossData] at h
  | .corner _, c, h => by simp [RTree.crossData] at h

theorem RForest.crossData_ritem : ∀ (cs : RForest), ∀ c ∈ cs.crossData, ∃ it ∈ cs.ritems, it.key = c.1
  | .nil, c, h => by simp [RForest.crossData] at h
  | .cons t rest, c, h => by
    simp only [RForest.crossData, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨it, hit, e⟩ := RTree.crossData_ritem t c h
      exact ⟨it, by simp [RForest.ritems, hit], e⟩
    · obtain ⟨it, hit, e⟩ := RForest.crossData_ritem rest c h
      exact ⟨it, by simp [RForest.ritems, hit], e⟩
end

theorem lookup_of_mem_nodup' {β : Type} : ∀ {l : List (ℕ × β)} {k : ℕ} {b : β}, (l.map Prod.fst).Nodup →
    (k, b) ∈ l → l.lookup k = some b
  | [], _, _, _, h => by simp at h
  | (k', b') :: l, k, b, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with e | h
    · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; simp [List.lookup]
    · have hne : k ≠ k' := fun e => hnd.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) h)
      simp only [List.lookup, show (k == k') = false by simpa using hne]
      exact lookup_of_mem_nodup' hnd.2 h

theorem crossingInvs_keys' (r : Record) :
    (Record.crossingInvs r).map Prod.fst = (r.trees.flatMap RTree.crossData).map Prod.fst := by
  unfold Record.crossingInvs; rw [flatMap_crossingsKI, List.map_map]; rfl

/-! ## The paths of the re-rooting -/

section Relab

variable {r : Record} {d : ℕ} (F : M2RelabFacts r d)
include F

/-- **The keys of the crossings after the re-rooting are distinct.** -/
theorem M2RelabFacts.invs_keys_nodup' : ((r.m2Relab d).crossingInvs.map Prod.fst).Nodup := by
  rw [crossingInvs_keys']
  refine ((F.trees_cross.map Prod.fst).nodup_iff).mpr ?_
  rw [List.map_map]
  have hnd : ((r.trees.flatMap RTree.crossData).map Prod.fst).Nodup := (List.nodup_append.mp F.allKeys).1
  have hinj : ∀ x ∈ r.trees.flatMap RTree.crossData, ∀ y ∈ r.trees.flatMap RTree.crossData,
      (Prod.fst ∘ crossFlip r.keyBound (r.m2Path d)) x = (Prod.fst ∘ crossFlip r.keyBound (r.m2Path d)) y →
        x.1 = y.1 := by
    intro x hx y hy e
    have h1 := F.crossKeys x hx
    have h2 := F.crossKeys y hy
    simp only [Function.comp_def, crossFlip] at e
    split_ifs at e <;> (try simp only at e) <;> omega
  have key : ∀ (l : List (ℕ × ℕ × Bool)), (∀ x ∈ l, x ∈ r.trees.flatMap RTree.crossData) → (l.map Prod.fst).Nodup →
      (l.map (Prod.fst ∘ crossFlip r.keyBound (r.m2Path d))).Nodup := by
    intro l hl hn
    induction l with
    | nil => exact List.nodup_nil
    | cons a l ih =>
      simp only [List.map_cons, List.nodup_cons] at hn ⊢
      refine ⟨fun hm => ?_, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hn.2⟩
      obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
      exact hn.1 (List.mem_map.mpr ⟨b, hb, (hinj b (hl b (List.mem_cons_of_mem _ hb)) a (hl a List.mem_cons_self) e)⟩)
  exact key _ (fun x hx => hx) hnd

/-- **A key on a path of the re-rooting is flipped onto a new key.** -/
theorem M2RelabFacts.path_newKeys {κ : ℕ} (h : κ ∈ r.m2Path d) : r.keyBound + κ ∈ r.m2NewKeys d := by
  have flipIn : ∀ (vx : ℕ × RTree) (t : RTree), (vx.2.crossData.map (crossFlip r.keyBound (r.m2Path d))).Perm
      t.crossData → κ ∈ vx.2.crossData.map Prod.fst → r.keyBound + κ ∈ t.keys := by
    intro vx t hp hk
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
    have hm : crossFlip r.keyBound (r.m2Path d) c ∈ t.crossData :=
      hp.mem_iff.mp (List.mem_map_of_mem hc)
    have := RTree.key_mem_of_crossData t _ hm
    simpa [crossFlip, h] using this
  unfold Record.m2NewKeys
  have hcopy := h
  unfold Record.m2Path at hcopy
  rcases List.mem_append.mp hcopy with h1 | h1
  · have hv := F.vcross F.hx
    rw [if_pos rfl] at hv
    exact List.mem_append_left _ (flipIn _ _ hv.symm (Record.rootPath_cross _ κ h1))
  · have hv := F.vcross F.hx'
    rw [if_neg (fun e => F.hne e.symm), if_pos rfl] at hv
    exact List.mem_append_right _ (flipIn _ _ hv.symm (Record.rootPath_cross _ κ h1))

/-- **A key that the re-rooting does not move lies off the paths.** -/
theorem M2RelabFacts.off_path {it : RItem}
    (h : relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) it = it) : it.key ∉ r.m2Path d := by
  intro hk
  have hn := F.path_newKeys hk
  unfold Record.m2NewKeys at hn
  unfold relabel at h
  rw [if_pos hn] at h
  have := congrArg RItem.key h
  simp only at this
  have : 0 < r.keyBound := by unfold Record.keyBound; omega
  omega


/-- The passage the re-rooted record reads at a key. -/
def Record.cupInvAt (r : Record) (κ : ℕ) : Bool := ((Record.crossingInvs r).lookup κ).getD false

omit F in
theorem map_eq_self_mem {α : Type} {f : α → α} : ∀ {l : List α}, l.map f = l → ∀ x ∈ l, f x = x
  | [], _, x, hx => by simp at hx
  | a :: l, h, x, hx => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact map_eq_self_mem h.2 x hx

variable (hrel : (intervalItems (r.m2Fz d)).map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)) =
    intervalItems (r.m2Fz d))
include hrel

theorem M2RelabFacts.moved_off {it : RItem} (hit : it ∈ intervalItems (r.m2Fz d)) : it.key ∉ r.m2Path d :=
  F.off_path (map_eq_self_mem hrel it hit)

/-- **A crossing of the moved interval is a crossing of the re-rooted record.** -/
theorem M2RelabFacts.moved_crossData {g : Bool × RTree} (hg : g ∈ r.m2Fz d) {c : ℕ × ℕ × Bool}
    (hc : c ∈ g.2.crossData) : c ∈ (r.m2Relab d).trees.flatMap RTree.crossData := by
  obtain ⟨it, hit, e⟩ := RTree.crossData_ritem g.2 c hc
  have hoff : c.1 ∉ r.m2Path d := by
    rw [← e]; exact F.moved_off hrel (List.mem_flatMap.mpr ⟨g, hg, hit⟩)
  have hmem : c ∈ r.trees.flatMap RTree.crossData := List.mem_flatMap.mpr ⟨g.2, m2Fz_mem_rtrees hg, hc⟩
  refine F.trees_cross.mem_iff.mpr (List.mem_map.mpr ⟨c, hmem, ?_⟩)
  simp [crossFlip, hoff]

/-- **The passages of the crossings of the moved interval are those the re-rooted record reads.** -/
theorem M2RelabFacts.moved_invs {g : Bool × RTree} (hg : g ∈ r.m2Fz d) :
    ∀ kb ∈ g.2.crossingsKI, Record.cupInvAt (r.m2Relab d) kb.1 = kb.2 := by
  intro kb hkb
  rw [RTree.crossingsKI_eq] at hkb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hkb
  have hm := F.moved_crossData hrel hg hc
  have hi : (c.1, c.2.2) ∈ Record.crossingInvs (r.m2Relab d) := by
    unfold Record.crossingInvs; rw [flatMap_crossingsKI]; exact List.mem_map.mpr ⟨c, hm, rfl⟩
  unfold Record.cupInvAt
  rw [lookup_of_mem_nodup' F.invs_keys_nodup' hi]; rfl

/-- **A crossing side of the moved interval is a side of a crossing of the re-rooted record**, read as its passage
says. -/
theorem M2RelabFacts.moved_cross {it : RItem} (hit : it ∈ intervalItems (r.m2Fz d)) {b : Bool}
    (hs : it.side = some b) :
    (it.key, it.node) ∈ Record.crossingItems (r.m2Relab d) ∧
      Record.sideDual (r.m2Relab d) it.key it.sideCode = sideDualOf (Record.cupInvAt (r.m2Relab d)) it := by
  obtain ⟨g, hg, hit'⟩ := List.mem_flatMap.mp hit
  obtain ⟨inv, hinv⟩ := (RTree.ritems_data g.2 it hit').1 b hs
  have hm := F.moved_crossData hrel hg hinv
  refine ⟨?_, ?_⟩
  · unfold Record.crossingItems; rw [flatMap_crossingsKN]; exact List.mem_map.mpr ⟨_, hm, rfl⟩
  · have hi : (it.key, inv) ∈ Record.crossingInvs (r.m2Relab d) := by
      unfold Record.crossingInvs; rw [flatMap_crossingsKI]; exact List.mem_map.mpr ⟨_, hm, rfl⟩
    have hl := lookup_of_mem_nodup' F.invs_keys_nodup' hi
    unfold Record.sideDual sideDualOf Record.cupInvAt RItem.sideCode
    rw [hl, hs]
    cases b <;> rfl

/-- **A readout leaf of the moved interval is a readout leaf of the re-rooted record.** -/
theorem M2RelabFacts.moved_read {it : RItem} (hit : it ∈ intervalItems (r.m2Fz d)) (hs : it.side = none) :
    (∃ e, (it.key, it.node, e) ∈ Record.readoutItems (r.m2Relab d)) ∧
      Record.sideDual (r.m2Relab d) it.key it.sideCode = sideDualOf (Record.cupInvAt (r.m2Relab d)) it := by
  obtain ⟨g, hg, hit'⟩ := List.mem_flatMap.mp hit
  obtain ⟨e, he⟩ := (RTree.ritems_data g.2 it hit').2 hs
  refine ⟨⟨e, F.read_rel.mpr (List.mem_flatMap.mpr ⟨g.2, m2Fz_mem_rtrees hg, he⟩)⟩, ?_⟩
  unfold Record.sideDual sideDualOf RItem.sideCode
  rw [hs]; simp [readSide]

/-- **The pieces of the moved interval are the nodes of its items, read as the re-rooted record reads them.** -/
theorem M2RelabFacts.moved_pieces :
    intervalPieces (r.m2Fz d) =
      (intervalItems (r.m2Fz d)).map fun it => (it.node, sideDualOf (Record.cupInvAt (r.m2Relab d)) it) :=
  intervalPieces_items _ _ fun g hg => F.moved_invs hrel hg

end Relab

section NewSide

variable {P : PlusData} {Cat : PlusCatalogue P} (hF : Cat.FlatCat) {ws : WordProgram} (hB : Backward ws)
include hF hB

/-- **A side reading an old node holds no occurrence of a new node.** -/
theorem sideOcc_new {r : Record} (hr : r.program = ws) {n₀ q : ℕ} (hq : q < ws.length) (hnew : n₀ ≤ q)
    {κ c : ℕ} {kd : ℕ × Bool}
    (hitems : ∀ p', ((κ, p') ∈ Record.crossingItems r ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems r) → p' < n₀)
    (h : Record.SideOcc Cat r q κ c kd) : False := by
  obtain ⟨-, p', h2, hkd⟩ := h
  subst hr
  have hp' := hitems p' h2
  rw [portOccs_of_lt _ ((hF _ hB p' (by omega) q hq).2.2 (by omega))] at hkd
  exact List.not_mem_nil hkd


end NewSide

end SymPlGH.Paper.Section14Record
