module

public import SymPlGH.Paper.Section14RecordNodesCertWBCore
public import SymPlGH.Paper.Section14RecordNodesWBVac
public import SymPlGH.Paper.Section14RecordNodesNormRec
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddSlots
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacMerge

/-!
# The vacuum step of the unshaded bigon writes every node for consecutive items (Lemma 14.39 (b))

The rotations of the face beyond read the dual of an interval of the items before or from the far side of the
crossing above the leaf, in the reading of the face beyond before the step. The joined crossing reads the letter `M`
after the crossing above the leaf; after the addition of the crossing by `M`, before the merge
(`Record.vacTrack₃`), the disk ends with the near side of the crossing above the leaf and that of the crossing by
`M`, whose dual is what the joined crossing reads. The dual of the letter `M` is read by the near side of the crossing
by `M` (`vacStage_nodeWritten`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

mutual
theorem RTree.crossAt_mem_crossT {k : ℕ} : ∀ {t : RTree} {x : ℕ × ℕ × Bool}, t.crossAt k = some x → x ∈ t.crossT
  | .equality cs, x, hx => RForest.crossAt_mem_crossT (t := cs) hx
  | .crossing key p inv c, x, hx => by
      simp only [RTree.crossAt] at hx
      split at hx
      · simp only [Option.some.injEq] at hx; subst hx; simp [RTree.crossT]
      · simp only [RTree.crossT]; exact List.mem_cons_of_mem _ (RTree.crossAt_mem_crossT hx)
  | .readout _ _ _ _, _, hx => by simp [RTree.crossAt] at hx
  | .corner _, _, hx => by simp [RTree.crossAt] at hx

theorem RForest.crossAt_mem_crossT {k : ℕ} : ∀ {t : RForest} {x : ℕ × ℕ × Bool}, t.crossAt k = some x →
    x ∈ t.crossT
  | .nil, _, hx => by simp [RForest.crossAt] at hx
  | .cons t rest, x, hx => by
      simp only [RForest.crossAt] at hx
      simp only [RForest.crossT, List.mem_append]
      split at hx
      · next y hy => simp only [Option.some.injEq] at hx; subst hx; exact Or.inl (RTree.crossAt_mem_crossT hy)
      · exact Or.inr (RForest.crossAt_mem_crossT hx)
end

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The keys of the crossings with the crossing by `M` are distinct.** -/
theorem Record.vacState₃_nodup {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps) :
    ((r.vacState₃ i).cross.map Prod.fst).Nodup := by
  have hS := C.stage
  have hkeys : (r.trees.flatMap RTree.crossingKeys).Nodup :=
    (List.nodup_append.mp ((flatMap_keys_perm_split r.rtrees).nodup_iff.mp hS.keysNodup)).1
  have hXk : ((r.trees.flatMap RTree.crossT).map Prod.fst).Nodup := by
    rw [List.map_flatMap]; simp only [RTree.vacCrossT_keys]; exact hkeys
  have hlt : ∀ c ∈ r.trees.flatMap RTree.crossT, c.1 < r.vacFreshKey := by
    intro c hcm
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hcm
    have h1 : c.1 ∈ t.crossingKeys := by rw [← RTree.vacCrossT_keys]; exact List.mem_map_of_mem hct
    exact Record.key_lt_vacFreshKey (List.mem_flatMap.mpr ⟨t, ht, RTree.crossingKeys_sub_keys t _ h1⟩)
  have hkM : r.vacFreshKey ≤ r.vacKM i := by unfold Record.vacKM; split <;> omega
  show ((r.trees.flatMap RTree.crossT ++ [(r.vacKM i, r.program.length, false)]).map Prod.fst).Nodup
  rw [List.map_append, List.nodup_append]
  refine ⟨hXk, by simp, ?_⟩
  intro a ha b hb e
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp ha
  have := hlt c hcm; omega

/-- The crossing above the leaf is a crossing of the trees. -/
theorem Record.vacCross_mem {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps)
    {x : ℕ × ℕ × Bool} (hx : r.vacCross i = some x) : x ∈ r.trees.flatMap RTree.crossT :=
  List.mem_flatMap.mpr ⟨_, wbTreeAt_mem_trees C.root C.roots, RTree.crossAt_mem_crossT hx⟩

/-- **The vacuum step writes every node for consecutive items** (Lemma 14.39 (b)) of the record before it or of the
record after the addition of the crossing by `M`, before the merge. -/
theorem vacStage_nodeWritten
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps) (N : ℕ) (fm fm₂ : BVForm)
    {Ls : List Record} (hr : r ∈ Ls) (h₃ : r.vacTrack₃ ops i N fm fm₂ ∈ Ls) :
    StageWritten K Ls r (r.vacFull ops i) := by
  set s₃ := r.vacTrack₃ ops i N fm fm₂ with hs₃
  obtain ⟨-, hn⟩ := vacFull_nodes ops r i (N := r.program.length) le_rfl
  -- the disk after the addition
  have hD := Record.vacAdd_readD ops C (N := N) (fm := fm) (fm₂ := fm₂)
  rw [← hs₃] at hD
  obtain ⟨-, -, -, ⟨A, hA₀, -, -⟩, -⟩ := vac_readings C (K.wire N)
  rw [hA₀] at hD
  have hpair : s₃.wlpItemPair = (r.vacState₃ i).itemPair := Record.withState_wlpItemPair _ _ _
  have hnd := Record.vacState₃_nodup C
  have hNM : s₃.wlpItemPair (r.vacNM i) = (r.program.length, true) := by
    rw [hpair]
    have : (r.vacState₃ i).invAt (r.vacKM i) = false :=
      NState.invAt_of_mem hnd (p := r.program.length) (by simp [Record.vacState₃])
    simp [NState.itemPair, NState.itemOrient, Record.vacNM, this]
  have hNMr : s₃.ReadsNode r.program.length := by
    have hm : r.vacNM i ∈ Record.faceReading (s₃.faces.getD (r.vacFaceIdx i) ([], [], 0)) := by rw [hD]; simp
    exact ⟨_, Record.faces_getD_mem_of_reading (List.ne_nil_of_mem hm), _, hm, rfl⟩
  refine StageWritten.of_nodesFrom hn fun L hne hL => ?_
  obtain ⟨M, hL⟩ := hL
  obtain ⟨-, -, -, -, ⟨B, hY₂, hrd, -, -⟩⟩ := vac_readings C M
  rcases hL with ⟨x, hx, rfl | rfl⟩ | rfl | h | h
  · -- the dual of the node of the crossing above the leaf: its far side is read beyond
    refine ⟨r, hr, ?_⟩
    have hm : (⟨x.1, some true, x.2.1⟩ : RItem) ∈
        Record.faceReading (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) := by
      rw [hrd]; simp [Record.vacOldFar, Option.mem_def.mp hx]
    exact Record.itemsConsecutive_single (Record.faces_getD_mem_of_reading (List.ne_nil_of_mem hm)) hm true
  · -- the joined crossing: the near sides of the crossing above the leaf and of the crossing by `M`
    refine ⟨s₃, h₃, ?_⟩
    have hx' := Option.mem_def.mp hx
    obtain ⟨κ, p, inv⟩ := x
    have hinv := vacCross_false C hx'
    subst hinv
    have hκ : (r.vacState₃ i).invAt κ = false :=
      NState.invAt_of_mem hnd (p := p) (by simp [Record.vacState₃, Record.vacCross_mem C hx'])
    have hon : s₃.wlpItemPair ⟨κ, some false, p⟩ = (p, true) := by
      rw [hpair]; simp [NState.itemPair, NState.itemOrient, hκ]
    refine Record.itemsConsecutive_getD (k := r.vacFaceIdx i) (g := r.vacOldNear i ++ [r.vacNM i]) ?_ hne (.inr ?_)
    · rw [hD]; exact ⟨A, [], by simp⟩
    · simp only [Record.vacOldNear, hx', Option.map_some, Option.toList_some, List.singleton_append, List.map_cons,
        List.map_nil, hon, hNM]
      simp [wlpDualPairs]
  · -- the dual of the letter `M`: the near side of the crossing by `M`
    exact ⟨s₃, h₃, hNMr.single true⟩
  · -- the rotation by the items before the far side
    refine ⟨r, hr, Record.itemsConsecutive_getD (k := r.vacFaceIdx (r.graph.vacKb i)) ?_ hne (.inr h)⟩
    rw [hrd]; exact ⟨[], r.vacOldFar i ++ B, by simp⟩
  · -- the rotation by the items from the far side
    refine ⟨r, hr, Record.itemsConsecutive_getD (k := r.vacFaceIdx (r.graph.vacKb i)) ?_ hne (.inr h)⟩
    rw [hrd, hY₂]; exact ⟨(r.vacSplit i M).1, [], by simp [List.append_assoc]⟩

end SymPlGH.Paper.Section14Record
