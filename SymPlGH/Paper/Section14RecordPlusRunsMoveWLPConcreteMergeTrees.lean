module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeFaces
public import SymPlGH.Paper.Section14RecordMoveWLPLetters
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedTrack
public import SymPlGH.Paper.Section14RecordMoveWLPDenotesHub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexReach
public import SymPlGH.Paper.Section14RecordMoveWLPInvBeyond

/-!
# The trees of the record with the emitted vector (Lemma 14.11, proof of Lemma 14.23)

The record with the emitted vector has the crossings of `r` with their nodes and orientations
(`Record.wlpTrackRun_crossingItems`, `Record.wlpTrackRun_crossingInvs`) and the readout leaves of `r` with the
readout of (B2) (`Record.wlpTrackRun_readout_iff`), whose key is fresh. Its keys are distinct
(`Record.wlpTrackRun_keys_nodup`), so no key is that of a crossing and of a readout leaf, and the crossing by `U` has
its orientation (`Record.wlpTrackRun_lookup_U`). The readings of two faces of a record with keyed items have no item
in common (`faces_two_readings_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {letters : List ℕ} {Kt : OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ops : KitFormOps K Kt letters bank Gen} {cT : ℕ → ℕ} {dT : Bool → ℕ → ℕ}

/-- The readout of (B2) keeps the crossings of every tree. -/
theorem hubAddReadout_crossingsKN (ro : Option (ℕ × ℕ × ℕ)) (T : RTree) :
    (hubAddReadout ro T).crossingsKN = T.crossingsKN := by
  rcases ro with _ | ⟨key, k, p⟩
  · rfl
  · rcases hs : hubSplit T with _ | ⟨U, cz, th⟩
    · simp [hubAddReadout, hs]
    · rcases leafHub_cases hs with ⟨k', p', inv, rfl, rfl | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl | ⟨rfl, rfl⟩⟩ <;>
        simp [hubAddReadout, hubSplit, RTree.crossingsKN, RForest.crossingsKN]

/-- The readout of (B2) adds its leaf to the readout leaves of a cleared tree of the hub. -/
theorem hubAddReadout_readoutsKND {T : RTree} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit T = some (U, cz, th)) (ro : Option (ℕ × ℕ × ℕ)) :
    ∀ x, x ∈ (hubAddReadout ro T).readoutsKND ↔ x ∈ T.readoutsKND ∨ x ∈ readoutKND ro := by
  rcases ro with _ | ⟨key, k, p⟩
  · simp [hubAddReadout, readoutKND]
  · rcases leafHub_cases hs with ⟨k', p', inv, rfl, rfl | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl | ⟨rfl, rfl⟩⟩ <;>
      simp [hubAddReadout, hubSplit, RTree.readoutsKND, RForest.readoutsKND, readoutKND] <;> tauto

/-- **The crossings of the record with the emitted vector** are those of `r`. -/
theorem Record.wlpTrackRun_crossingItems {r F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U) :
    Record.crossingItems (r.wlpTrackRun ops cT dT d F) = Record.crossingItems r := by
  obtain ⟨-, -, hv, hst, -⟩ := Record.wlpTrackRun_fields ops cT dT (F := F) hF
  simp only [Record.crossingItems, Record.trees_eq, hv, hst, List.flatMap_append, List.flatMap_map, List.map_map]
  congr 1
  refine List.flatMap_congr fun v _ => ?_
  simp only [Function.comp]
  split
  · exact hubAddReadout_crossingsKN _ _
  · rfl

/-- **The orientations of the crossings of the record with the emitted vector** are those of `r`. -/
theorem Record.wlpTrackRun_crossingInvs {r F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U) :
    Record.crossingInvs (r.wlpTrackRun ops cT dT d F) = Record.crossingInvs r := by
  obtain ⟨-, -, hv, hst, -⟩ := Record.wlpTrackRun_fields ops cT dT (F := F) hF
  simp only [Record.crossingInvs, Record.trees_eq, hv, hst, List.flatMap_append, List.flatMap_map, List.map_map]
  congr 1
  refine List.flatMap_congr fun v _ => ?_
  simp only [Function.comp]
  split
  · exact hubAddReadout_crossingsKI _ _
  · rfl

/-- **The readout leaves of the record with the emitted vector**: those of `r` and the readout of (B2). -/
theorem Record.wlpTrackRun_readout_iff {r F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hF : LeafFaces r d U) (hvk : (r.vertexTrees.map Prod.fst).Nodup)
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) :
    ∀ x, x ∈ Record.readoutItems (r.wlpTrackRun ops cT dT d F) ↔
      x ∈ Record.readoutItems r ∨ x ∈ readoutKND (r.leafReadout (leafEmission ops cT dT) d) := by
  obtain ⟨-, -, hv, hst, -⟩ := Record.wlpTrackRun_fields ops cT dT (F := F) hF
  set ro := r.leafReadout (leafEmission ops cT dT) d
  set x₀ := r.graph.leafR₂ d
  have hlk : r.vertexTrees.lookup x₀ = some (r.vertexTreeAt x₀) := by
    cases h : r.vertexTrees.lookup x₀ with
    | none => exfalso; simp [Record.vertexTreeAt, h, hubSplit] at hs
    | some t => simp [Record.vertexTreeAt, h]
  have hmem : (x₀, r.vertexTreeAt x₀) ∈ r.vertexTrees := mem_of_lookup_eq x₀ _ _ hlk
  intro x
  simp only [Record.readoutItems, Record.trees_eq, hv, hst, List.flatMap_append, List.flatMap_map, List.map_map,
    List.mem_append, List.mem_flatMap, Function.comp]
  constructor
  · rintro (⟨v, hv', hx⟩ | hx)
    · split at hx
      · rename_i he
        rcases (hubAddReadout_readoutsKND (by rw [show v.2 = r.vertexTreeAt x₀ by
            rw [← vertexTreeAt_of_mem hvk hv', he]]; exact hs) ro x).mp hx with h | h
        · exact .inl (.inl ⟨v, hv', h⟩)
        · exact .inr h
      · exact .inl (.inl ⟨v, hv', hx⟩)
    · exact .inl (.inr hx)
  · rintro ((⟨v, hv', hx⟩ | hx) | hx)
    · refine .inl ⟨v, hv', ?_⟩
      split
      · rename_i he
        exact (hubAddReadout_readoutsKND (by rw [show v.2 = r.vertexTreeAt x₀ by
            rw [← vertexTreeAt_of_mem hvk hv', he]]; exact hs) ro x).mpr (.inl hx)
      · exact hx
    · exact .inr hx
    · refine .inl ⟨(x₀, r.vertexTreeAt x₀), hmem, ?_⟩
      rw [if_pos rfl]
      exact (hubAddReadout_readoutsKND hs ro x).mpr (.inr hx)

/-- **The items of a record** are those of the readings of its faces. -/
theorem allItems_mem_iff (s : Record) (x : RItem) :
    x ∈ s.allItems ↔ ∃ g < s.faces.length, x ∈ Record.faceReading (s.faces.getD g ([], [], 0)) := by
  rw [Record.allItems_eq, List.mem_flatMap]
  constructor
  · rintro ⟨f, hf, hx⟩
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hf
    exact ⟨g, hg, by rw [List.getD_eq_getElem _ _ hg]; exact (faceReading_mem_iff _ _).mpr hx⟩
  · rintro ⟨g, hg, hx⟩
    rw [List.getD_eq_getElem _ _ hg] at hx
    exact ⟨_, List.getElem_mem hg, (faceReading_mem_iff _ _).mp hx⟩

section Items

variable {r R F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}

/-- **An item after the move is an item of the record with the emitted vector.** -/
theorem Record.wlpMerge_item_of (hS : StageInv K letters r)
    (hR : wlpStep ops (leafEmission ops cT dT) r d = some R)
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U)
    (hFl : LeafFaces r d (r.leafU d))
    (hal : ∃ A, Record.faceReading (r.faceWith d) = r.bigonPre d ++ A ∧
      A ++ r.bigonPre d = leafNear (r.leafU d) ++ (r.leafInterval d).flatMap (fun t => t.2.ritems))
    {x : RItem} (hx : x ∈ R.allItems) : x ∈ (r.wlpTrackRun ops cT dT d F).allItems := by
  rw [allItems_mem_iff] at hx ⊢
  obtain ⟨f, hf, hxf⟩ := hx
  obtain ⟨-, -, -, -, hlen, hoth, -, -, -, -⟩ := Record.wlpTrackRun_fields ops cT dT (F := F) hF
  by_cases hfm : f = r.wlpMergeIdx d
  · subst hfm
    obtain ⟨-, hbf⟩ := Record.wlpMerge_beyond_face hS hR hs hF
    rw [hbf] at hxf
    have hsp := (beyond_split (lk := leafEmission ops cT dT) hS hF).2
    have hxf' : x ∈ r.wlpPre d ++ r.leafNew (leafEmission ops cT dT) d ++ r.wlpSuf d U := by
      rw [← hsp]; exact hxf
    simp only [List.mem_append] at hxf'
    rcases hxf' with (h | h) | h
    · refine ⟨r.wlpBeyondIdx d, by rw [hlen]; exact hF.beyond_lt, ?_⟩
      rw [Record.wlpRun_beyond_reading ops cT dT hS hF]; simp [h]
    · refine ⟨r.wlpBigonIdx d, by rw [hlen]; exact hF.bigon_lt, ?_⟩
      rw [Record.wlpRun_bigon_reading ops cT dT hFl hal]; simp [h]
    · refine ⟨r.wlpBeyondIdx d, by rw [hlen]; exact hF.beyond_lt, ?_⟩
      rw [Record.wlpRun_beyond_reading ops cT dT hS hF]; simp [h]
  · obtain ⟨hφ, hnb, hny, he⟩ := Record.wlpMerge_other_r hS hR hs hF f hf hfm
    refine ⟨r.wlpFaceMap d f, by rw [hlen]; exact hφ, ?_⟩
    rw [hoth _ hnb hny]
    unfold Record.faceReading at hxf ⊢
    rw [← he]; exact hxf

/-- **An item of the record with the emitted vector** is an item after the move or a side of `U`. -/
theorem Record.wlpMerge_item_to (hS : StageInv K letters r)
    (hR : wlpStep ops (leafEmission ops cT dT) r d = some R)
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U)
    (hFl : LeafFaces r d (r.leafU d))
    (hal : ∃ A, Record.faceReading (r.faceWith d) = r.bigonPre d ++ A ∧
      A ++ r.bigonPre d = leafNear (r.leafU d) ++ (r.leafInterval d).flatMap (fun t => t.2.ritems))
    {x : RItem} (hx : x ∈ (r.wlpTrackRun ops cT dT d F).allItems) :
    x ∈ R.allItems ∨ x ∈ leafNear U ∨ x ∈ leafFar U := by
  have hU : r.leafU d = U := leafU_eq hs
  rw [allItems_mem_iff] at hx
  obtain ⟨g, hg, hxg⟩ := hx
  obtain ⟨-, -, -, -, hlen, hoth, -, -, -, -⟩ := Record.wlpTrackRun_fields ops cT dT (F := F) hF
  obtain ⟨hmlt, hbf⟩ := Record.wlpMerge_beyond_face hS hR hs hF
  have hsp := (beyond_split (lk := leafEmission ops cT dT) hS hF).2
  have inMerge : ∀ y, y ∈ r.wlpPre d ++ r.leafNew (leafEmission ops cT dT) d ++ r.wlpSuf d U → y ∈ R.allItems := by
    intro y hy
    rw [allItems_mem_iff]
    refine ⟨r.wlpMergeIdx d, hmlt, ?_⟩
    rw [hbf]; show y ∈ (r.leafEntries _ d U _).reverse.flatten; rw [hsp]; exact hy
  by_cases hgb : g = r.wlpBigonIdx d
  · subst hgb
    rw [Record.wlpRun_bigon_reading ops cT dT hFl hal, hU] at hxg
    rcases List.mem_append.mp hxg with h | h
    · exact .inl (inMerge x (by simp [h]))
    · exact .inr (.inl h)
  by_cases hgy : g = r.wlpBeyondIdx d
  · subst hgy
    rw [Record.wlpRun_beyond_reading ops cT dT hS hF] at hxg
    simp only [List.mem_append] at hxg
    rcases hxg with (h | h) | h
    · exact .inr (.inr h)
    · exact .inl (inMerge x (by simp [h]))
    · exact .inl (inMerge x (by simp [h]))
  · rw [hoth _ hgb hgy] at hxg
    have hgl : g < r.faces.length := by rw [← hlen]; exact hg
    obtain ⟨f, hf, rfl⟩ : ∃ f < R.faces.length, r.wlpFaceMap d f = g := by
      have hl := wlpStep_faces_length hS hR hs hF
      have hbl := hF.bigon_lt
      refine ⟨if g < r.wlpBigonIdx d then g else g - 1, ?_, ?_⟩
      · split_ifs <;> omega
      · unfold Record.wlpFaceMap; split_ifs <;> omega
    have hfm : f ≠ r.wlpMergeIdx d := fun h => hgy (by rw [h, Record.wlpFaceMap_mergeIdx hF])
    obtain ⟨-, -, -, he⟩ := Record.wlpMerge_other_r hS hR hs hF f hf hfm
    refine .inl ((allItems_mem_iff R x).mpr ⟨f, hf, ?_⟩)
    unfold Record.faceReading at hxg ⊢
    rw [he]; exact hxg

end Items

section Shared

variable {r R F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}

/-- **The crossings and readout leaves of the record with the emitted vector**: those after the move, and the
crossing by `U`. -/
theorem Record.wlpMerge_cross_read (hS : StageInv K letters r)
    (hR : wlpStep ops (leafEmission ops cT dT) r d = some R)
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U)
    (hSh : LeafShape r d) :
    (∀ x, x ∈ Record.crossingItems (r.wlpTrackRun ops cT dT d F) ↔ x ∈ leafUKN U ∨ x ∈ Record.crossingItems R) ∧
      (∀ x, x ∈ Record.readoutItems (r.wlpTrackRun ops cT dT d F) ↔ x ∈ Record.readoutItems R) := by
  have hpRun := Record.wlpTrackRun_rtrees_perm (F := F) hS hR hs hF hSh.trees
  have hRt := wlpStep_rtrees hR hs
  obtain ⟨hKN, -, hKND⟩ := hubAddReadout_vs_hubAfter hs (r.leafReadout (leafEmission ops cT dT) d)
  refine ⟨fun x => ?_, fun x => ?_⟩
  · show x ∈ (r.wlpTrackRun ops cT dT d F).trees.flatMap _ ↔ _ ∨ x ∈ R.trees.flatMap _
    rw [show R.trees = R.rtrees from rfl, show (r.wlpTrackRun ops cT dT d F).trees =
      (r.wlpTrackRun ops cT dT d F).rtrees from rfl, perm_flatMap_mem hpRun, hRt]
    simp only [List.flatMap_cons, List.mem_append, hKN]
    tauto
  · show x ∈ (r.wlpTrackRun ops cT dT d F).trees.flatMap _ ↔ x ∈ R.trees.flatMap _
    rw [show R.trees = R.rtrees from rfl, show (r.wlpTrackRun ops cT dT d F).trees =
      (r.wlpTrackRun ops cT dT d F).rtrees from rfl, perm_flatMap_mem hpRun, hRt]
    simp only [List.flatMap_cons, List.mem_append, hKND]

/-- **The shared leaves after the move** are those of the record with the emitted vector, when the closing along
`U` reads a port at the node of `U` or at a dual of it (`hport`). -/
theorem Record.wlpMerge_shared (hS : StageInv K letters r)
    (hR : wlpStep ops (leafEmission ops cT dT) r d = some R)
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U)
    (hFl : LeafFaces r d (r.leafU d)) (hSh : LeafShape r d)
    (hal : ∃ A, Record.faceReading (r.faceWith d) = r.bigonPre d ++ A ∧
      A ++ r.bigonPre d = leafNear (r.leafU d) ++ (r.leafInterval d).flatMap (fun t => t.2.ritems))
    (hFp : F.program = R.program) (hFe : F.exprs = R.exprs)
    (hport : ∀ k p inv, U = some (k, p, inv) → ∃ p₀ ∈ R.exprs.flatMap ENode.portRoots, ProgReach R.program p₀ p) :
    ∀ q, Record.SharedLeaf K R q ↔ Record.SharedLeaf K (r.wlpTrackRun ops cT dT d F) q := by
  intro q
  set Run := r.wlpTrackRun ops cT dT d F
  obtain ⟨h1, h2, -⟩ := Record.wlpTrackRun_fields ops cT dT (F := F) hF
  have hp : Run.program = R.program := h1.trans hFp
  have he : Run.exprs = R.exprs := h2.trans hFe
  obtain ⟨hcr, hrd⟩ := Record.wlpMerge_cross_read (F := F) hS hR hs hF hSh
  -- the nodes of the items
  have sub : ∀ x ∈ Record.itemNodes R, x ∈ Record.itemNodes Run := by
    intro x hx
    unfold Record.itemNodes at hx ⊢
    simp only [List.mem_append, List.mem_map] at hx ⊢
    rcases hx with (⟨it, hit, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
    · exact .inl (.inl ⟨it, Record.wlpMerge_item_of hS hR hs hF hFl hal hit, rfl⟩)
    · exact .inl (.inr ⟨y, (hcr y).mpr (.inr hy), rfl⟩)
    · exact .inr ⟨y, (hrd y).mpr hy, rfl⟩
  have sup : ∀ x ∈ Record.itemNodes Run, x ∈ Record.itemNodes R ∨ ∃ k p inv, U = some (k, p, inv) ∧ x = p := by
    intro x hx
    unfold Record.itemNodes at hx ⊢
    simp only [List.mem_append, List.mem_map] at hx ⊢
    rcases hx with (⟨it, hit, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
    · rcases Record.wlpMerge_item_to hS hR hs hF hFl hal hit with h | h | h
      · exact .inl (.inl (.inl ⟨it, h, rfl⟩))
      · rcases U with _ | ⟨k, p, inv⟩
        · simp [leafNear] at h
        · simp only [leafNear, List.mem_singleton] at h; subst h; exact .inr ⟨k, p, inv, rfl, rfl⟩
      · rcases U with _ | ⟨k, p, inv⟩
        · simp [leafFar] at h
        · simp only [leafFar, List.mem_singleton] at h; subst h; exact .inr ⟨k, p, inv, rfl, rfl⟩
    · rcases (hcr y).mp hy with h | h
      · rcases U with _ | ⟨k, p, inv⟩
        · simp [leafUKN] at h
        · simp only [leafUKN, List.mem_singleton] at h; subst h; exact .inr ⟨k, p, inv, rfl, rfl⟩
      · exact .inl (.inl (.inr ⟨y, h, rfl⟩))
    · exact .inl (.inr ⟨y, (hrd y).mp hy, rfl⟩)
  unfold Record.SharedLeaf Record.PortFree
  rw [hp, he]
  constructor
  · rintro ⟨hl, hn⟩
    refine ⟨hl, fun x hx hreach => ?_⟩
    rcases sup x hx with h | ⟨k, p, inv, hU, rfl⟩
    · exact hn x h hreach
    · obtain ⟨-, -, -, -, hpf⟩ := hl
      obtain ⟨p₀, hp₀, hr⟩ := hport k x inv hU
      exact hpf p₀ hp₀ (hr.trans hreach)
  · rintro ⟨hl, hn⟩
    exact ⟨hl, fun x hx => hn x (sub x hx)⟩

end Shared

section Gone

variable {r R : Record} {d : ℕ} {lk : LeafEmission}

theorem RTree.key_of_crossingsKN {t : RTree} {x : ℕ × ℕ} (h : x ∈ t.crossingsKN) : x.1 ∈ t.keys :=
  (RTree.crossingsKN_keys_sub t).subset (List.mem_map.mpr ⟨x, h, rfl⟩)

theorem RTree.key_of_readoutsKND {t : RTree} {x : ℕ × ℕ × ℕ} (h : x ∈ t.readoutsKND) : x.1 ∈ t.keys := by
  have h1 : x.1 ∈ t.readoutKeys := by rw [← RTree.readoutKeys_map]; exact List.mem_map.mpr ⟨x, h, rfl⟩
  exact (RTree.keys_perm_cross_read t).symm.subset (List.mem_append_right _ h1)

/-- **The key of `U` is gone after the move**: no crossing and no readout leaf after the move has it. -/
theorem Record.wlpMerge_U_gone (hS : StageInv K letters r) (hR : wlpStep ops lk r d = some R) {k p : ℕ}
    {inv : Bool} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (some (k, p, inv), cz, th)) (hSh : LeafShape r d) :
    (∀ p', (k, p') ∉ Record.crossingItems R) ∧ ∀ p' e, (k, p', e) ∉ Record.readoutItems R := by
  have hp := hSh.trees.perm hS hR hs
  have hnd : ((r.vertexTreeAt (r.graph.leafR₂ d) :: ((r.vertexTrees.filter fun v => !decide (v.1 ∈ [r.graph.leafR₂ d, d])).map
      Prod.snd ++ (r.leafStretches d).flatMap (fun s => s.2.map Prod.snd))).flatMap RTree.keys).Nodup :=
    (hp.flatMap_right RTree.keys).nodup_iff.mp hS.keysNodup
  rw [List.flatMap_cons, List.nodup_append] at hnd
  obtain ⟨hhub, -, hdisj⟩ := hnd
  have hkeys := (leafHub_rest hs).1
  rw [hkeys] at hhub hdisj
  simp only [leafUKey, List.singleton_append, List.nodup_cons] at hhub
  have hkrest : ∀ t ∈ (r.vertexTrees.filter fun v => !decide (v.1 ∈ [r.graph.leafR₂ d, d])).map Prod.snd ++
      (r.leafStretches d).flatMap (fun s => s.2.map Prod.snd), k ∉ t.keys := by
    intro t ht hk
    exact hdisj k (by simp [leafUKey]) k (List.mem_flatMap.mpr ⟨t, ht, hk⟩) rfl
  have hhubmem : r.vertexTreeAt (r.graph.leafR₂ d) ∈ r.trees := by
    rcases vertexTreeAt_mem_rtrees r (r.graph.leafR₂ d) with h | h
    · exact h
    · rw [h] at hs; simp [hubSplit] at hs
  have hfresh : r.freshKey ≠ k := by
    intro he
    exact freshKey_not_mem r hhubmem (by rw [he, hkeys]; simp [leafUKey])
  have hRt := wlpStep_rtrees hR hs
  have hAfter : ∀ x, x ∈ (hubAfter (r.leafReadout lk d) th).keys → x ≠ k := by
    intro x hx he
    subst he
    rw [hubAfter_keys] at hx
    rcases List.mem_append.mp hx with h | h
    · unfold Record.leafReadout at h
      rcases hro : lk.readout r d with _ | ⟨a, b⟩
      · rw [hro] at h; simp at h
      · rw [hro] at h; simp at h; exact hfresh h.symm
    · exact hhub.1 h
  refine ⟨fun p' h => ?_, fun p' e h => ?_⟩
  · unfold Record.crossingItems at h
    rw [show R.trees = R.rtrees from rfl, hRt] at h
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hAfter _ (RTree.key_of_crossingsKN hx) rfl
    · exact hkrest t ht (RTree.key_of_crossingsKN hx)
  · unfold Record.readoutItems at h
    rw [show R.trees = R.rtrees from rfl, hRt] at h
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hAfter _ (RTree.key_of_readoutsKND hx) rfl
    · exact hkrest t ht (RTree.key_of_readoutsKND hx)

/-- **No item of the merged reading has the key of `U`.** -/
theorem Record.wlpMerge_reading_not_U {r : Record} {d : ℕ} {lk : LeafEmission} {k p : ℕ} {inv : Bool} {cz : ℕ}
    {th : RForest} (hS : StageInv K letters r)
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (some (k, p, inv), cz, th))
    (hF : LeafFaces r d (some (k, p, inv))) {it : RItem}
    (hit : it ∈ r.wlpPre d ++ r.leafNew lk d ++ r.wlpSuf d (some (k, p, inv))) : it.key ≠ k := by
  have hcr := leafU_crossing hs
  have hU : ∀ it' : RItem, it'.side.isSome → it'.key ∉ leafUKey (some (k, p, inv)) → it'.key ≠ k := by
    intro it' _ h he; exact h (by simp [leafUKey, he])
  -- a readout item of the record has no crossing key
  have hread : ∀ it', it' ∈ r.allItems → it'.side = none → it'.key ≠ k := by
    intro it' hall hsd he
    obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hS.itemsOfTrees it' hall)
    obtain ⟨e, hre⟩ := (RTree.ritems_kn t it' hit').2 hsd
    have hr : (it'.key, it'.node, e) ∈ Record.readoutItems r := List.mem_flatMap.mpr ⟨t, ht, hre⟩
    rw [he] at hr
    exact cross_read_disjoint hS.keysNodup hcr hr
  have hbeyond : ∀ it', it' ∈ Record.faceReading (r.faceWith (r.graph.leafKi d)) → it' ∈ r.allItems := by
    intro it' h
    rw [Record.allItems_eq]
    exact List.mem_flatMap.mpr ⟨_, hF.beyond.1, (faceReading_mem_iff _ _).mp h⟩
  have hsp := (beyond_split (lk := lk) hS hF).1
  simp only [List.mem_append] at hit
  rcases hit with (h | h) | h
  · cases hsd : it.side with
    | none => exact hread it (hbeyond it (by rw [hsp]; simp [h])) hsd
    | some b => exact hU it (by rw [hsd]; rfl) (beyond_not_U hS hF (.inl h) (by rw [hsd]; rfl))
  · unfold Record.leafNew at h
    rcases List.mem_append.mp h with h | h
    · cases hsd : it.side with
      | none =>
        refine hread it ?_ hsd
        rw [Record.allItems_eq]
        exact List.mem_flatMap.mpr ⟨_, hF.bigon.1, hF.bigonItems.symm.subset (List.mem_append_left _ h)⟩
      | some b => exact hU it (by rw [hsd]; rfl) (beyond_not_U hS hF (.inr (.inr h)) (by rw [hsd]; rfl))
    · unfold Record.leafReadout at h
      rcases hro : lk.readout r d with _ | ⟨a, b⟩
      · rw [hro] at h; simp [_root_.SymPlGH.Paper.Section14Record.readoutItems] at h
      · rw [hro] at h
        simp only [Option.map_some, _root_.SymPlGH.Paper.Section14Record.readoutItems, List.mem_singleton] at h
        subst h
        intro he
        unfold Record.crossingItems at hcr
        obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hcr
        exact freshKey_not_mem r ht (by rw [show r.freshKey = k from he]; exact RTree.key_of_crossingsKN hx)
  · cases hsd : it.side with
    | none => exact hread it (hbeyond it (by rw [hsp]; simp [h])) hsd
    | some b => exact hU it (by rw [hsd]; rfl) (beyond_not_U hS hF (.inr (.inl h)) (by rw [hsd]; rfl))

end Gone

end SymPlGH.Paper.Section14Record
