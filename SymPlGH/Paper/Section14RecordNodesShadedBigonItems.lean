module

public import SymPlGH.Paper.Section14RecordNodesShadedPipe
public import SymPlGH.Paper.Section14RecordWiringNodesItems
public import SymPlGH.Paper.Section14RecordWiringShadedSeries
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxTreeFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeFinal

/-!
# The items of the shaded bigon that its strings are written for (Lemma 14.39 (b))

The hanging trees of the stretch `I` of the shaded bigon stand in the entry of `Q_y`, those of `J` in the entry of
`P_x`; so the contour of every interval of them is consecutive in a round of the record before the move
(`Record.sb_itemsConsecutive_I`, `Record.sb_itemsConsecutive_J`). The trees of the left side stand together at the end
of the reading of the first face of the record before the juxtaposition (`Record.sbPreMerge`), whose trees have
distinct keys (`Record.sbPreMerge_keys_nodup`); so their contour is consecutive in a round of that record
(`Record.sbPreMerge_itemsConsecutive_left`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- The items of the trees of a list, read by a record whose trees have distinct keys and hold them, are their
contour. -/
theorem Record.stretchItemsOf_wlpItemPair {s : Record} (hnd : (s.rtrees.flatMap RTree.keys).Nodup)
    {fs : List (Bool × RTree)} (hfs : ∀ g ∈ fs, g.2 ∈ s.rtrees) :
    (stretchItemsOf fs).map s.wlpItemPair = stretchContour fs := by
  have h := Record.intervalPieces_wlpItemPair hnd hfs
  have e₁ : intervalItems fs = stretchItemsOf fs := rfl
  have e₂ : intervalPieces fs = stretchContour fs := by
    unfold intervalPieces stretchContour
    exact List.flatMap_congr fun g _ => RTree.pieces_eq_contour g.2
  rw [e₁, e₂] at h
  exact h

theorem stretchItemsOf_infix {fs gs : List (Bool × RTree)} (h : fs <:+: gs) :
    stretchItemsOf fs <:+: stretchItemsOf gs := by
  obtain ⟨a, b, rfl⟩ := h
  refine ⟨stretchItemsOf a, stretchItemsOf b, ?_⟩
  simp [stretchItemsOf, List.flatMap_append, List.append_assoc]

theorem stretchContour_infix {fs gs : List (Bool × RTree)} (h : fs <:+: gs) :
    stretchContour fs <:+: stretchContour gs := by
  obtain ⟨a, b, rfl⟩ := h
  refine ⟨stretchContour a, stretchContour b, ?_⟩
  simp [stretchContour, List.flatMap_append, List.append_assoc]

namespace Record

variable {K : RecordKit} {r : Record} {d : ℕ}

/-- **The trees of the stretch `I` are consecutive in the round of `Q_y`**: the contour of every interval of them. -/
theorem sb_itemsConsecutive_I (hI : RunInv K r) (hFS : SBFaceShape r d)
    (hR₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d) {fs : List (Bool × RTree)} (hfs : fs <:+: (r.sbParts d).I) :
    r.ItemsConsecutive (stretchContour fs) := by
  have hp := Record.sb_entry_starts hI (sbF₁_mem hFS) hFS.q_mem
  have e : r.graph.right.getD (r.graph.sbQ d) 0 = r.graph.sbE₁ d := hR₁
  rw [e] at hp
  have hp' : stretchItemsOf (r.sbParts d).I <+:
      (r.sbF₁ d).2.1.getD ((r.sbF₁ d).1.idxOf (r.graph.sbQ d)) [] := hp
  have hlen := hI.facesNodup.2.2 _ (sbF₁_mem hFS)
  have hj : (r.sbF₁ d).1.idxOf (r.graph.sbQ d) < (r.sbF₁ d).2.1.length := by
    rw [hlen]; exact List.idxOf_lt_length_of_mem hFS.q_mem
  have hent : (r.sbF₁ d).2.1.getD ((r.sbF₁ d).1.idxOf (r.graph.sbQ d)) [] ∈ (r.sbF₁ d).2.1 := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have hinf : stretchItemsOf fs <:+: Record.faceReading (r.sbF₁ d) :=
    (stretchItemsOf_infix hfs).trans (hp'.isInfix.trans (infix_faceReading_of_mem hent))
  have hmap : (stretchItemsOf fs).map r.wlpItemPair = stretchContour fs :=
    Record.stretchItemsOf_wlpItemPair hI.keysNodup fun g hg =>
      r.mem_trees_lookup (r.graph.sbE₁ d) g (hfs.subset hg)
  rw [← hmap]
  exact Record.ItemsConsecutive.of_face (sbF₁_mem hFS) hinf

/-- **The trees of the stretch `J` are consecutive in the round of `P_x`**: the contour of every interval of them. -/
theorem sb_itemsConsecutive_J (hI : RunInv K r) (hFS : SBFaceShape r d)
    (hR₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) {fs : List (Bool × RTree)} (hfs : fs <:+: (r.sbParts d).J) :
    r.ItemsConsecutive (stretchContour fs) := by
  have hp := Record.sb_entry_starts hI (sbF₂_mem hFS) hFS.p_mem
  have e : r.graph.right.getD (r.graph.sbP d) 0 = r.graph.sbE₂ d := hR₂
  rw [e] at hp
  have hp' : stretchItemsOf (r.sbParts d).J <+:
      (r.sbF₂ d).2.1.getD ((r.sbF₂ d).1.idxOf (r.graph.sbP d)) [] := hp
  have hlen := hI.facesNodup.2.2 _ (sbF₂_mem hFS)
  have hj : (r.sbF₂ d).1.idxOf (r.graph.sbP d) < (r.sbF₂ d).2.1.length := by
    rw [hlen]; exact List.idxOf_lt_length_of_mem hFS.p_mem
  have hent : (r.sbF₂ d).2.1.getD ((r.sbF₂ d).1.idxOf (r.graph.sbP d)) [] ∈ (r.sbF₂ d).2.1 := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have hinf : stretchItemsOf fs <:+: Record.faceReading (r.sbF₂ d) :=
    (stretchItemsOf_infix hfs).trans (hp'.isInfix.trans (infix_faceReading_of_mem hent))
  have hmap : (stretchItemsOf fs).map r.wlpItemPair = stretchContour fs :=
    Record.stretchItemsOf_wlpItemPair hI.keysNodup fun g hg =>
      r.mem_trees_lookup (r.graph.sbE₂ d) g (hfs.subset hg)
  rw [← hmap]
  exact Record.ItemsConsecutive.of_face (sbF₂_mem hFS) hinf

/-- **Every tree of the stretches of the bigon is consecutive in a round**: its contour. -/
theorem sb_itemsConsecutive_tree (hI : RunInv K r) (hFS : SBFaceShape r d)
    (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d)
    {f : Bool × RTree} (hf : f ∈ (r.sbParts d).J ++ (r.sbParts d).I) : r.ItemsConsecutive f.2.contour := by
  have e : stretchContour [f] = f.2.contour := by simp [stretchContour]
  rw [← e]
  rcases List.mem_append.1 hf with hf | hf
  · exact sb_itemsConsecutive_J hI hFS hR.2 ((List.singleton_infix_iff _ _).2 hf)
  · exact sb_itemsConsecutive_I hI hFS hR.1 ((List.singleton_infix_iff _ _).2 hf)

/-- **An item in a round is consecutive, read either way.** -/
theorem itemsConsecutive_single_of_mem {s : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ s.faces)
    {it : RItem} (hit : it ∈ Record.faceReading f) (c : Bool) : s.ItemsConsecutive [(it.node, c)] := by
  have h := Record.ItemsConsecutive.of_face hf ((List.singleton_infix_iff _ _).2 hit)
  exact h.single (x := s.wlpItemPair it) (by simp) c

/-! ## The keys of the record before the juxtaposition -/

section Keys

theorem sbRrTrees_getD_x' (h : SBShape r d) :
    (r.sbRrTrees d).getD (r.sbParts d).ix (0, .equality .nil) = (r.sbParts d).vx.1 := by
  unfold Record.sbRrTrees
  rw [list_getD_set_ne _ _ _ h.ix_ne.symm, List.getD_eq_getElem _ _ (by simpa using h.ix_lt), List.getElem_set_self]

theorem sbRrTrees_getD_y' (h : SBShape r d) :
    (r.sbRrTrees d).getD (r.sbParts d).iy (0, .equality .nil) = (r.sbParts d).vy.1 := by
  unfold Record.sbRrTrees
  rw [List.getD_eq_getElem _ _ (by simpa using h.iy_lt), List.getElem_set_self]

theorem sbRrTrees_getD_other' {k : ℕ} (h1 : k ≠ (r.sbParts d).ix) (h2 : k ≠ (r.sbParts d).iy) :
    (r.sbRrTrees d).getD k (0, .equality .nil) = r.vertexTrees.getD k (0, .equality .nil) := by
  unfold Record.sbRrTrees
  rw [list_getD_set_ne _ _ _ (Ne.symm h2), list_getD_set_ne _ _ _ (Ne.symm h1)]

/-- The keys of the re-rooted vertex trees of the shaded bigon, by parts. -/
theorem sbRrTrees_keys_perm' (h : SBShape r d) : ((r.sbRrTrees d).flatMap fun v => v.2.keys).Perm
    (sbOtherVKeys r d ++ ((r.sbParts d).vx.1.2.keys ++ (r.sbParts d).vy.1.2.keys)) := by
  have hl : (r.sbRrTrees d).length = r.vertexTrees.length := by simp [Record.sbRrTrees]
  have hv := flatMap_perm_two (r.sbRrTrees d) (fun v => v.2.keys) (0, .equality .nil)
    (hl ▸ h.ix_lt) (hl ▸ h.iy_lt) h.ix_ne
  have ho : (((List.range (r.sbRrTrees d).length).filter fun k => decide (k ≠ (r.sbParts d).ix ∧
      k ≠ (r.sbParts d).iy)).map fun k => (r.sbRrTrees d).getD k (0, .equality .nil)) = sbOthersV r d := by
    rw [hl]
    refine List.map_congr_left fun k hk => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hk
    exact sbRrTrees_getD_other' hk.2.1 hk.2.2
  rw [ho, sbRrTrees_getD_x' h, sbRrTrees_getD_y' h] at hv
  exact hv

/-- The keys of the hanging trees of the stretches of the shaded bigon, by parts. -/
theorem stretches_keys_perm_sb (h : SBShape r d) :
    (r.stretches.flatMap fun s => s.2.flatMap fun f => f.2.keys).Perm
    (sbOtherSKeys r d ++ (leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++
      rightKeys ((r.sbParts d).J ++ (r.sbParts d).I))) := by
  have h₁ := ((List.filter_append_perm (fun s : ℕ × List (Bool × RTree) => ubKeep r.graph d s.1)
    r.stretches).flatMap_right fun s => s.2.flatMap fun f => f.2.keys).symm
  rw [List.flatMap_append] at h₁
  refine h₁.trans (List.Perm.append_left _ ?_)
  have e : ((r.stretches.filter fun s => !ubKeep r.graph d s.1).flatMap fun s => s.2.flatMap fun f => f.2.keys) =
      ((r.stretches.filter fun s => !ubKeep r.graph d s.1).flatMap Prod.snd).flatMap fun f => f.2.keys := by
    rw [List.flatMap_assoc]
  rw [e]
  exact (h.removed.flatMap_right _).trans (leftRight_perm _)

variable (hI : RunInv K r) (h : SBShape r d)
include hI h

theorem sb_vx_keys' : (r.sbParts d).vx.1.2.keys.Nodup ∧
    ∀ κ ∈ (r.sbParts d).vx.1.2.keys, κ ∈ (r.sbX d).keys ∨ (r.sbKeyBound ≤ κ ∧ κ - r.sbKeyBound ∈ (r.sbX d).keys) := by
  obtain ⟨hnd, hlt⟩ := sb_old_parts hI h
  obtain ⟨l₁, l₂, h₁, h₂⟩ := sb_rerootAt_keys r.graph r.sbKeyBound (r.vertexTrees.getD (r.sbParts d).ix
    (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) h.rootX
  refine nodup_reroot_keys (X := (r.sbX d).keys) ?_ (fun κ hκ => hlt κ (by simp [hκ])) h₁ h₂
  exact ((List.nodup_append.mp hnd).1 |> List.nodup_append.mp).1 |> List.nodup_append.mp |>.1 |>
    List.nodup_append.mp |>.2.1

theorem sb_vy_keys' : (r.sbParts d).vy.1.2.keys.Nodup ∧
    ∀ κ ∈ (r.sbParts d).vy.1.2.keys, κ ∈ (r.sbY d).keys ∨ (r.sbKeyBound ≤ κ ∧ κ - r.sbKeyBound ∈ (r.sbY d).keys) := by
  obtain ⟨hnd, hlt⟩ := sb_old_parts hI h
  obtain ⟨l₁, l₂, h₁, h₂⟩ := sb_rerootAt_keys r.graph r.sbKeyBound (r.vertexTrees.getD (r.sbParts d).iy
    (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) h.rootY
  refine nodup_reroot_keys (X := (r.sbY d).keys) ?_ (fun κ hκ => hlt κ (by simp [hκ])) h₁ h₂
  exact ((List.nodup_append.mp hnd).1 |> List.nodup_append.mp).1 |> List.nodup_append.mp |>.2.1

/-- **The keys over the trees of the record before the juxtaposition are distinct.** -/
theorem sbPreMerge_keys_nodup {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) : ((r.sbPreMerge d ops).rtrees.flatMap RTree.keys).Nodup := by
  obtain ⟨hnd, hlt⟩ := sb_old_parts hI h
  obtain ⟨hxn, hxm⟩ := sb_vx_keys' hI h
  obtain ⟨hyn, hym⟩ := sb_vy_keys' hI h
  obtain ⟨hcn, hcm⟩ := sbNewCross_keys (r := r) (d := d)
  have e : (r.sbPreMerge d ops).rtrees.flatMap RTree.keys = (r.sbRrTrees d).flatMap (fun v => v.2.keys) ++
      (r.sbNewCross d).flatMap (fun v => v.2.keys) ++
      r.stretches.flatMap fun s => s.2.flatMap fun f => f.2.keys := by
    have := rtrees_keys (r.sbPreMerge d ops)
    rw [show (r.sbPreMerge d ops).vertexTrees = r.sbRrTrees d ++ r.sbNewCross d from rfl,
      Record.sbPreMerge_stretches, List.flatMap_append] at this
    exact this
  have hp := sbRrTrees_keys_perm' (r := r) (d := d) h
  have hs := stretches_keys_perm_sb (r := r) (d := d) h
  rw [e]
  have hA := keys_assemble_preBox (O := sbOtherVKeys r d ++ sbOtherSKeys r d) (KX := (r.sbX d).keys)
    (KY := (r.sbY d).keys) (Lf := leftKeys ((r.sbParts d).J ++ (r.sbParts d).I))
    (Rg := rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)) (b := r.sbKeyBound) hnd hlt hxn hyn hcn hxm hym hcm
  refine (List.Perm.nodup_iff ?_).mpr hA
  refine ((hp.append_right _).append hs).trans (List.perm_iff_count.mpr fun x => ?_)
  simp only [List.count_append]
  omega

end Keys

/-! ## The trees of the left side in the record before the juxtaposition -/

section Left

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- The keys of the trees of the left side lie on no path of the re-rooting. -/
theorem sb_left_key_off_path (hI : RunInv K r) (h : SBShape r d) {g : Bool × RTree}
    (hg : g ∈ (r.sbParts d).J ++ (r.sbParts d).I) (hg1 : g.1 = false) {κ : ℕ} (hκ : κ ∈ g.2.keys) :
    κ ∉ sbPath r d := by
  intro hS
  obtain ⟨hnd, -⟩ := sb_old_parts hI h
  have hL : κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) :=
    List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨hg, by simp [hg1]⟩, hκ⟩
  rcases List.mem_append.mp hS with hS | hS
  · exact count_two_false hnd (sb_vx_path_keys h κ hS) hL (by simp only [List.count_append]; omega)
  · exact count_two_false hnd (sb_vy_path_keys h κ hS) hL (by simp only [List.count_append]; omega)

/-- The items of the trees of the left side are not relabelled by the re-rooting. -/
theorem sbLeftItems_relabel (hI : RunInv K r) (h : SBShape r d) :
    (r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d)) = r.sbLeftItems d := by
  refine (List.map_congr_left fun it hit => ?_).trans (List.map_id _)
  obtain ⟨g, hg, hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨hg, hg1⟩ := List.mem_filter.mp hg
  have hoff := sb_left_key_off_path hI h hg (by simpa using hg1) (RTree.ritems_keys g.2 it hit)
  unfold relabel
  rw [if_neg (fun hm => hoff ((Record.sbRrKeys_iff r d it.key).mp hm))]
  rfl

/-- The first face of the record before the juxtaposition, holding the reading `sbRead₁`. -/
theorem sbPreMerge_face₁ (hFS : SBFaceShape r d) :
    ((r.faces.getD (r.sbI₁ d) ([], [], 0)).1, [r.sbRead₁ d], (r.sbPr₄ d ops).contentOf 0) ∈
      (r.sbPreMerge d ops).faces := by
  have hlen : (r.sbRrE d ops).faces.length = r.faces.length := by
    rw [Record.sbRrE_faces, List.length_map]
  have e : (r.sbPreMerge d ops).faces.getD (r.sbI₁ d) ([], [], 0) =
      ((r.faces.getD (r.sbI₁ d) ([], [], 0)).1, [r.sbRead₁ d], (r.sbPr₄ d ops).contentOf 0) := by
    show (((r.sbRrE d ops).faces.set _ _).set _ _).getD _ _ = _
    rw [list_getD_set_ne _ _ _ (Ne.symm hFS.ne), List.getD_eq_getElem _ _ (by simpa [hlen] using hFS.i₁_lt),
      List.getElem_set_self]
  rw [← e]
  exact getD_mem_face _ _ _ (by
    show (((r.sbRrE d ops).faces.set _ _).set _ _).length > _
    simpa [hlen] using hFS.i₁_lt)

/-- The second face of the record before the juxtaposition, holding the reading `sbRead₂`. -/
theorem sbPreMerge_face₂ (hFS : SBFaceShape r d) :
    ((r.faces.getD (r.sbI₂ d) ([], [], 0)).1, [r.sbRead₂ d], (r.sbPr₄ d ops).contentOf 1) ∈
      (r.sbPreMerge d ops).faces := by
  have hlen : (r.sbRrE d ops).faces.length = r.faces.length := by
    rw [Record.sbRrE_faces, List.length_map]
  have e : (r.sbPreMerge d ops).faces.getD (r.sbI₂ d) ([], [], 0) =
      ((r.faces.getD (r.sbI₂ d) ([], [], 0)).1, [r.sbRead₂ d], (r.sbPr₄ d ops).contentOf 1) := by
    show (((r.sbRrE d ops).faces.set _ _).set _ _).getD _ _ = _
    rw [List.getD_eq_getElem _ _ (by simpa [hlen] using hFS.i₂_lt), List.getElem_set_self]
  rw [← e]
  exact getD_mem_face _ _ _ (by
    show (((r.sbRrE d ops).faces.set _ _).set _ _).length > _
    simpa [hlen] using hFS.i₂_lt)

/-- **The trees of the left side are consecutive in a round of the record before the juxtaposition**: every interval
of their contour. -/
theorem sbPreMerge_itemsConsecutive_left (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d)
    {L : List (ℕ × Bool)} (hL : L <:+: stretchContour ((r.sbJI d).filter fun f => !f.1)) :
    (r.sbPreMerge d ops).ItemsConsecutive L := by
  have hnd := sbPreMerge_keys_nodup hI h ops
  have hmap : (r.sbLeftItems d).map (r.sbPreMerge d ops).wlpItemPair =
      stretchContour ((r.sbJI d).filter fun f => !f.1) :=
    Record.stretchItemsOf_wlpItemPair hnd fun g hg => by
      obtain ⟨hg, -⟩ := List.mem_filter.mp hg
      rcases List.mem_append.mp hg with hg | hg
      · exact Record.mem_trees_lookup (r.sbPreMerge d ops) (r.graph.sbE₂ d) g hg
      · exact Record.mem_trees_lookup (r.sbPreMerge d ops) (r.graph.sbE₁ d) g hg
  have hsuf : r.sbLeftItems d <:+: Record.faceReading
      ((r.faces.getD (r.sbI₁ d) ([], [], 0)).1, [r.sbRead₁ d], (r.sbPr₄ d ops).contentOf 0) := by
    have e : Record.faceReading
        ((r.faces.getD (r.sbI₁ d) ([], [], 0)).1, [r.sbRead₁ d], (r.sbPr₄ d ops).contentOf 0) = r.sbRead₁ d := by
      simp [Record.faceReading]
    rw [e, Record.sbRead₁, List.map_append, sbLeftItems_relabel hI h]
    exact (List.suffix_append _ _).isInfix
  exact (Record.ItemsConsecutive.of_face (sbPreMerge_face₁ ops hFS) hsuf).infix (hmap ▸ hL)

/-- **An item of the readings of the two faces across the bigon before the juxtaposition is consecutive**, read
either way. -/
theorem sbPreMerge_itemsConsecutive_merged (h : SBShape r d) (hI : RunInv K r) (hFS : SBFaceShape r d)
    {it : RItem} (hit : it ∈ r.sbReading₀ d) (c : Bool) : (r.sbPreMerge d ops).ItemsConsecutive [(it.node, c)] := by
  rw [← Record.sbMergedRot_eq hI d h hFS, Record.sbMergedRot] at hit
  have h₁ : ∀ x ∈ r.sbRead₁ d, (r.sbPreMerge d ops).ItemsConsecutive [(x.node, c)] := fun x hx =>
    itemsConsecutive_single_of_mem (sbPreMerge_face₁ ops hFS) (by simpa [Record.faceReading] using hx) c
  have h₂ : ∀ x ∈ r.sbRead₂ d, (r.sbPreMerge d ops).ItemsConsecutive [(x.node, c)] := fun x hx =>
    itemsConsecutive_single_of_mem (sbPreMerge_face₂ ops hFS) (by simpa [Record.faceReading] using hx) c
  rcases List.mem_append.mp hit with hit | hit
  · rcases List.mem_append.mp hit with hit | hit
    · exact h₂ it (by rw [Record.sbRead₂_split]; exact List.mem_append_right _ hit)
    · exact h₁ it hit
  · exact h₂ it (by rw [Record.sbRead₂_split]; exact List.mem_append_left _ hit)

end Left

end Record

end SymPlGH.Paper.Section14Record
