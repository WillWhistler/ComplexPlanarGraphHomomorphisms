module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxTreeFacts

/-!
# The runs of the shaded doubled leaf: the items of the record before the box (Lemma
14.39(d))

Every item of every reading of the record before the box (`Record.slPreBox`) is a side of a crossing of its trees or
a readout leaf of its trees (`Record.slPreBox_items_named`): an old item, relabelled by the re-rooting, names the
re-rooted crossing or readout leaf; a side of the crossing `2b` and a side of a crossing `2b + 1 + i` of a tree of the
left side name the new crossings; the items of the hanging trees are old items of the record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **An item names a crossing or a readout leaf of the trees of a record**: a side of a crossing of its key, or a
readout leaf of its key. -/
def Record.ItemNamed (s : Record) (it : RItem) : Prop :=
  (∃ b, it.side = some b ∧ ∃ p, (it.key, p) ∈ Record.crossingItems s) ∨
    (it.side = none ∧ ∃ p d', (it.key, p, d') ∈ Record.readoutItems s)

/-- The items of the near sides of the stretch: items of the trees of the right side, or near sides of the new
crossings. -/
theorem sbStretchNear_items : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    ∀ it ∈ sbStretchNear fs keys nodes, (∃ f ∈ fs, it ∈ f.2.ritems) ∨
      (∃ c, it.side = some c ∧ (0, .crossing it.key it.node true (.equality .nil)) ∈ sbStretchCross fs keys nodes)
  | [], _, _, it, hit => by simp [sbStretchNear] at hit
  | f :: fs, keys, nodes, it, hit => by
    by_cases h : f.1 = true
    · have e1 : sbStretchNear (f :: fs) keys nodes = f.2.ritems ++ sbStretchNear fs keys nodes := by
        simp [sbStretchNear, h]
      have e2 : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys nodes := by simp [sbStretchCross, h]
      rw [e1] at hit; rw [e2]
      rcases List.mem_append.mp hit with hit | hit
      · exact .inl ⟨f, List.mem_cons_self, hit⟩
      · rcases sbStretchNear_items fs keys nodes it hit with ⟨g, hg, hi⟩ | hc
        · exact .inl ⟨g, List.mem_cons_of_mem _ hg, hi⟩
        · exact .inr hc
    · have hf : f.1 = false := by simpa using h
      cases hn : nodes.headD none with
      | none =>
        have e1 : sbStretchNear (f :: fs) keys nodes = sbStretchNear fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchNear, hf, hn]
        have e2 : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e1] at hit; rw [e2]
        rcases sbStretchNear_items fs keys.tail nodes.tail it hit with ⟨g, hg, hi⟩ | hc
        · exact .inl ⟨g, List.mem_cons_of_mem _ hg, hi⟩
        · exact .inr hc
      | some p =>
        have e1 : sbStretchNear (f :: fs) keys nodes =
            ⟨keys.headD 0, some false, p⟩ :: sbStretchNear fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchNear, hf, hn]
        have e2 : sbStretchCross (f :: fs) keys nodes =
            (0, .crossing (keys.headD 0) p true (.equality .nil)) :: sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e1] at hit; rw [e2]
        rcases List.mem_cons.mp hit with rfl | hit
        · exact .inr ⟨false, rfl, List.mem_cons_self⟩
        · rcases sbStretchNear_items fs keys.tail nodes.tail it hit with ⟨g, hg, hi⟩ | ⟨c, hc, hm⟩
          · exact .inl ⟨g, List.mem_cons_of_mem _ hg, hi⟩
          · exact .inr ⟨c, hc, List.mem_cons_of_mem _ hm⟩

/-- The items of the far sides of the stretch are far sides of the new crossings. -/
theorem sbStretchFar_items : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    ∀ it ∈ sbStretchFar fs keys nodes,
      ∃ c, it.side = some c ∧ (0, .crossing it.key it.node true (.equality .nil)) ∈ sbStretchCross fs keys nodes
  | [], _, _, it, hit => by simp [sbStretchFar] at hit
  | f :: fs, keys, nodes, it, hit => by
    by_cases h : f.1 = true
    · have e1 : sbStretchFar (f :: fs) keys nodes = sbStretchFar fs keys nodes := by simp [sbStretchFar, h]
      have e2 : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys nodes := by simp [sbStretchCross, h]
      rw [e1] at hit; rw [e2]
      exact sbStretchFar_items fs keys nodes it hit
    · have hf : f.1 = false := by simpa using h
      cases hn : nodes.headD none with
      | none =>
        have e1 : sbStretchFar (f :: fs) keys nodes = sbStretchFar fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchFar, hf, hn]
        have e2 : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e1] at hit; rw [e2]
        exact sbStretchFar_items fs keys.tail nodes.tail it hit
      | some p =>
        have e1 : sbStretchFar (f :: fs) keys nodes =
            sbStretchFar fs keys.tail nodes.tail ++ [⟨keys.headD 0, some true, p⟩] := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchFar, hf, hn]
        have e2 : sbStretchCross (f :: fs) keys nodes =
            (0, .crossing (keys.headD 0) p true (.equality .nil)) :: sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e1] at hit; rw [e2]
        rcases List.mem_append.mp hit with hit | hit
        · obtain ⟨c, hc, hm⟩ := sbStretchFar_items fs keys.tail nodes.tail it hit
          exact ⟨c, hc, List.mem_cons_of_mem _ hm⟩
        · rw [List.mem_singleton] at hit; subst hit
          exact ⟨true, rfl, List.mem_cons_self⟩

theorem faceReading_map_mem {a : List ℕ} {l : List (List RItem)} {c : ℕ} {g : RItem → RItem} {it : RItem}
    (h : it ∈ Record.faceReading (a, l.map (List.map g), c)) : ∃ it₀ ∈ Record.faceReading (a, l, c), it = g it₀ := by
  rw [faceReading_mem_iff] at h
  simp only [List.mem_flatten, List.mem_map] at h
  obtain ⟨M, ⟨L, hL, hLM⟩, hiM⟩ := h
  subst hLM
  obtain ⟨it₀, hi, e⟩ := List.mem_map.mp hiM
  exact ⟨it₀, (faceReading_mem_iff _ _).mpr (List.mem_flatten.mpr ⟨L, hL, hi⟩), e.symm⟩

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} (R : Record) {d : ℕ}

theorem slRr_cross_sub {x : ℕ × ℕ} (hx : x ∈ Record.crossingItems (r.slRr R d)) :
    x ∈ Record.crossingItems (r.slPreBox ops R d) := by
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
  refine List.mem_flatMap.mpr ⟨t, ?_, hx⟩
  have ht' : t ∈ (r.sbRrTrees d).map Prod.snd ++ r.stretches.flatMap (fun s => s.2.map Prod.snd) := ht
  show t ∈ (r.sbRrTrees d ++ r.sbNewCross d).map Prod.snd ++ r.stretches.flatMap (fun s => s.2.map Prod.snd)
  simp only [List.map_append, List.mem_append] at ht' ⊢
  tauto

theorem slRr_read_sub {x : ℕ × ℕ × ℕ} (hx : x ∈ Record.readoutItems (r.slRr R d)) :
    x ∈ Record.readoutItems (r.slPreBox ops R d) := by
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
  refine List.mem_flatMap.mpr ⟨t, ?_, hx⟩
  have ht' : t ∈ (r.sbRrTrees d).map Prod.snd ++ r.stretches.flatMap (fun s => s.2.map Prod.snd) := ht
  show t ∈ (r.sbRrTrees d ++ r.sbNewCross d).map Prod.snd ++ r.stretches.flatMap (fun s => s.2.map Prod.snd)
  simp only [List.map_append, List.mem_append] at ht' ⊢
  tauto

theorem newCross_cross_mem {κ p : ℕ} (hm : (0, RTree.crossing κ p true (.equality .nil)) ∈ r.sbNewCross d) :
    (κ, p) ∈ Record.crossingItems (r.slPreBox ops R d) := by
  refine List.mem_flatMap.mpr ⟨RTree.crossing κ p true (.equality .nil), ?_, by simp [RTree.crossingsKN]⟩
  show _ ∈ (r.sbRrTrees d ++ r.sbNewCross d).map Prod.snd ++ r.stretches.flatMap (fun s => s.2.map Prod.snd)
  exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_append_right _ hm, rfl⟩)

variable (hI : RunInv K r) (h : SLShape r d)
include hI h

omit hI in
/-- The keys of the paths of the re-rooting lie below the key bound. -/
theorem sbPath_lt : ∀ κ ∈ sbPath r d, κ < r.sbKeyBound := by
  intro κ hκ
  have hmx : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2 ∈ r.trees := by
    rw [List.getD_eq_getElem _ _ h.ix_lt]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem h.ix_lt))
  have hmy : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2 ∈ r.trees := by
    rw [List.getD_eq_getElem _ _ h.iy_lt]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem h.iy_lt))
  rcases List.mem_append.mp hκ with hκ | hκ
  · rw [Record.sbParts_vx] at hκ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (sbRerootAt_path_cross _ _ _ _ h.rootX κ hκ)
    exact r.keys_lt_sbKeyBound _ hmx _ (RTree.key_mem_of_crossData _ c hc)
  · rw [Record.sbParts_vy] at hκ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (sbRerootAt_path_cross _ _ _ _ h.rootY κ hκ)
    exact r.keys_lt_sbKeyBound _ hmy _ (RTree.key_mem_of_crossData _ c hc)

omit hI in
/-- An item with a key from the key bound on is not relabelled. -/
theorem relabel_of_ge {it : RItem} (hk : r.sbKeyBound ≤ it.key) : relabel r.sbKeyBound (r.sbRrKeys d) it = it := by
  unfold relabel
  rw [if_neg]
  intro hm
  obtain ⟨κ, hκ, e⟩ := List.mem_map.mp hm
  have := sbPath_lt h κ hκ
  omega

/-- **An old item of the trees, relabelled, names a crossing or readout leaf of the record before the box.** -/
theorem slPreBox_named_old {it : RItem} (hit : it ∈ r.trees.flatMap RTree.ritems) :
    ItemNamed (r.slPreBox ops R d) (relabel r.sbKeyBound (r.sbRrKeys d) it) := by
  have rI := Record.slRr_rerootItems hI h R
  obtain ⟨t, ht, hti⟩ := List.mem_flatMap.mp hit
  obtain ⟨hc, hr⟩ := RTree.ritems_kn t it hti
  rw [ItemNamed, relabel_key_rerootKey]
  cases hs : it.side with
  | none =>
    obtain ⟨e, he⟩ := hr hs
    have hR : (it.key, it.node, e) ∈ Record.readoutItems (r.slR R) := List.mem_flatMap.mpr ⟨t, ht, he⟩
    refine .inr ⟨?_, it.node, e, slRr_read_sub ops R (rI.read_of hR)⟩
    unfold relabel; split <;> simp [hs]
  | some b =>
    have hC : (it.key, it.node) ∈ Record.crossingItems (r.slR R) := List.mem_flatMap.mpr ⟨t, ht, hc b hs⟩
    have hsd : ∃ b', (relabel r.sbKeyBound (r.sbRrKeys d) it).side = some b' := by
      unfold relabel; split <;> simp [hs]
    obtain ⟨b', hb'⟩ := hsd
    exact .inl ⟨b', hb', it.node, slRr_cross_sub ops R (rI.cross_of hC)⟩

/-- **A side of a new crossing names that crossing**, unrelabelled. -/
theorem slPreBox_named_new {it : RItem} {c : Bool} (hs : it.side = some c)
    (hm : (0, RTree.crossing it.key it.node true (.equality .nil)) ∈ r.sbNewCross d) (hk : r.sbKeyBound ≤ it.key) :
    ItemNamed (r.slPreBox ops R d) (relabel r.sbKeyBound (r.sbRrKeys d) it) := by
  rw [relabel_of_ge h hk]
  exact .inl ⟨c, hs, it.node, newCross_cross_mem ops R hm⟩

/-- **The items of the reading of `W` before the box name crossings or readout leaves**, the white corners and `ρ`
being old items. -/
theorem slPreRead_named (hseg : ∀ it ∈ r.slSegU d ++ r.slSegR d ++ r.slRho d, it ∈ r.allItems) :
    ∀ it ∈ r.slPreRead d, ItemNamed (r.slPreBox ops R d) it := by
  have hold : ∀ it ∈ r.slSegU d ++ r.slSegR d ++ r.slRho d,
      ItemNamed (r.slPreBox ops R d) (relabel r.sbKeyBound (r.sbRrKeys d) it) := fun it hit =>
    slPreBox_named_old ops R hI h (hI.itemsOfTrees it (hseg it hit))
  have hL : (r.sbLeftKeys d).length = (r.sbParts d).sL.1.length := by simp [Record.sbLeftKeys]
  have hLk : ∀ κ ∈ r.sbLeftKeys d, r.sbKeyBound ≤ κ := by
    intro κ hκ; unfold Record.sbLeftKeys at hκ
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hκ; omega
  have hcrossNew : ∀ κ p, (0, RTree.crossing κ p true (.equality .nil)) ∈
      sbStretchCross (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 →
      (0, RTree.crossing κ p true (.equality .nil)) ∈ r.sbNewCross d ∧ r.sbKeyBound ≤ κ := by
    intro κ p hm
    refine ⟨by rw [sbNewCross_eq]; exact List.mem_append_right _ hm, ?_⟩
    obtain ⟨κ', hκ', p', e⟩ := sbStretchCross_keys _ _ _ hL _ hm
    simp only [Prod.mk.injEq, RTree.crossing.injEq] at e
    rw [e.2.1]; exact hLk κ' hκ'
  have hside : ∀ c, ∀ it ∈ r.sbSide2b d c, ItemNamed (r.slPreBox ops R d) (relabel r.sbKeyBound (r.sbRrKeys d) it) := by
    intro c it hit
    unfold sbSide2b at hit
    cases hs : (r.sbParts d).sI.1 with
    | none => rw [hs] at hit; simp at hit
    | some p =>
      rw [hs, List.mem_singleton] at hit; subst hit
      refine slPreBox_named_new ops R hI h (c := c) rfl ?_ (by simp only; omega)
      rw [sbNewCross_eq]; refine List.mem_append_left _ ?_
      simp [crossTreeOf, hs]
  have hjiTree : ∀ f ∈ r.sbJI d, ∀ it ∈ f.2.ritems, it ∈ r.trees.flatMap RTree.ritems := fun f hf it hit =>
    List.mem_flatMap.mpr ⟨f.2, r.sb_JI_trees d hf, hit⟩
  have hP : ∀ it ∈ r.slPreP d, ItemNamed (r.slPreBox ops R d) (relabel r.sbKeyBound (r.sbRrKeys d) it) := by
    intro it hit
    unfold slPreP at hit
    rcases List.mem_append.mp hit with hit | hit
    · rcases List.mem_append.mp hit with hit | hit
      · exact hside false it hit
      · unfold sbLeftItems at hit
        obtain ⟨f, hf, hi⟩ := List.mem_flatMap.mp hit
        exact slPreBox_named_old ops R hI h (hjiTree f (List.mem_filter.mp hf).1 it hi)
    · obtain ⟨c, hc, hm⟩ := sbStretchFar_items _ _ _ it hit
      obtain ⟨hm', hk⟩ := hcrossNew _ _ hm
      exact slPreBox_named_new ops R hI h hc hm' hk
  have hQ : ∀ it ∈ r.slPreQ d, ItemNamed (r.slPreBox ops R d) (relabel r.sbKeyBound (r.sbRrKeys d) it) := by
    intro it hit
    unfold slPreQ at hit
    rcases List.mem_append.mp hit with hit | hit
    · rcases sbStretchNear_items _ _ _ it hit with ⟨f, hf, hi⟩ | ⟨c, hc, hm⟩
      · exact slPreBox_named_old ops R hI h (hjiTree f hf it hi)
      · obtain ⟨hm', hk⟩ := hcrossNew _ _ hm
        exact slPreBox_named_new ops R hI h hc hm' hk
    · exact hside true it hit
  intro it hit
  unfold slPreRead at hit
  obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
  simp only [List.mem_append] at hit₀
  have hseg' : ∀ x, x ∈ r.slSegU d ∨ x ∈ r.slSegR d ∨ x ∈ r.slRho d →
      ItemNamed (r.slPreBox ops R d) (relabel r.sbKeyBound (r.sbRrKeys d) x) := fun x hx =>
    hold x (by simp only [List.mem_append]; tauto)
  cases hsd : r.graph.slSide d <;> simp only [hsd, Bool.false_eq_true, ↓reduceIte] at hit₀ <;>
    rcases hit₀ with (((h1 | h1) | h1) | h1) | h1
  all_goals first
    | exact hseg' _ (.inl h1) | exact hseg' _ (.inr (.inl h1)) | exact hseg' _ (.inr (.inr h1))
    | exact hP _ h1 | exact hQ _ h1

/-- **Every item of every reading of the record before the box names a crossing or a readout leaf of its trees.** -/
theorem slPreBox_items_named (hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length)
    (hseg : ∀ it ∈ r.slSegU d ++ r.slSegR d ++ r.slRho d, it ∈ r.allItems) :
    ∀ f, f < (r.slPreBox ops R d).faces.length →
      ∀ it ∈ Record.faceReading ((r.slPreBox ops R d).faces.getD f ([], [], 0)),
      (∃ b, it.side = some b ∧ ∃ p, (it.key, p) ∈ Record.crossingItems (r.slPreBox ops R d)) ∨
        (it.side = none ∧ ∃ p d', (it.key, p, d') ∈ Record.readoutItems (r.slPreBox ops R d)) := by
  intro f hf it hit
  by_cases hfW : f = Section14Record.faceOf r (r.graph.L d)
  · subst hfW
    rw [slPreBox_reading_W ops r R d hW] at hit
    exact slPreRead_named ops R hI h hseg it hit
  · rw [slPreBox_getD_O ops r R d hfW] at hit
    have rI := Record.slRr_rerootItems hI h R
    have e : (r.slRrE R d).faces = (r.slRr R d).faces := rfl
    rw [e, rI.face_getD] at hit
    obtain ⟨it₀, hit₀, rfl⟩ := faceReading_map_mem hit
    have hmem : it₀ ∈ r.allItems := by
      have : it₀ ∈ Record.faceReading ((r.slR R).faces.getD f ([], [], 0)) := by
        have e2 : (r.slR R).faces.getD f ([], [], 0) = (((r.slR R).faces.getD f ([], [], 0)).1,
            ((r.slR R).faces.getD f ([], [], 0)).2.1, ((r.slR R).faces.getD f ([], [], 0)).2.2) := rfl
        rw [e2]; exact hit₀
      exact mem_allItems_of_faceReading this
    exact slPreBox_named_old ops R hI h (hI.itemsOfTrees it₀ hmem)

end Record

end SymPlGH.Paper.Section14Record
