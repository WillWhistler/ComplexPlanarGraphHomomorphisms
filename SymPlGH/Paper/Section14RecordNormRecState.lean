module

public import SymPlGH.Paper.Section14RecordNormRecItems
public import SymPlGH.Paper.Section14RecordMoveM2InvExprs

/-!
# The trees of a record against the state (proof of Lemma 14.23, `Trees`)

Let a record describe an unmarked state with the invariant and without ghosts. Every tree of the record is matched
by a tree of the state (`vertex_match`, `stretch_match`); the hanging trees lie on edges of shaded faces
(`black_of_stretch`). The cleaned trees of the state have a leaf or a decoder everywhere, so the trees of the record
have a leaf below every crossing; the hanging trees have no corner leaves (`tree_facts`). Hence the trees are ready
for the normal form (`normReady`), and their legs read the letters of the state (`trees_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

theorem ENode.nodesBelow_le_norm {b b' : ℕ} (hb : b ≤ b') : ∀ e : ENode, e.NodesBelow b → e.NodesBelow b'
  | .fixed _ s g, h => ⟨fun p hp => by have := h.1 p hp; omega, fun p hp => by have := h.2 p hp; omega⟩
  | .cup p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .placeCup p _ _, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .close _ _ p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .ident p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .fixedMap _ s g, h => ⟨fun p hp => by have := h.1 p hp; omega, fun p hp => by have := h.2 p hp; omega⟩
  | .transport p _ _, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .detached t _, h => RTree.nodesBelow_le hb t h
  | .juxt _ _, _ => trivial
  | .rotate _ _, _ => trivial
  | .apply _ _, _ => trivial
  | .scalar _ _, _ => trivial
  | .mtensor _ _, _ => trivial
  | .mcomp _ _, _ => trivial
  | .bend _ _, _ => trivial
  | .rotMap _ _ _ _, _ => trivial

theorem lookup_of_mem_nodup_norm {β : Type} : ∀ {l : List (ℕ × β)} {s : ℕ × β}, (l.map Prod.fst).Nodup → s ∈ l →
    l.lookup s.1 = some s.2
  | [], _, _, h => by simp at h
  | (a, b) :: l, s, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.lookup]
    · have hne : s.1 ≠ a := fun e => hnd.1 (e ▸ List.mem_map_of_mem h)
      have : (s.1 == a) = false := by simpa using hne
      simp only [List.lookup, this]
      exact lookup_of_mem_nodup_norm hnd.2 h

theorem forall₂_mem_right_norm {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ b ∈ l', ∃ a ∈ l, R a b
  | [], [], .nil, _, h => by simp at h
  | a :: _, _ :: _, .cons hab h, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hab⟩
    · obtain ⟨a', ha', h'⟩ := forall₂_mem_right_norm h b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem forall₂_mem_left_norm {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ a ∈ l, ∃ b ∈ l', R a b
  | [], [], .nil, _, h => by simp at h
  | _ :: _, b :: _, .cons hab h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, List.mem_cons_self, hab⟩
    · obtain ⟨b', hb', h'⟩ := forall₂_mem_left_norm h a ha
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

/-- A contour without corners is its items. -/
theorem RTree.citems_of_leaves (ws : WordProgram) (nm : Naming) (t : RTree) (hf : t.ReadoutsFit ws)
    (h : (t.toCTree ws nm).leaves = []) : t.citems = t.ritems.map Sum.inl := by
  rw [CTree.leaves_eq_items, RTree.items_toCTree ws nm t hf] at h
  rw [RTree.ritems_eq]
  refine eq_map_inl_of_all fun y hy => ?_
  cases y with
  | inl it => exact ⟨it, rfl⟩
  | inr c =>
    exfalso
    have : Sum.inr c ∈ t.citems.flatMap (cexp ws nm) := List.mem_flatMap.mpr ⟨_, hy, by simp [cexp]⟩
    have : c ∈ (t.citems.flatMap (cexp ws nm)).filterMap Sum.getRight? :=
      List.mem_filterMap.mpr ⟨_, this, rfl⟩
    rw [h] at this
    simp at this

section State

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **A stretch of the record is the fringe of the edge of a dart.** -/
theorem stretch_match (hd : DenotesE Kt K r nm e st) (hs : StageInv K letters r) :
    ∀ s ∈ r.stretches, ∃ d : Dt, (e d).val = s.1 ∧ List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) =>
      f.1 = g.1 ∧ CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (st.fringes d) s.2 := by
  intro s hs'
  refine ⟨e.symm ⟨s.1, hs.stretchesKeyed.2 s hs'⟩, by simp, ?_⟩
  have := hd.2.1.2.2.2.2.2.2.1 (e.symm ⟨s.1, hs.stretchesKeyed.2 s hs'⟩)
  simp only [Equiv.apply_symm_apply] at this
  rwa [lookup_of_mem_nodup_norm hs.stretchesKeyed.1 hs', Option.getD_some] at this

/-- **A tree of a vertex of the record is the tree of a vertex of the state.** -/
theorem vertex_match (hd : DenotesE Kt K r nm e st) :
    ∀ w ∈ r.vertexTrees, ∃ v ∈ st.verts, (e v.root).val = w.1 ∧
      CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree r.program nm) := by
  intro w hw
  obtain ⟨vs, hperm, hvs⟩ := hd.2.1.2.2.2.2.2.1
  obtain ⟨v, hv, h⟩ := forall₂_mem_right_norm hvs w hw
  exact ⟨v, hperm.mem_iff.mp hv, h⟩

/-- **The darts of the stretches lie on shaded faces.** -/
theorem black_of_stretch (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hs : StageInv K letters r) {s : ℕ × List (Bool × RTree)} (hs' : s ∈ r.stretches) {d : Dt}
    (hde : (e d).val = s.1) : d ∈ st.blacks.flatten := by
  have hcol : st.C.faceColour d = true := by
    rw [hd.2.1.2.2.2.1 d, hde]; exact hs.stretchesShaded s hs'
  have cover := hu.records.face_cover d
  simp only [List.flatten_append, List.mem_append] at cover
  rcases cover with (h | h) | h
  · exact h
  · obtain ⟨L, hL, hdL⟩ := List.mem_flatten.mp h
    have := (hu.records.whiteCycle L hL).2 d hdL
    rw [hcol] at this; cases this
  · obtain ⟨L, hL, hdL⟩ := List.mem_flatten.mp h
    have := (hu.records.outerCycle L hL).2 d hdL
    rw [hcol] at this; cases this

/-- **The cleaned tree of a vertex has a leaf or a decoder everywhere**, and the tree of the record has a leaf below
every crossing. -/
theorem vertex_facts (hng : NoGhost st) {w : ℕ × RTree}
    (hvl : 0 < w.2.leaves ∨ w.2 = .equality .nil) {v : VRec Dt} (hv : v ∈ st.verts)
    (hm : CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree r.program nm)) :
    CTree.AllLive v.tree.clean ∧ w.2.StubFree := by
  rcases hvl with hvl | hvl
  · have hl : CTree.live v.tree = true := by
      rw [← CTree.live_clean_norm, ← hm.2.live_eq, RTree.live_toCTree]
      simpa using Nat.ne_of_gt hvl
    have hal := CTree.allLive_clean _ (CTree.allLive_of_noGhost _ hl (hng.1 v hv))
    exact ⟨hal, RTree.stubFree_of_merged hm.2 hal⟩
  · -- a vertex whose tree is a leg that ends nowhere
    have hm2 := hm.2
    rw [hvl] at hm2 ⊢
    obtain ⟨CS, hCS, hF⟩ := merged_copy_inv_norm hm2
    rw [mergedF_nil_left hF] at hCS
    rw [hCS]
    exact ⟨trivial, trivial⟩

/-- **The cleaned fringe tree has a leaf or a decoder everywhere**, and the hanging tree of the record has a leaf,
a leaf below every crossing and no corner leaf. -/
theorem hang_facts (hu : UInv Kt letters decs PM st) (hng : NoGhost st) (hs : StageInv K letters r)
    {d : Dt} (hdb : d ∈ st.blacks.flatten) {f : Bool × CTree} (hf : f ∈ st.fringes d) {g : Bool × RTree}
    (hg : g.2 ∈ r.rtrees) (hm : CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) :
    CTree.AllLive f.2.clean ∧ g.2.StubFree ∧ 0 < g.2.leaves ∧ g.2.citems = g.2.ritems.map Sum.inl := by
  have hng' := hng.2 d hdb
  rw [List.any_eq_false] at hng'
  have hfg := hng' f hf
  simp only [fringeHasGhost, Bool.or_eq_true, not_or, Bool.not_eq_true] at hfg
  have hl : CTree.live f.2 = true := CTree.live_of_noGhost_norm hfg.1 hfg.2
  have hal := CTree.allLive_clean _ (CTree.allLive_of_noGhost _ hl hfg.2)
  refine ⟨hal, RTree.stubFree_of_merged hm.2 hal, ?_, ?_⟩
  · have : CTree.live (g.2.toCTree r.program nm) = true := by rw [hm.2.live_eq, CTree.live_clean_norm]; exact hl
    rw [RTree.live_toCTree] at this
    simpa [Nat.pos_iff_ne_zero] using this
  · refine RTree.citems_of_leaves r.program nm _ (hs.fit _ hg) ?_
    rw [← hm.1.leaves]
    exact (hu.fringe_ok d f hf).1

theorem mem_rtrees_of_stretch {s : ℕ × List (Bool × RTree)} (hs' : s ∈ r.stretches) {g : Bool × RTree}
    (hg : g ∈ s.2) : g.2 ∈ r.rtrees :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs', List.mem_map_of_mem hg⟩)

/-- **Every tree of the record has a leaf below every crossing.** -/
theorem trees_stubFree (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hng : NoGhost st)
    (hs : StageInv K letters r) : ∀ t ∈ r.trees, t.StubFree := by
  intro t ht
  simp only [Record.trees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨w, hw, rfl⟩ | ⟨s, hs', g, hg, rfl⟩
  · obtain ⟨v, hv, -, hm⟩ := vertex_match hd w hw
    exact (vertex_facts hng (hs.vertexLeaves w hw) hv hm).2
  · obtain ⟨d, hde, hF⟩ := stretch_match hd hs s hs'
    obtain ⟨f, hf, -, hm⟩ := forall₂_mem_right_norm hF g hg
    exact (hang_facts hu hng hs (black_of_stretch hd hu hs hs' hde) hf (mem_rtrees_of_stretch hs' hg) hm).2.1

/-- **The trees of the record are ready for the normal form.** -/
theorem normReady (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hng : NoGhost st)
    (hs : StageInv K letters r) : NormReady (r.program, r.normKey) r.trees :=
  ⟨hs.backward, hs.treesBelow, fun t ht κ hκ => r.lt_normKey_trees (List.mem_flatMap.mpr ⟨t, ht, hκ⟩), hs.fit,
    trees_stubFree hd hu hng hs, hs.keysNodup⟩

/-- **The legs of the trees of the record read the letters of the state.** -/
theorem trees_letters (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hs : StageInv K letters r) :
    ∀ t ∈ r.rtrees, t.Letters st.ltr r.program nm := by
  have hlet := hd.2.2.1
  have hro := hd.2.2.2.1
  have key : ∀ (sd : Bool) (T : CTree) (t : RTree), t ∈ r.rtrees → T.WF (Kt.strand sd) letters →
      CTree.Matches Kt sd T (t.toCTree r.program nm) → (sd, t.toCTree r.program nm) ∈ r.strandTrees nm →
      t.Letters st.ltr r.program nm := by
    intro sd T t ht hwf hm hst
    have hlen := (hm.2.lenOK (CTree.WF_clean _ letters T hwf))
    refine RTree.letters_of_ctree st.ltr (Kt.strand sd) _ _ t hlen ?_ (hro t ht)
    exact map_of_zip st.ltr (hlet _ hst) (CTree.legs_length_of_lenOK _ hlen)
  intro t ht
  rcases List.mem_append.mp ht with ht' | ht'
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨v, hv, hroot, hm⟩ := vertex_match hd w hw
    refine key _ v.tree w.2 ht (hu.tree_ok v hv).1 hm ?_
    refine List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, ?_⟩)
    rw [← hroot, ← hd.2.1.2.2.1 v.root]
  · obtain ⟨s, hs', ht''⟩ := List.mem_flatMap.mp ht'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht''
    obtain ⟨d, -, hF⟩ := stretch_match hd hs s hs'
    obtain ⟨f, hf, hfg, hm⟩ := forall₂_mem_right_norm hF g hg
    refine key g.1 f.2 g.2 ht (hfg ▸ (hu.fringe_ok d f hf).2.1) (hfg ▸ hm) ?_
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs', List.mem_map.mpr ⟨g, hg, rfl⟩⟩)

end State

end SymPlGH.Paper.Section14Record
