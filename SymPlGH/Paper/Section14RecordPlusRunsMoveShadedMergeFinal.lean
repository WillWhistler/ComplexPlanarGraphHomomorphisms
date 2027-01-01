module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeReading
public import SymPlGH.Paper.Section14RecordMoveShadedStubWords

/-!
# The merge of the shaded bigon keeps the runs of the diagram, from the shape of the move (proof of Lemma 14.23)

The facts of the merged reading that `Record.sbMerge_plusRunInvW` takes hold at the shaded bigon:

* the merged reading after the last rotation is the merged reading before the normal forms
  (`Record.sbMergedRot_eq`), so the two match item by item, and their items lie on the program of the move;
* the removed crossings are crossings of the record before the juxtaposition (`Record.sb_stub_cross`): a crossing
  over a subtree without leaves of a grafted tree is a crossing of the re-rooted vertex tree, of a tree of the
  stretches, or a new crossing of a graft;
* standing in blocks in the merged reading, the removed crossings close at their sides (`sbMergeCloses_of_blocks`);
* the crossings and readout leaves of the record before the juxtaposition lie on the program of the move
  (`Record.sbPreMerge_nodes_lt`), and so do those of the record after the merge (`Record.sbMerge_nodes_lt`).

So `Record.sbMerge_plusRunInvW'` keeps the runs of the diagram from the record before the juxtaposition to the record
after the merge.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Crossings of the grafted trees -/

mutual
theorem RTree.deadCross_kn : ∀ (t : RTree), ∀ x ∈ t.deadCross, (x.1, x.2.1) ∈ t.crossingsKN
  | .equality cs, x, hx => RForest.deadCross_kn cs x hx
  | .crossing key p inv c, x, hx => by
    simp only [RTree.deadCross, List.mem_append] at hx
    simp only [RTree.crossingsKN, List.mem_cons]
    rcases hx with hx | hx
    · exact .inr (RTree.deadCross_kn c x hx)
    · split at hx
      · simp only [List.mem_singleton] at hx; subst hx; exact .inl rfl
      · simp at hx
  | .readout _ _ _ _, x, hx => by simp [RTree.deadCross] at hx
  | .corner _, x, hx => by simp [RTree.deadCross] at hx

theorem RForest.deadCross_kn : ∀ (cs : RForest), ∀ x ∈ cs.deadCross, (x.1, x.2.1) ∈ cs.crossingsKN
  | .nil, x, hx => by simp [RForest.deadCross] at hx
  | .cons t rest, x, hx => by
    simp only [RForest.deadCross, List.mem_append] at hx
    simp only [RForest.crossingsKN, List.mem_append]
    rcases hx with hx | hx
    · exact .inl (RTree.deadCross_kn t x hx)
    · exact .inr (RForest.deadCross_kn rest x hx)
end

mutual
theorem RTree.substCorner_kn (k : ℕ) (s : RTree) : ∀ (t : RTree), ∀ c ∈ (RTree.sbSubstCorner k s t).crossingsKN,
    c ∈ t.crossingsKN ∨ c ∈ s.crossingsKN
  | .equality cs, c, hc => RForest.substCorner_kn k s cs c hc
  | .crossing key p inv u, c, hc => by
    simp only [RTree.sbSubstCorner, RTree.crossingsKN, List.mem_cons] at hc ⊢
    rcases hc with hc | hc
    · exact .inl (.inl hc)
    · rcases RTree.substCorner_kn k s u c hc with h | h
      · exact .inl (.inr h)
      · exact .inr h
  | .readout _ _ _ _, c, hc => by simp [RTree.sbSubstCorner, RTree.crossingsKN] at hc
  | .corner c', c, hc => by
    simp only [RTree.sbSubstCorner] at hc
    split at hc
    · exact .inr hc
    · simp [RTree.crossingsKN] at hc

theorem RForest.substCorner_kn (k : ℕ) (s : RTree) : ∀ (cs : RForest), ∀ c ∈ (RForest.sbSubstCorner k s cs).crossingsKN,
    c ∈ cs.crossingsKN ∨ c ∈ s.crossingsKN
  | .nil, c, hc => by simp [RForest.sbSubstCorner, RForest.crossingsKN] at hc
  | .cons t rest, c, hc => by
    simp only [RForest.sbSubstCorner, RForest.crossingsKN, List.mem_append] at hc ⊢
    rcases hc with hc | hc
    · rcases RTree.substCorner_kn k s t c hc with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · rcases RForest.substCorner_kn k s rest c hc with h | h
      · exact .inl (.inr h)
      · exact .inr h
end

theorem RForest.crossingsKN_ofListS_sb : ∀ ts : List RTree,
    (RForest.ofListS ts).crossingsKN = ts.flatMap RTree.crossingsKN
  | [] => rfl
  | t :: ts => by
    simp only [RForest.ofListS, RForest.crossingsKN, List.flatMap_cons, RForest.crossingsKN_ofListS_sb ts]

theorem xgR_kn {key : ℕ} {p : Option ℕ} {fs : List (Bool × RTree)} {c : ℕ × ℕ}
    (hc : c ∈ (xgR key p fs).crossingsKN) : (∃ P, p = some P ∧ c = (key, P)) ∨ ∃ f ∈ fs, c ∈ f.2.crossingsKN := by
  have hf : ∀ c ∈ (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd)).crossingsKN,
      ∃ f ∈ fs, c ∈ f.2.crossingsKN := by
    intro c hc
    rw [RForest.crossingsKN_ofListS_sb] at hc
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
    exact ⟨f, (List.mem_filter.mp hf).1, hct⟩
  cases p with
  | none => exact .inr (hf c (by simpa [xgR, RTree.crossingsKN] using hc))
  | some P =>
    simp only [xgR, RTree.crossingsKN, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact .inl ⟨P, rfl, rfl⟩
    · exact .inr (hf c hc)

theorem ygR_kn : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)), ∀ c ∈ (ygR fs keys nodes).crossingsKN,
    c ∈ (sbStretchCross fs keys nodes).flatMap (fun e => e.2.crossingsKN) ∨ ∃ f ∈ fs, c ∈ f.2.crossingsKN
  | [], _, _, c, hc => by simp [ygR, RTree.crossingsKN, RForest.crossingsKN] at hc
  | f :: fs, keys, nodes, c, hc => by
    by_cases h : f.1 = true
    · have e : ygR (f :: fs) keys nodes = .equality (.cons f.2 (.cons (ygR fs keys nodes) .nil)) := by simp [ygR, h]
      have e' : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys nodes := by simp [sbStretchCross, h]
      rw [e] at hc; rw [e']
      simp only [RTree.crossingsKN, RForest.crossingsKN, List.append_nil, List.mem_append] at hc
      rcases hc with hc | hc
      · exact .inr ⟨f, List.mem_cons_self, hc⟩
      · rcases ygR_kn fs keys nodes c hc with h' | ⟨g, hg, h'⟩
        · exact .inl h'
        · exact .inr ⟨g, List.mem_cons_of_mem _ hg, h'⟩
    · have hf : f.1 = false := by simpa using h
      cases hn : nodes.headD none with
      | none =>
        have e : ygR (f :: fs) keys nodes = ygR fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [ygR, hf, hn]
        have e' : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e] at hc; rw [e']
        rcases ygR_kn fs keys.tail nodes.tail c hc with h' | ⟨g, hg, h'⟩
        · exact .inl h'
        · exact .inr ⟨g, List.mem_cons_of_mem _ hg, h'⟩
      | some p =>
        have e : ygR (f :: fs) keys nodes = .crossing (keys.headD 0) p true (ygR fs keys.tail nodes.tail) := by
          rw [List.headD_eq_head?_getD] at hn; simp [ygR, hf, hn]
        have e' : sbStretchCross (f :: fs) keys nodes =
            (0, .crossing (keys.headD 0) p true (.equality .nil)) :: sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e] at hc; rw [e']
        simp only [RTree.crossingsKN, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact .inl (List.mem_flatMap.mpr ⟨_, List.mem_cons_self, by simp [RTree.crossingsKN, RForest.crossingsKN]⟩)
        · rcases ygR_kn fs keys.tail nodes.tail c hc with h' | ⟨g, hg, h'⟩
          · obtain ⟨e₀, he₀, hc₀⟩ := List.mem_flatMap.mp h'
            exact .inl (List.mem_flatMap.mpr ⟨e₀, List.mem_cons_of_mem _ he₀, hc₀⟩)
          · exact .inr ⟨g, List.mem_cons_of_mem _ hg, h'⟩

theorem sbStretchCross_nodes : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    ∀ e ∈ sbStretchCross fs keys nodes, ∃ κ p, some p ∈ nodes ∧ e = (0, .crossing κ p true (.equality .nil))
  | [], _, _, e, he => by simp [sbStretchCross] at he
  | f :: fs, keys, nodes, e, he => by
    by_cases h : f.1 = true
    · have e' : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys nodes := by simp [sbStretchCross, h]
      rw [e'] at he; exact sbStretchCross_nodes fs keys nodes e he
    · have hf : f.1 = false := by simpa using h
      have tail : ∀ p, some p ∈ nodes.tail → some p ∈ nodes := fun p hp => List.mem_of_mem_tail hp
      cases hn : nodes.headD none with
      | none =>
        have e' : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e'] at he
        obtain ⟨κ, p, hp, rfl⟩ := sbStretchCross_nodes fs keys.tail nodes.tail e he
        exact ⟨κ, p, tail p hp, rfl⟩
      | some p =>
        have e' : sbStretchCross (f :: fs) keys nodes =
            (0, .crossing (keys.headD 0) p true (.equality .nil)) :: sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e'] at he
        rcases List.mem_cons.mp he with rfl | he
        · refine ⟨_, p, ?_, rfl⟩
          cases nodes with
          | nil => simp at hn
          | cons a l => simp at hn; simp [hn]
        · obtain ⟨κ, q, hq, rfl⟩ := sbStretchCross_nodes fs keys.tail nodes.tail e he
          exact ⟨κ, q, tail q hq, rfl⟩

theorem mem_stretches_lookup_sb (r : Record) (e : ℕ) :
    ∀ f ∈ (r.stretches.lookup e).getD [], f.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
  intro f hf
  cases h : r.stretches.lookup e with
  | none => simp [h] at hf
  | some l =>
    rw [h] at hf
    have hm := mem_of_lookup' h
    simp only [Option.getD_some] at hf
    exact List.mem_flatMap.mpr ⟨(e, l), hm, List.mem_map.mpr ⟨f, hf, rfl⟩⟩

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem sbPreMerge_trees (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen) :
    (r.sbPreMerge d ops).trees = (r.sbRrTrees d ++ r.sbNewCross d).map Prod.snd ++
      r.stretches.flatMap fun s => s.2.map Prod.snd := rfl

/-- **The removed crossings are crossings of the record before the juxtaposition.** -/
theorem sb_stub_cross {r : Record} {d : ℕ} (h : SBShape r d) (ops : KitFormOps K Kt letters bank Gen) :
    ∀ x ∈ NormStep.stubs (r.sbParts d).steps, (x.1, x.2.1) ∈ Record.crossingItems (r.sbPreMerge d ops) := by
  have inT : ∀ t, t ∈ (r.sbPreMerge d ops).trees → ∀ c ∈ t.crossingsKN, c ∈ Record.crossingItems (r.sbPreMerge d ops) :=
    fun t ht c hc => List.mem_flatMap.mpr ⟨t, ht, hc⟩
  have vT : ∀ v ∈ r.sbRrTrees d ++ r.sbNewCross d, v.2 ∈ (r.sbPreMerge d ops).trees := fun v hv => by
    rw [sbPreMerge_trees]; exact List.mem_append_left _ (List.mem_map_of_mem hv)
  have sT : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.2 ∈ (r.sbPreMerge d ops).trees := fun f hf => by
    rw [sbPreMerge_trees]; refine List.mem_append_right _ ?_
    rcases List.mem_append.mp hf with hf | hf
    · exact mem_stretches_lookup_sb r _ f hf
    · exact mem_stretches_lookup_sb r _ f hf
  have hlen : (r.sbParts d).ix < (r.sbRrTrees d).length := by rw [sbRrTrees_length]; exact h.ix_lt
  have hlen' : (r.sbParts d).iy < (r.sbRrTrees d).length := by rw [sbRrTrees_length]; exact h.iy_lt
  have hvx : (r.sbParts d).vx.1 ∈ r.sbRrTrees d := by
    rw [← sbRrTrees_getD_x h, List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen
  have hvy : (r.sbParts d).vy.1 ∈ r.sbRrTrees d := by
    rw [← sbRrTrees_getD_y h, List.getD_eq_getElem _ _ hlen']; exact List.getElem_mem hlen'
  have newC : ∀ c ∈ (r.sbNewCross d).flatMap (fun e => e.2.crossingsKN),
      c ∈ Record.crossingItems (r.sbPreMerge d ops) := fun c hc => by
    obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp hc
    exact inT _ (vT e (List.mem_append_right _ he)) c hce
  have hx : ∀ c ∈ (r.sbParts d).xg.crossingsKN, c ∈ Record.crossingItems (r.sbPreMerge d ops) := by
    intro c hc
    have hxg : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
    rw [hxg] at hc
    rcases xgR_kn hc with ⟨P, hP, rfl⟩ | ⟨f, hf, hcf⟩
    · refine newC _ (List.mem_flatMap.mpr ⟨(0, RTree.crossing (2 * r.sbKeyBound) P true (.equality .nil)), ?_, ?_⟩)
      · unfold sbNewCross; rw [hP]; simp
      · simp [RTree.crossingsKN]
    · exact inT _ (sT f hf) c hcf
  have hy : ∀ c ∈ (r.sbParts d).yg.crossingsKN, c ∈ Record.crossingItems (r.sbPreMerge d ops) := by
    intro c hc
    have hyg : (r.sbParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I) (r.sbLeftKeys d) (r.sbParts d).sL.1 := rfl
    rw [hyg] at hc
    rcases ygR_kn _ _ _ c hc with hc' | ⟨f, hf, hcf⟩
    · obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp hc'
      refine newC c (List.mem_flatMap.mpr ⟨e, ?_, hce⟩)
      unfold sbNewCross; exact List.mem_append_right _ he
    · exact inT _ (sT f hf) c hcf
  intro x hx'
  rw [sb_stubs_dead] at hx'
  rcases List.mem_append.mp hx' with hx' | hx'
  · rcases RTree.substCorner_kn _ _ _ _ (RTree.deadCross_kn _ x hx') with hc | hc
    · exact inT _ (vT _ (List.mem_append_left _ hvx)) _ hc
    · exact hx _ hc
  · rcases RTree.substCorner_kn _ _ _ _ (RTree.deadCross_kn _ x hx') with hc | hc
    · exact inT _ (vT _ (List.mem_append_left _ hvy)) _ hc
    · exact hy _ hc

/-- **The crossings and readout leaves of the record before the juxtaposition lie on the program of the move.** -/
theorem sbPreMerge_nodes_lt {r : Record} (hI : RunInv K r) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen) :
    ∀ κ p, ((κ, p) ∈ Record.crossingItems (r.sbPreMerge d ops) ∨
      ∃ d', (κ, p, d') ∈ Record.readoutItems (r.sbPreMerge d ops)) → p < (r.sb d).program.length := by
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  have hrl : r.program.length ≤ (r.sb d).program.length := by rw [hmore, List.length_append]; omega
  have below : ∀ t ∈ (r.sbPreMerge d ops).trees, t.NodesBelow (r.sb d).program.length := by
    intro t ht
    rw [sbPreMerge_trees] at ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      rcases List.mem_append.mp hv with hv | hv
      · unfold sbRrTrees at hv
        rcases List.mem_or_eq_of_mem_set hv with hv | rfl
        · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
          · exact RTree.nodesBelow_le hrl _ (hI.treesBelow _ (List.mem_append_left _ (List.mem_map_of_mem hv)))
          · rw [Record.sbParts_vx]
            exact RTree.nodesBelow_le hrl _ (rerootAt_fine _ _ _ (Record.fine_vertex hI _)).1
        · rw [Record.sbParts_vy]
          exact RTree.nodesBelow_le hrl _ (rerootAt_fine _ _ _ (Record.fine_vertex hI _)).1
      · unfold sbNewCross at hv
        rcases List.mem_append.mp hv with hv | hv
        · cases hs : (r.sbParts d).sI.1 with
          | none => rw [hs] at hv; simp at hv
          | some P =>
            rw [hs] at hv
            simp only [List.mem_singleton] at hv
            subst hv
            exact ⟨Record.sb_pI_lt hI d P hs, trivial⟩
        · obtain ⟨κ, P, hP, rfl⟩ := sbStretchCross_nodes _ _ _ v hv
          obtain ⟨-, -, hL⟩ := Record.sb_sL_spec hI d
          obtain ⟨-, -, -, ⟨m₁, e₁⟩⟩ := Record.sb_sLL_spec hI d
          obtain ⟨m₂, e₂⟩ := Record.sb_program_grow_sLL hI d
          have := hL P hP
          refine ⟨?_, trivial⟩
          rw [e₂, e₁]; simp; omega
    · exact RTree.nodesBelow_le hrl _ (hI.treesBelow _ (List.mem_append_right _ ht))
  rintro κ p (hc | ⟨d', hc⟩)
  · obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    exact RTree.crossKN_below t (below t ht) _ hct
  · obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    exact RTree.readKND_below t (below t ht) _ hct

end Record

section Merge

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

set_option hygiene false in
local notation "XS" => Record.sbPreMerge r d ops

/-- **The merge of the shaded bigon keeps the runs of the diagram**, the facts of the merged reading discharged at the
shaded bigon (see the head of the file). -/
theorem Record.sbMerge_plusRunInvW' (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)
    (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) (h : SBShape r d) (htr : Cat.TransColour)
    (hWL : Cat.WordsListed (XS).program) (hOW : Cat.OldWords (XS).program)
    (hwt : (XS).WellTyped K) (hcov : (XS).Covered Cat K) (hF : Cat.FlatCat) (hB : Backward (XS).program)
    (hlen : (r.sbRrE d ops).faces.length = r.faces.length)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    {tB tD : List Item} (htB : Record.FaceTrack K (XS) (r.sbI₂ d) (r.sbRead₂ d) tB)
    (htD : Record.FaceTrack K (XS) (r.sbI₁ d) (r.sbRead₁ d) tD)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems (XS) → (κ, p') ∈ Record.crossingItems (XS) → p = p')
    (hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems (XS) → ∃ v, (Record.crossingInvs (XS)).lookup κ = some v)
    (hcrl : ∀ κ p, (κ, p) ∈ Record.crossingItems (XS) → p < (XS).program.length)
    (hdisj : ∀ κ p p' d', (κ, p) ∈ Record.crossingItems (XS) → (κ, p', d') ∈ Record.readoutItems (XS) → False)
    (hinvs : ∀ e ∈ NormStep.stubs (r.sbParts d).steps, (Record.crossingInvs (XS)).lookup e.1 = some e.2.2)
    (hnd : ((r.sbRead₂ d ++ r.sbRead₁ d).map RItem.vacPair).Nodup) (hfc : FaceCover Cat K (XS))
    (keyed : ∀ fx, (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat (XS) fx)[j]? = some (κ, c, k) → j = b + k)
    (tgtCov : ∀ fx, (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → ∀ q < (XS).program.length,
      TgtCover Cat (XS).program (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx))
        (if fx = r.sbI₂ d then Cat.ports (XS).program tB else Cat.ports (XS).program tD)
        (Cat.flatAddr (XS).program q))
    {R : Record} {mF : ℕ} {φ : ℕ → ℕ} (hRp : R.program = (XS).program) (hRe : R.exprs = (XS).exprs)
    (hmF : mF < R.faces.length) (hRc : Record.faceContent R mF = (r.sbPipe d ops).contentOf 0)
    (hRread : Record.faceReading (R.faces.getD mF ([], [], 0)) =
      stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbMergedRot d))
    (kept : ∀ κ, κ ∉ (NormStep.stubs (r.sbParts d).steps).map Prod.fst → Record.SideAgree (XS) R κ)
    (face_lt : ∀ f < R.faces.length, φ f < (XS).faces.length) (face_mF : φ mF = r.sbI₂ d)
    (face_inj : ∀ f < R.faces.length, ∀ f' < R.faces.length, φ f = φ f' → f = f')
    (face_ne : ∀ f < R.faces.length, φ f ≠ r.sbI₁ d)
    (face_onto : ∀ g < (XS).faces.length, g ≠ r.sbI₁ d → ∃ f < R.faces.length, φ f = g)
    (tag : ∀ f < R.faces.length, f ≠ mF → Record.nodeTagged Cat K R (Record.faceContent R f) =
      Record.nodeTagged Cat K (XS) (Record.faceContent (XS) (φ f)))
    (slots : ∀ f < R.faces.length, f ≠ mF → Record.readingSlots Cat R f = Record.readingSlots Cat (XS) (φ f))
    (goneNew : ∀ κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst,
      (∀ p, (κ, p) ∉ Record.crossingItems R) ∧ ∀ p d', (κ, p, d') ∉ Record.readoutItems R)
    (goneRead : ∀ κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst, ∀ p d', (κ, p, d') ∉ Record.readoutItems (XS))
    (goneFace : ∀ f < (XS).faces.length, ∀ j κ c k : ℕ, κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst →
      (Record.readingSlots Cat (XS) f)[j]? = some (κ, c, k) → f = r.sbI₂ d ∨ f = r.sbI₁ d)
    (hcodes : ∀ fx fx', (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → (fx' = r.sbI₂ d ∨ fx' = r.sbI₁ d) →
      ∀ e ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx')), e.2.1 = e'.2.1 → fx = fx' ∧ e = e')
    (legs : ∀ f < (XS).faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) f)),
      Record.markerLeaf Cat R e = Record.markerLeaf Cat (XS) e ∧
      Record.markerAux Cat K R e = Record.markerAux Cat K (XS) e ∧
      Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K (XS) (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2)
    (shared : ∀ q, (∃ c o, (XS).program.getD q .empty = .letter c o) → (∃ p x, Record.WOcc Cat K R q p x) →
      (Record.SharedLeaf K R q ↔ Record.SharedLeaf K (XS) q))
    (habs : ∀ q, (r.sbPipe₆ d ops).program.length ≤ q → q < (XS).program.length → ∀ f < (XS).faces.length, ∀ X,
      ¬ OccAt (Cat.plusProgram (XS).program) (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) f))
        (Cat.flatAddr (XS).program q) X)
    (hW : ∀ q, (r.sbPipe₆ d ops).program.length ≤ q → q < (XS).program.length →
      ∀ w ∈ Cat.ports (XS).program tB ++ Cat.ports (XS).program tD,
        portOccs (Cat.plusProgram (XS).program) (Cat.flatAddr (XS).program q) w = [])
    (hr : PlusRunInvW Cat K (XS)) : PlusRunInvW Cat K R := by
  have hrot := Record.sbMergedRot_eq hI d h hFS
  have hits := Record.sbReading₀_node_lt hI d hFS
  have hkeys := Record.sb_stub_keys_nodup hI d h
  have hn₀ := Record.sbPreMerge_nodes_lt hI d ops
  refine Record.sbMerge_plusRunInvW r d ops hI hfs hFS htr hWL hOW hwt hcov hF hB hlen
    (fun a ha => hits a (by rw [← hrot]; unfold Record.sbMergedRot; exact List.mem_append_right _ ha)) hits
    (by rw [hrot]; exact sbMergeCloses_of_blocks _ _ _ hkeys (Record.sb_stub_cross h ops) hblk)
    (by rw [hrot]; exact List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl⟩)
    htB htD hcu hinv hcrl hdisj hkeys hinvs hnd hfc keyed tgtCov hRp hRe hmF hRc hRread kept face_lt face_mF face_inj
    face_ne face_onto tag slots goneNew goneRead goneFace hcodes legs shared habs hW ?_ hr
  rintro κ p hκ
  by_cases hs : κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst
  · exfalso
    obtain ⟨g₁, g₂⟩ := goneNew κ hs
    rcases hκ with hκ | ⟨d', hκ⟩
    · exact g₁ p hκ
    · exact g₂ p d' hκ
  · have hk := kept κ hs
    refine hn₀ κ p ?_
    rcases hκ with hκ | ⟨d', hκ⟩
    · exact .inl ((hk.cross p).mp hκ)
    · exact .inr ⟨d', (hk.read p d').mp hκ⟩

end Merge

end SymPlGH.Paper.Section14Record
