module

public import SymPlGH.Paper.Section14RecordNodesShadedBigon

/-!
# The shaded bigon writes every node for consecutive items: the records (Lemma 14.39 (b))

The records between the record before the shaded bigon and the record after it, where the nodes of the move are
consecutive: the record before the juxtaposition (`Record.sbPreMerge`) and the record after the merge
(`Record.sbPostMerge`). Each keeps the runs of the diagram and is reached from the record before the move by a step
of the wiring record, since the head, the left side and the merge of the row send the old occurrences back
(`Record.sbF_nodesConsecutive_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.TwoSorted

variable {Pd : PlusData}

set_option maxHeartbeats 1000000 in
/-- **The shaded bigon writes every node for consecutive items** (Lemma 14.39 (b)), given the nodes of the normal
forms: the strings in the rounds before the move and in the record before the juxtaposition, the normal forms in the
record after the merge, the duals of the pipeline in the rounds before the move and before the juxtaposition. -/
theorem Record.sbF_nodesConsecutive_of {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit}
    {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ)
    (hf : SbFacts Kt K letters decs PM r nm st) (hA : Applies r .shadedBigon d)
    (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hRF : RunInv K (r.sbF d ops)) (hcovF : Record.Covered Cat K (r.sbF d ops)) (hP : PlusInv Cat K r)
    (hFC : FaceCover Cat K r)
    (hnorm : NodesFrom (r.sbF d ops).program (r.sbParts d).sLL.2.length (r.sbParts d).sLL.2.length
      (r.sb d).program.length (r.sbPostMerge d ops).ItemsConsecutive) :
    Record.NodesConsecutive Cat K r (r.sbF d ops) := by
  obtain ⟨e, ds, c, e₀, h⟩ := sbAt_of_sbFacts hf hA
  have hI := h.run
  have hsh := h.shape
  have hFS := h.faceShape
  have hfs := h.forms
  have hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d := ⟨h.R₁, h.R₂⟩
  -- the head
  obtain ⟨hHead, F⟩ := Record.sbHead_links ops hI hsh hfs hFS hCat hNew hK htr hRF hcovF hP hFC
  have O₁ := Record.sbHead_oldOccs ops hI hsh hfs hFS hCat hNew hK htr hRF hcovF hP hFC
  have W₁ : PlusRunInvW Cat K (r.sbRrE d ops) :=
    plusRunInvW_of_links (rs := [r.sbR d ops, r.sbRr d ops, r.sbRrE d ops]) hP.runs hHead
  -- the left side
  obtain ⟨rs₁, ta₁, x₀, hch₁, O₂, st₀⟩ :=
    Record.sbLeft_start_occs ops hI hsh hR hfs hFS hCat hNew hK hF hRF hcovF hP hWL hOW F
  have W₂ := plusRunInvW_of_links W₁ hch₁
  obtain ⟨rs₂, hch₂, O₃, stL⟩ := Record.LeftState.run_occs ops hI hsh hR hfs hFS hF hK hRF (hWL _) (hOW _)
    _ _ _ _ _ _ _ _ _ st₀
  have key : leftKeysAt (2 * r.sbKeyBound + 1 + 0) (leftNodes (r.sbParts d).sI.2 (r.sbJI d)).1.length =
      r.sbLeftKeys d := by
    simp [leftKeysAt, Record.sbLeftKeys]; rfl
  rw [key, List.nil_append, List.nil_append] at stL
  obtain ⟨rs₃, -, -, O₄, -, -⟩ := Record.LeftState.finish_occs ops hI hsh hR hfs hFS (hWL _) (hOW _) stL
  have Opre : Record.OldOccs Cat K r.program.length r (r.sbPreMerge d ops) :=
    O₁.trans ((O₂ W₁).trans ((O₃ W₂).trans O₄))
  -- the merge
  obtain ⟨rs, hch, hl, -, -⟩ :=
    Record.sbPreMerge_runs ops hI hsh hR hfs hFS hCat hNew hK htr hF hRF hcovF hP hFC hWL hOW
  have hpre := plusRunInvW_of_links hP.runs hch
  rw [hl] at hpre
  obtain ⟨tB, tD, htB, htD, hcu, hcrl, hfc, hkX⟩ :=
    Record.sbPreMerge_facts ops hI hsh hR hfs hFS hCat hNew hK htr hF hRF hcovF hP hFC hWL hOW
  have hlen : (r.sbRrE d ops).faces.length = r.faces.length := by
    rw [Record.sbRrE_faces, List.length_map]
  have hwt : (r.sbPreMerge d ops).WellTyped K :=
    wellTyped_congr_wlp (r := r.sbRrE d ops) rfl rfl (Record.sbRrE_wellTyped ops hRF.typed)
  have hblk := h.blocks
  have hNsb : r.program.length ≤ (r.sb d).program.length := by
    obtain ⟨⟨m, hm⟩, -⟩ := Record.sb_extends hI d
    rw [hm]; simp
  have O₅ := Record.sbMerge_oldOccs_post r d ops hI hfs hFS hsh hCat hNew hK hP.covered htr (hWL _) (hOW _)
    hwt hcovF hF hRF.backward hlen hblk htB htD hcu hcrl hfc hkX hNsb hpre
  have hpost := Record.sbMerge_plusRunInvW_post r d ops hI hfs hFS hsh hCat hNew hK hP.covered htr (hWL _)
    (hOW _) hwt hcovF hF hRF.backward hlen hblk htB htD hcu hcrl hfc hkX hpre
  -- the programs
  obtain ⟨more, hmore⟩ := (Record.sb_extends_sbF (Cat := Cat) ops hI hfs hFS).program
  have hprefix : r.program <+: (r.sbF d ops).program := ⟨more, hmore.symm⟩
  obtain ⟨c₁, hc₁, -⟩ := sbF_program r d ops
  have hsbF : (r.sb d).program <+: (r.sbF d ops).program := ⟨c₁, hc₁.symm⟩
  obtain ⟨m₂, hm₂⟩ := sb_program_grow_sLL hI d
  have hsLL : (r.sbParts d).sLL.2 <+: (r.sbF d ops).program :=
    List.IsPrefix.trans ⟨m₂, hm₂.symm⟩ hsbF
  have hsLLlen : r.program.length ≤ (r.sbParts d).sLL.2.length := by
    obtain ⟨⟨m, hm⟩, -⟩ := Record.sb_sLL_spec hI d
    rw [hm]; simp
  -- the letters of the two records
  have hOLr : Record.OccLetters Cat K r := Record.occLetters_of hI.keysNodup hI.treesBelow
  have hsbl : (r.sb d).program.length ≤ (r.sbF d ops).program.length := hsbF.length_le
  have hOLpre : Record.OccLetters Cat K (r.sbPreMerge d ops) := by
    refine Record.occLetters_of (sbPreMerge_keys_nodup hI hsh ops) fun t ht => ?_
    refine RTree.nodesBelow_le hsbl t ?_
    obtain ⟨more', hmore'⟩ := (Record.sb_extends hI d).program
    have hrl : r.program.length ≤ (r.sb d).program.length := by rw [hmore', List.length_append]; omega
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
        · obtain ⟨κ, P, hP', rfl⟩ := sbStretchCross_nodes _ _ _ v hv
          obtain ⟨-, -, hL⟩ := Record.sb_sL_spec hI d
          obtain ⟨-, -, -, ⟨m₁, e₁⟩⟩ := Record.sb_sLL_spec hI d
          have := hL P hP'
          refine ⟨?_, trivial⟩
          rw [hm₂, e₁]; simp; omega
    · exact RTree.nodesBelow_le hrl _ (hI.treesBelow _ (List.mem_append_right _ ht))
  have W := sbW₀_stepInv hI d ops hsh hCat hNew hK hF hP.covered hRF.backward
  have hwsl : (r.sbS₀ d).1.length ≤ (r.sbF d ops).program.length := hsLL.length_le
  have hOLpost : Record.OccLetters Cat K (r.sbPostMerge d ops) := by
    refine Record.withState_occLetters _ _ _ (W.keysNd.sublist ((List.filter_sublist).map _ |>.append
      (List.Sublist.refl _))) (fun c hc => ?_) (fun c hc => ?_)
    · have := (W.crossLt c (List.mem_filter.mp hc).1).2
      exact lt_of_lt_of_le this hwsl
    · have := (W.readLt c hc).2
      exact lt_of_lt_of_le this hwsl
  -- the rows to the two records
  have hrowPre : Record.RunRow Cat K r (r.sbPreMerge d ops) := Record.RunRow.of_step ⟨hprefix,
    Record.RunSeriesBelow.of_occ hF hI.backward hRF.backward le_rfl hprefix hP.runs hpre hOLr hOLpre Opre⟩
  have hrowPost : Record.RunRow Cat K r (r.sbPostMerge d ops) := Record.RunRow.of_step ⟨hprefix,
    Record.RunSeriesBelow.of_occ hF hI.backward hRF.backward le_rfl hprefix hP.runs hpost hOLr hOLpost
      (Opre.trans O₅)⟩
  -- the nodes
  set Pr : List (ℕ × Bool) → Prop := fun L =>
    ∃ s ∈ r :: ([r.sbPreMerge d ops, r.sbPostMerge d ops] ++ [r.sbF d ops]), s.ItemsConsecutive L with hPr
  have hA₁ : NodesFrom (r.sbF d ops).program r.program.length r.program.length (r.sbParts d).sLL.2.length Pr :=
    (sb_strings_nodes ops hI hsh hFS hR hsLL).1.mono fun L hL => by
      rcases hL with hL | hL
      · exact ⟨r, by simp, hL⟩
      · exact ⟨r.sbPreMerge d ops, by simp, hL⟩
  have hA₂ : NodesFrom (r.sbF d ops).program r.program.length (r.sbParts d).sLL.2.length (r.sb d).program.length
      Pr := (hnorm.of_le hsLLlen).mono fun L hL => ⟨r.sbPostMerge d ops, by simp, hL⟩
  have hA₃ : NodesFrom (r.sbF d ops).program r.program.length (r.sb d).program.length (r.sbF d ops).program.length
      Pr := (sb_pipe_nodes ops hI hsh hFS hR hblk hsLL).mono fun L hL => by
      rcases hL with hL | hL
      · exact ⟨r, by simp, hL⟩
      · exact ⟨r.sbPreMerge d ops, by simp, hL⟩
  have hAll := hA₁.append (hA₂.append hA₃)
  refine ⟨hprefix, [r.sbPreMerge d ops, r.sbPostMerge d ops], fun s hs => ?_, fun q hq hq' hcd => ?_⟩
  swap
  · obtain ⟨L, hU, s, hs, hL⟩ := hAll q hq hq' hcd
    exact .inl ⟨L, hU, .inl ⟨s, hs, .inl hL⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨hpre, hrowPre, List.prefix_refl _⟩
  · exact ⟨hpost, hrowPost, List.prefix_refl _⟩

end SymPlGH.Paper.Section14Record
