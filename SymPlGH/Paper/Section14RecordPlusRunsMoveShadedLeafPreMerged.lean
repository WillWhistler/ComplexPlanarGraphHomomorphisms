module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreStubs
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsFace

/-!
# The merged face of the shaded doubled leaf before the normal forms (proof of Lemma 14.23)

Away from the final digon, the first entry of the merged face before the normal forms, re-keyed, is a kept stretch,
tree by tree, then a run of the hub's tree with its graft to the end of its contour (`sl_graft_entry`); the other
entries are entries of `W` at darts other than `R d`, `L d` and the dart after `L d` (`sl_mid_entry`). So every entry
of the merged face is a concatenation of runs of the contour of the trees before the normal forms
(`Record.sl_ments₀_pieces`), and an item of it with the key of a crossing removed by the normal forms has the key of a
removed crossing of the hub: the middle entries read no removed crossing, the stretch is left alone, and the run of
the hub's tree has keys apart from the keys of the leaf's tree (`Record.sl_ments₀_stubs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Stretch

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **The hanging trees on a kept edge are runs of the trees before the normal forms of the shaded doubled leaf**,
tree by tree: they have no corner leaves. -/
theorem Record.sl_stretch_pieces (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    {d k : ℕ} (hk : ubKeep r.graph d k = true) :
    ∃ ps : List (List RItem), r.stretchItems k = ps.flatten ∧
      ∀ g ∈ ps, g ∈ contourRuns (treesState (r.slPreTrees d) (r.sbS₀ d)).cits := by
  have hfree : ∀ g ∈ (r.stretches.lookup k).getD [], g.2.corners = 0 := by
    intro g hg
    cases hl : r.stretches.lookup k with
    | none => rw [hl] at hg; simp at hg
    | some l =>
      have hlt : k < r.graph.count := hI.stretchesKeyed.2 _ (mem_of_lookup' hl)
      set y := e.symm ⟨k, hlt⟩ with hy
      have hey : (e y).val = k := by simp [hy]
      rw [← hey] at hg
      obtain ⟨-, ⟨-, -, -, -, -, -, hFr, -⟩, -⟩ := hd
      obtain ⟨f', hf', hR'⟩ := exists_forall₂_left_of_mem (hFr y) g hg
      have h0 := (hu.fringe_ok y f' hf').1
      rw [RTree.corners_eq_length, ← RTree.leaves_toCTree r.program nm, ← hR'.2.1.leaves, h0]
      rfl
  refine ⟨((r.stretches.lookup k).getD []).map (fun t => t.2.ritems), by unfold Record.stretchItems; rfl,
    fun g hg => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
  have hc : t.2.citems = t.2.ritems.map Sum.inl :=
    RTree.citems_of_cornerless (RTree.cornerNames_nil_of_corners (hfree t ht))
  refine Record.runs_treesState_of_mem _ (Record.stretch_mem_sbTreesWith (r.slTx d) (r.slTy d) hk ht) ?_
  rw [hc, contourRuns_map_inl]
  exact List.mem_singleton_self _

end Stretch

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {x : Input D} {r : Record} {d : ℕ}

/-- **The entries of the merged face before the normal forms of the shaded doubled leaf are concatenations of runs of
the contour of the trees before the normal forms**, at a record of the run where the move applies outside the final
digon. -/
theorem Record.sl_ments₀_pieces (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hf : r.graph.slFinal d = false) :
    ∀ its ∈ r.slMents₀ d, ∃ pieces : List (List RItem), its = pieces.flatten ∧
      ∀ g ∈ pieces, g ∈ contourRuns (treesState (r.slPreTrees d) (r.sbS₀ d)).cits := by
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, hon, -, -⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  have hs := hrun.stageInv hon
  have hS := slShape_of_denotes hde hu hrun hA
  have hFS := slFaceShape_of_denotes hde hu hrun hA hf
  intro its hits
  unfold Record.slMents₀ at hits
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hits
  rcases List.mem_cons.mp hl with rfl | hmid
  · obtain ⟨S₁, Le, CA, c₁, heq, ⟨w, hw, hyk⟩, hcit, hLE, -, -, -, -, -, -, -⟩ :=
      sl_graft_entry hde hu hrun hs hA hf
    obtain ⟨ps, hps, hpr⟩ := Record.sl_stretch_pieces hde hu hrun hyk
    have hD : Delim c₁ none (Le.map (r.slRR d) ++ (r.slGh d).ritems ++ (r.slSegR d).map (r.slRR d))
        (Record.slHubPre r d).citems := ⟨CA, [], by rw [hcit]; simp, hLE, rfl⟩
    have hmem : Record.slHubPre r d ∈ r.slPreTrees d := by
      unfold Record.slHubPre
      split
      · exact Record.x_mem_sbTreesWith hS _ _
      · exact Record.y_mem_sbTreesWith hS _ _
    refine ⟨ps ++ [Le.map (r.slRR d) ++ (r.slGh d).ritems ++ (r.slSegR d).map (r.slRR d)], ?_, fun g hg => ?_⟩
    · rw [heq, hw, hps]; simp
    · rcases List.mem_append.mp hg with hg | hg
      · exact hpr g hg
      · rw [List.mem_singleton.mp hg]
        exact Record.runs_treesState_of_mem _ hmem hD.mem_runs
  · obtain ⟨k, hk, hkl, hW₀⟩ := sl_mid_entry hde hu hrun hFS hmid
    obtain ⟨ps, hps, hpr⟩ := sl_other_entry_runs hde hu hrun hs hA hf hFS.W_lt hk hW₀
    rw [hkl] at hps
    exact ⟨ps, hps, hpr⟩

/-- **An item of the merged face before the normal forms of the shaded doubled leaf with the key of a crossing removed
by the normal forms has the key of a removed crossing of the hub**, at a record of the run where the move applies
outside the final digon. -/
theorem Record.sl_ments₀_stubs (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hf : r.graph.slFinal d = false) :
    ∀ its ∈ r.slMents₀ d, ∀ it ∈ its, it.key ∈ (NormStep.stubs (r.slParts d).steps).map Prod.fst →
      it.key ∈ (r.slStubsH d).map Prod.fst := by
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, hon, -, -⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  have hs := hrun.stageInv hon
  have hS := slShape_of_denotes hde hu hrun hA
  have hFS := slFaceShape_of_denotes hde hu hrun hA hf
  intro its hits it hit hkey
  unfold Record.slMents₀ at hits
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hits
  rcases List.mem_cons.mp hl with rfl | hmid
  · obtain ⟨S₁, Le, CA, c₁, heq, ⟨w, hw, hyk⟩, hcit, -, -, -, -, -, -, -, -⟩ :=
      sl_graft_entry hde hu hrun hs hA hf
    rw [heq] at hit
    rcases List.mem_append.mp hit with hit | hit
    · rw [hw] at hit
      exact absurd hkey (Record.sl_stretch_untouched hrun hS hyk it hit).2.2
    · have hhub : it.key ∈ (Record.slHubPre r d).keys :=
        RTree.citems_key _ it (by rw [hcit]; exact List.mem_append_right _ (List.mem_map_of_mem hit))
      have hleaf : it.key ∉ (r.slTu₀ d).keys := by
        intro hm
        cases hsd : r.graph.slSide d
        · rw [Record.slTu₀_side_false r d hsd] at hm
          have hh : Record.slHubPre r d = r.slTy d := by unfold Record.slHubPre; rw [hsd]; rfl
          rw [hh] at hhub
          exact Record.sl_XY_disj hrun hS hm hhub
        · rw [Record.slTu₀_side_true r d hsd] at hm
          have hh : Record.slHubPre r d = r.slTx d := by unfold Record.slHubPre; rw [hsd]; rfl
          rw [hh] at hhub
          exact Record.sl_XY_disj hrun hS hhub hm
      obtain ⟨y, hy, hyk'⟩ := List.mem_map.mp hkey
      refine List.mem_map.mpr ⟨y, ?_, hyk'⟩
      unfold Record.slStubsH
      exact List.mem_filter.mpr ⟨hy, by simp only [decide_eq_true_eq]; rw [hyk']; exact hleaf⟩
  · obtain ⟨k, hk, hkl, hW₀⟩ := sl_mid_entry hde hu hrun hFS hmid
    have h0 := sl_other_entry_stubFree hde hu hrun hs hA hf hFS.W_lt hk hW₀
    rw [hkl] at h0
    exact absurd hkey (h0 it hit)

end SymPlGH.Paper.Section14Record
