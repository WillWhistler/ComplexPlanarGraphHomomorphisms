module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPrePieces
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxKeys
public import SymPlGH.Paper.Section14RecordNormRecStubsKept
public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# The removed crossings are read by no face away from `W` at the shaded doubled leaf (proof of Lemma 14.23)

The crossings that the normal forms of the shaded doubled leaf remove (`NormStep.stubs`) are the dead crossings of the
two trees before them. An item of an entry of a face other than the face `W` across the leaf, re-keyed for the move,
lies in the stretch on the edge of its dart or in the tree of a kept vertex, whose keys the steps do not touch, or in
a run of the hub's tree away from the corner of the graft: its key is a key of the hub's tree, apart from the keys of
the leaf's tree and of the graft, and a dead crossing of the hub's tree with the graft lies at that corner, where the
run does not reach (`sl_other_entry_stubFree`). So no such item has the key of a removed crossing
(`Record.sl_preFaces_stubFree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Entries

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **No item of an entry at a dart other than `R d`, `L d` and the dart after `L d`, re-keyed, has the key of a
crossing removed by the normal forms of the shaded doubled leaf.** -/
theorem sl_other_entry_stubFree (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false)
    {j : ℕ} (hj : j < r.faces.length) {k : ℕ} (hk : k < (r.faces[j]).2.1.length)
    (hW₀ : ∀ hk' : k < (r.faces[j]).1.length, (r.faces[j]).1[k] ≠ r.graph.R d ∧ (r.faces[j]).1[k] ≠ r.graph.L d ∧
      (r.faces[j]).1[k] ≠ r.graph.F (r.graph.L d)) :
    ∀ it ∈ ((r.faces[j]).2.1[k]).map (r.slRR d), it.key ∉ (NormStep.stubs (r.slParts d).steps).map Prod.fst := by
  set f := r.faces[j] with hfdef
  have hf : f ∈ r.faces := List.getElem_mem hj
  have hS := slShape_of_denotes hd hu hI ha
  have hFS := slFaceShape_of_denotes hd hu hI ha hfin
  obtain ⟨hRR, hFc⟩ := sb_RR_of_denotes (K := K) hd
  have hdc : d < r.graph.count := ha.1
  have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hFS.RF, (hRR _ (hFc d hdc)).2]
  have hFF : r.graph.F (r.graph.F d) = d := by
    show r.graph.L (r.graph.R (r.graph.F d)) = d
    rw [hFS.RF]; exact ha.2.1
  obtain ⟨y, hy, hcol, hyd⟩ := leafAt_of_applies hd ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, -, hN, -⟩, -⟩ := hd'
  have eL : ∀ z, (e (st.S.left z)).val = r.graph.L (e z) := hL
  have eR : ∀ z, (e (st.S.right z)).val = r.graph.R (e z) := hR
  set b := r.sbKeyBound
  obtain ⟨ds, R₀, rd, hm⟩ := face_match_of_denotes hd hf
  have hwhite : ∀ w ∈ ds, st.C.faceColour w = false := by
    obtain ⟨L, -, hmem, hwh⟩ := face_white_of_denotes hd hu hf
    obtain ⟨-, j₀, -, hds, -⟩ := hm
    intro w hw
    rw [hds, List.mem_rotate] at hw
    exact hwh w ((hmem w).mpr (mem_face_of_dartsOf e hw))
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hlenD : (dartsOf e f.1).length = f.1.length := by
    have := congrArg List.length (dartsOf_val_norm e f.1 hlt)
    simpa using this
  have hlenE : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hf
  have hkD : k < (dartsOf e f.1).length := by omega
  obtain ⟨u, A, B, hu', hAB, tr, htr, G, hE, hG⟩ := entry_delim hd hu hs hf hm hwhite k hk hkD
  set D := dartsOf e f.1 with hD
  set w := D[k] with hw
  set w' := (D.rotate (D.length - 1))[k]'(by simp; omega) with hw'
  set c := st.S.right w' with hc
  have hcyc := face_dartsOf_cycle hd hu hf
  have hww : SymPlGH.Decision.Even.Open.facePerm st.S w' = w := by
    have := cycle_rotate_pred_sl hcyc k hkD
    rw [hw', this]; exact Equiv.apply_symm_apply _ _
  have hlc : st.S.left c = w := hww
  have hwf : (e w).val ∈ f.1 := mem_face_of_dartsOf e (List.getElem_mem hkD)
  have hew : (e w).val = f.1[k]'(by omega) := by
    have := congrArg (·[k]?) (dartsOf_val_norm e f.1 hlt)
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem hkD, List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  obtain ⟨hw₁, hw₂, hw₃⟩ := hW₀ (by omega)
  have hlc₁ : (e (st.S.left c)).val ≠ r.graph.R d := by rw [hlc, hew]; exact hw₁
  have hlc₂ : (e (st.S.left c)).val ≠ r.graph.L d := by rw [hlc, hew]; exact hw₂
  have hlc₃ : (e (st.S.left c)).val ≠ r.graph.F (r.graph.L d) := by rw [hlc, hew]; exact hw₃
  have hw'mem : w' ∈ ds := by
    obtain ⟨-, j₀, -, hds, -⟩ := hm
    rw [hds, List.mem_rotate]
    exact List.mem_rotate.mp (List.getElem_mem _)
  have hcw : st.black c = false := by rw [hc, OState.black_right]; exact hwhite w' hw'mem
  obtain ⟨hyu, hAl, hA0, hBh, hB0⟩ := sl_corner_avoid hd hu ha hy hcol hyd hu' hAB hcw hlc₁ hlc₂ hlc₃
  have halt := uinv_altDarts hu hu'
  rw [hAB] at halt
  obtain ⟨hAb, hBb⟩ := altDarts_split halt hcw
  have hrb : st.black u.root = true := hu.records.rootBlack (u.root, u.ds) (List.mem_map_of_mem hu')
  have hPb : st.black (st.S.right y) = true := by
    rw [OState.black_right]
    show st.C.faceColour y = true
    exact hcol
  have hcnP : ∀ z, st.black z = true → z ≠ st.S.right y → st.cname z ≠ st.cname (st.S.right y) :=
    fun z hz hne he => hne (hu.cname_inj z _ hz hPb he)
  have hkP : st.cname (st.S.right y) = r.graph.sbCname (r.graph.R d) := by
    rw [hN _ hPb, eR, hyd]; rfl
  have hEf : f.2.1[k] = r.stretchItems (e (st.S.right w)).val ++ G := hE
  -- the stretch: a kept edge, its trees untouched and without corner leaves
  have hx₀ : (e w).val ≠ r.graph.R d ∧ (e w).val ≠ r.graph.L d := ⟨by rw [hew]; exact hw₁, by rw [hew]; exact hw₂⟩
  have hxc : (e w).val < r.graph.count := (e w).isLt
  have h₁ : (e w).val ≠ d := fun e₁ => (hFS.bigon_out f hf).1 (e₁ ▸ hwf)
  have h₂ : (e w).val ≠ r.graph.F d := fun e₁ => (hFS.bigon_out f hf).2 (e₁ ▸ hwf)
  have hinv := (hRR _ hxc).2
  have hyk : ubKeep r.graph d (r.graph.R (e w).val) = true := by
    rw [ubKeep_iff, hFS.RF]
    refine ⟨fun e₁ => hx₀.1 ?_, fun e₁ => hx₀.2 ?_, fun e₁ => h₁ ?_, fun e₁ => h₂ ?_⟩
    · rw [← hinv, e₁]
    · rw [← hinv, e₁, hFS.RF]
    · rw [← hinv, e₁, (hRR d hdc).2]
    · rw [← hinv, e₁, hRL]
  have hSy : (e (st.S.right w)).val = r.graph.R (e w).val := eR w
  have hu₁ := Record.sl_stretch_untouched hI hS hyk
  have hid : (r.stretchItems (r.graph.R (e w).val)).map (r.slRR d) = r.stretchItems (r.graph.R (e w).val) :=
    (List.map_congr_left fun it hit => (hu₁ it hit).1).trans (List.map_id _)
  have hfree : ∀ g ∈ (r.stretches.lookup (e (st.S.right w)).val).getD [], g.2.corners = 0 := by
    intro g hg
    obtain ⟨-, ⟨-, -, -, -, -, -, hFr, -⟩, -⟩ := hd
    obtain ⟨f', hf', hR'⟩ := exists_forall₂_left_of_mem (hFr (st.S.right w)) g hg
    have h0 := (hu.fringe_ok (st.S.right w) f' hf').1
    rw [RTree.corners_eq_length, ← RTree.leaves_toCTree r.program nm, ← hR'.2.1.leaves, h0]
    rfl
  set Ls := (r.stretches.lookup (e (st.S.right w)).val).getD [] with hLs
  have hst : r.stretchItems (e (st.S.right w)).val = (Ls.map fun t => t.2.ritems).flatten := by
    unfold Record.stretchItems; rfl
  -- the run
  have hGst : ∀ a ∈ G, (r.slRR d a).key ∉ (NormStep.stubs (r.slParts d).steps).map Prod.fst := by
    obtain ⟨k₀, hk₀, hk₀e⟩ := List.getElem_of_mem htr
    have hroot : (e u.root).val = r.vertexTrees[k₀].1 := by rw [hk₀e]
    have hidx : ∀ z : Dt, z ∈ u.root :: u.ds ↔ k₀ = r.vertexTrees.findIdx fun v =>
        decide (r.graph.SameCycle r.graph.L v.1 (e z).val) := fun z =>
      (sl_sameCycle_iff hd hu hu' hroot z).symm.trans (sl_findIdx_unique hd hu z k₀ hk₀)
    have hFdart : (e (st.S.left (st.S.right y))).val = r.graph.F d := by rw [eL, eR, hyd]; rfl
    have hmemL : st.S.right y ∈ u.root :: u.ds ↔ st.S.left (st.S.right y) ∈ u.root :: u.ds := by
      have cyc : IsCycleList st.S.left⁻¹ (u.root :: u.ds) :=
        hu.records.vertCycle (u.root, u.ds) (List.mem_map_of_mem hu')
      constructor
      · intro h
        exact uinv_mem_vert_of_sameCycle hu hu' ((Equiv.Perm.sameCycle_inv.mp
          (cyc.sameCycle_of_mem List.mem_cons_self h)).trans ⟨1, by simp⟩)
      · intro h
        exact uinv_mem_vert_of_sameCycle hu hu' ((Equiv.Perm.sameCycle_inv.mp
          (cyc.sameCycle_of_mem List.mem_cons_self h)).trans ⟨-1, by simp⟩)
    have hix : (r.sbParts d).ix = r.vertexTrees.findIdx fun v =>
        decide (r.graph.SameCycle r.graph.L v.1 (r.graph.sbE₁ d)) := rfl
    have hiy : (r.sbParts d).iy = r.vertexTrees.findIdx fun v =>
        decide (r.graph.SameCycle r.graph.L v.1 (r.graph.sbE₂ d)) := rfl
    have hE₁ : r.graph.sbE₁ d = if r.graph.slSide d then r.graph.F d else d := rfl
    have hE₂ : r.graph.sbE₂ d = if r.graph.slSide d then d else r.graph.F d := by
      show r.graph.F (r.graph.sbE₁ d) = _
      rw [hE₁]; split <;> simp [hFF]
    have hGk : ∀ it ∈ G, it.key ∈ tr.keys := fun it hit => RTree.citems_key tr it
      (mem_of_mem_runs (Delim.mem_runs hG) hit)
    have cnt := Record.sl_seg_count hI hS
    by_cases hP : st.S.right y ∈ u.root :: u.ds
    · -- the hub
      have hhubidx : k₀ = if r.graph.slSide d then (r.sbParts d).ix else (r.sbParts d).iy := by
        have := (hidx _).mp (hmemL.mp hP)
        rw [hFdart] at this
        rw [this]
        split <;> rename_i hs₀ <;> simp only [hix, hiy, hE₁, hE₂, hs₀, ↓reduceIte, Bool.false_eq_true]
      have hlive₀ : tr.Live := (hI.normal.1 _ htr).live
      have hnd₀ : tr.keys.Nodup := Record.sb_tree_keys_nodup hI
        (List.mem_append_left _ (List.mem_map_of_mem htr))
      have hcn₀ : tr.cornerNames.Nodup := vertex_cornerNames_nodup_sl hd hu htr
      have hendL : ∀ x, A.getLast?.map st.cname = some x → x ≠ st.cname (st.S.right y) := by
        intro x hx
        rcases hAb with rfl | ⟨A₀, a, rfl, hab⟩
        · simp at hx
        · simp only [List.getLast?_concat, Option.map_some, Option.some.injEq] at hx
          rw [← hx]
          exact hcnP a hab (hAl a (by simp))
      have hendR : ∀ x, B.head?.map st.cname = some x → x ≠ st.cname (st.S.right y) := by
        intro x hx
        rcases hBb with rfl | ⟨b', B₀, rfl, hbb⟩
        · simp at hx
        · simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
          rw [← hx]
          exact hcnP b' hbb (hBh b' (by simp))
      have hc₀ : (A = [] ∨ B = []) → r.graph.sbCname (e u.root).val ≠ st.cname (st.S.right y) := by
        intro hAB0 he₁
        have hne : u.root ≠ st.S.right y := by
          rcases hAB0 with h₀ | h₀
          · exact hA0 h₀
          · exact hB0 h₀
        exact hcnP u.root hrb hne (by rw [hN _ hrb]; exact he₁)
      have hDel : ∀ r'' : ℕ, ((e u.root).val ≠ r'' → r.graph.sbCname r'' ∈ tr.cornerNames) →
          ∃ c₁ c₂, Delim c₁ c₂ (G.map fun it => it.reroot b (sbRerootAt r.graph b ((e u.root).val, tr) r'').2)
            (sbRerootAt r.graph b ((e u.root).val, tr) r'').1.2.citems ∧
            c₁ ≠ some (st.cname (st.S.right y)) ∧ c₂ ≠ some (st.cname (st.S.right y)) ∧
            (sbRerootAt r.graph b ((e u.root).val, tr) r'').1.2.Live := by
        intro r'' hk
        unfold sbRerootAt
        split
        · refine ⟨_, _, ?_, fun e₁ => hendL _ e₁ rfl, fun e₁ => hendR _ e₁ rfl, hlive₀⟩
          simpa [RItem.reroot] using hG
        · rename_i hne
          refine ⟨_, _, Delim.rerootIn b _ _ tr (hk hne) hnd₀ hcn₀ hG, ?_, ?_, ?_⟩
          · cases hA' : A.getLast? with
            | none =>
              have hA0' : A = [] := List.getLast?_eq_none_iff.mp hA'
              simp only [Option.map_none, rerootLeft, ne_eq, Option.some.injEq]
              exact fun e₁ => hc₀ (Or.inl hA0') e₁
            | some a =>
              simp only [Option.map_some, rerootLeft]
              split
              · simp
              · exact fun e₁ => hendL _ (by rw [hA']; rfl) (Option.some.inj e₁)
          · cases hB' : B.head? with
            | none =>
              have hB0' : B = [] := List.head?_eq_none_iff.mp hB'
              simp only [Option.map_none, rerootRight, ne_eq, Option.some.injEq]
              exact fun e₁ => hc₀ (Or.inr hB0') e₁
            | some x =>
              simp only [Option.map_some, rerootRight]
              split
              · simp
              · exact fun e₁ => hendR _ (by rw [hB']; rfl) (Option.some.inj e₁)
          · exact RTree.rerootIn_live b _ tr _ hlive₀ trivial (by simp [RTree.leaves])
      have hget : r.vertexTrees.getD k₀ (0, .equality .nil) = ((e u.root).val, tr) := by
        rw [List.getD_eq_getElem _ _ hk₀, hk₀e]
      have hcnt := sl_hub_counts hd hu ha
      cases hs₀ : r.graph.slSide d
      · -- the hub is `y`
        rw [hs₀] at hhubidx
        simp only [Bool.false_eq_true, ↓reduceIte] at hhubidx
        have hvy : (r.sbParts d).vy = sbRerootAt r.graph b ((e u.root).val, tr)
            (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) := by
          rw [← hget, hhubidx]; rfl
        have hrootY := hS.rootY
        rw [← hhubidx, hget] at hrootY
        obtain ⟨c₁, c₂, hD₁, h₁, h₂, hl₁⟩ := hDel _ hrootY
        rw [← hvy] at hD₁ hl₁
        have hQ : r.graph.sbCname (r.graph.sbQ d) = st.cname (st.S.right y) := by
          rw [hkP]
          show r.graph.sbCname (r.graph.R (r.graph.sbE₁ d)) = _
          rw [hE₁, hs₀]; rfl
        have hY : (r.sbY d) = tr := by unfold Record.sbY; rw [← hhubidx, hget]
        have hrr : ∀ it ∈ G, r.slRR d it = it.reroot b (r.sbParts d).vy.2 := by
          intro it hit
          have cc := cnt it.key
          have hkY : 0 < (r.sbY d).keys.count it.key := by rw [hY]; exact List.count_pos_iff.mpr (hGk it hit)
          show RItem.reroot b (r.sbParts d).vx.2 (RItem.reroot b (r.sbParts d).vy.2 it) = _
          refine RItem.reroot_eq_self _ fun hm => ?_
          have hm' : (it.reroot b (r.sbParts d).vy.2).key ∈ (r.sbX d).keys := sbRerootAt_keys_sub _ _ _ _ _ hm
          rcases RItem.reroot_key_cases b (r.sbParts d).vy.2 it with e₂ | e₂
          · rw [e₂] at hm'; have := List.count_pos_iff.mpr hm'; omega
          · rw [e₂] at hm'
            have := r.keys_lt_sbKeyBound _ (Record.slX_mem hS) _ hm'
            omega
        have hcy : r.graph.slClosedY d = false := by unfold DartCode.slClosedY; rw [hs₀, hfin]; rfl
        have hty : r.slTy d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
            (r.sbParts d).vy.1.2 := by unfold Record.slTy; rw [hcy]; rfl
        obtain ⟨hT₀n, hT₀g⟩ := keys_of_subst_sl (Record.sl_pre_y_keys hI hS (hcnt.2 hcy)).1 (hcnt.2 hcy)
        intro a ha' hm
        rw [hrr a ha'] at hm
        have hmem : a.reroot b (r.sbParts d).vy.2 ∈ G.map fun it => it.reroot b (r.sbParts d).vy.2 :=
          List.mem_map_of_mem ha'
        have hkey : (a.reroot b (r.sbParts d).vy.2).key ∈ (r.sbParts d).vy.1.2.keys :=
          RTree.citems_key _ _ (mem_of_mem_runs hD₁.mem_runs hmem)
        have hkeyT : (a.reroot b (r.sbParts d).vy.2).key ∈ (r.slTy d).keys := by
          rw [hty]; exact keys_mem_subst_sl hkey
        change _ ∈ (r.slStubs d).map Prod.fst at hm
        rw [Record.sl_stubs_eq, List.map_append] at hm
        rcases List.mem_append.mp hm with hm | hm
        · exact Record.sl_XY_disj hI hS (RTree.mem_deadCross_keys hm) hkeyT
        · obtain ⟨x, hx, hxk⟩ := List.mem_map.mp hm
          rw [hty] at hx
          rcases RTree.dead_loc _ _ _ hl₁ hT₀n x hx with h' | h'
          · exact hT₀g _ hkey (hxk ▸ h')
          · exact run_avoids_dead h' hD₁ (by rw [hQ]; exact h₁) (by rw [hQ]; exact h₂) _ hmem hxk.symm
      · -- the hub is `x`
        rw [hs₀] at hhubidx
        simp only [↓reduceIte] at hhubidx
        have hvx : (r.sbParts d).vx = sbRerootAt r.graph b ((e u.root).val, tr)
            (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) := by
          rw [← hget, hhubidx]; rfl
        have hrootX := hS.rootX
        rw [← hhubidx, hget] at hrootX
        obtain ⟨c₁, c₂, hD₁, h₁, h₂, hl₁⟩ := hDel _ hrootX
        rw [← hvx] at hD₁ hl₁
        have hP' : r.graph.sbCname (r.graph.sbP d) = st.cname (st.S.right y) := by
          rw [hkP]
          show r.graph.sbCname (r.graph.R (r.graph.sbE₂ d)) = _
          rw [hE₂, hs₀]; rfl
        have hX : (r.sbX d) = tr := by unfold Record.sbX; rw [← hhubidx, hget]
        have hrr : ∀ it ∈ G, r.slRR d it = it.reroot b (r.sbParts d).vx.2 := by
          intro it hit
          have cc := cnt it.key
          have hkX : 0 < (r.sbX d).keys.count it.key := by rw [hX]; exact List.count_pos_iff.mpr (hGk it hit)
          have hny : it.key ∉ (r.sbParts d).vy.2 := fun hm => by
            have hm' : it.key ∈ (r.sbY d).keys := sbRerootAt_keys_sub _ _ _ _ _ hm
            have := List.count_pos_iff.mpr hm'; omega
          show RItem.reroot b (r.sbParts d).vx.2 (RItem.reroot b (r.sbParts d).vy.2 it) = _
          rw [RItem.reroot_eq_self (it := it) _ hny]
        have hcx : r.graph.slClosedX d = false := by unfold DartCode.slClosedX; rw [hs₀, hfin]; rfl
        have htx : r.slTx d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
            (r.sbParts d).vx.1.2 := by unfold Record.slTx; rw [hcx]; rfl
        obtain ⟨hT₀n, hT₀g⟩ := keys_of_subst_sl (Record.sl_pre_x_keys hI hS (hcnt.1 hcx)).1 (hcnt.1 hcx)
        intro a ha' hm
        rw [hrr a ha'] at hm
        have hmem : a.reroot b (r.sbParts d).vx.2 ∈ G.map fun it => it.reroot b (r.sbParts d).vx.2 :=
          List.mem_map_of_mem ha'
        have hkey : (a.reroot b (r.sbParts d).vx.2).key ∈ (r.sbParts d).vx.1.2.keys :=
          RTree.citems_key _ _ (mem_of_mem_runs hD₁.mem_runs hmem)
        have hkeyT : (a.reroot b (r.sbParts d).vx.2).key ∈ (r.slTx d).keys := by
          rw [htx]; exact keys_mem_subst_sl hkey
        change _ ∈ (r.slStubs d).map Prod.fst at hm
        rw [Record.sl_stubs_eq, List.map_append] at hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨x, hx, hxk⟩ := List.mem_map.mp hm
          rw [htx] at hx
          rcases RTree.dead_loc _ _ _ hl₁ hT₀n x hx with h' | h'
          · exact hT₀g _ hkey (hxk ▸ h')
          · exact run_avoids_dead h' hD₁ (by rw [hP']; exact h₁) (by rw [hP']; exact h₂) _ hmem hxk.symm
        · exact Record.sl_XY_disj hI hS hkeyT (RTree.mem_deadCross_keys hm)
    · -- a vertex the move keeps
      have hk₀x : k₀ ≠ (r.sbParts d).ix ∧ k₀ ≠ (r.sbParts d).iy := by
        have hnP : k₀ ≠ r.vertexTrees.findIdx fun v => decide (r.graph.SameCycle r.graph.L v.1 (r.graph.F d)) :=
          fun e₁ => hP (hmemL.mpr ((hidx _).mpr (by rw [hFdart]; exact e₁)))
        have hnY : k₀ ≠ r.vertexTrees.findIdx fun v => decide (r.graph.SameCycle r.graph.L v.1 d) :=
          fun e₁ => hyu ((hidx _).mpr (by rw [hyd]; exact e₁))
        rw [hix, hiy, hE₁, hE₂]
        split <;> exact ⟨by assumption, by assumption⟩
      have hO : ∀ it ∈ G, it.key ∈ r.sbOtherVKeys d := by
        intro it hit
        refine List.mem_flatMap.mpr ⟨r.vertexTrees.getD k₀ (0, .equality .nil), List.mem_map.mpr ⟨k₀, ?_, rfl⟩, ?_⟩
        · simp [hk₀, hk₀x.1, hk₀x.2]
        · rw [List.getD_eq_getElem _ _ hk₀, hk₀e]; exact hGk it hit
      have hun : ∀ it ∈ G, r.slRR d it = it := by
        intro it hit
        have cc := cnt it.key
        have hpos := List.count_pos_iff.mpr (hO it hit)
        obtain ⟨-, nx', ny'⟩ := Record.sl_key_untouched hI hS (Record.sl_seg_lt hI hS (κ := it.key) (by omega))
          (fun hm => by have := List.count_pos_iff.mpr hm; omega)
          (fun hm => by have := List.count_pos_iff.mpr hm; omega)
          (fun hm => by have := List.count_pos_iff.mpr hm; omega)
          (fun hm => by have := List.count_pos_iff.mpr hm; omega)
        unfold Record.slRR; rw [RItem.reroot_eq_self _ ny', RItem.reroot_eq_self _ nx']
      intro a ha' hm
      rw [hun a ha'] at hm
      obtain ⟨x, hx, hκ⟩ := NormStep.stubs_touched hm
      have cc := cnt a.key
      have hpos := List.count_pos_iff.mpr (hO a ha')
      obtain ⟨hT, -, -⟩ := Record.sl_key_untouched hI hS (Record.sl_seg_lt hI hS (κ := a.key) (by omega))
        (fun hm => by have := List.count_pos_iff.mpr hm; omega)
        (fun hm => by have := List.count_pos_iff.mpr hm; omega)
        (fun hm => by have := List.count_pos_iff.mpr hm; omega)
        (fun hm => by have := List.count_pos_iff.mpr hm; omega)
      exact hT x hx hκ
  intro it hit
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
  rw [hEf] at ha
  rcases List.mem_append.mp ha with ha | ha
  · rw [hSy] at ha
    have h₀ := hu₁ a ha
    rw [h₀.1]; exact h₀.2.2
  · exact hGst a ha

end Entries

/-- **No item of a face other than `W` before the normal forms has the key of a crossing removed by the normal forms
of the shaded doubled leaf**, at a record of the run where the move applies outside the final digon. -/
theorem Record.sl_preFaces_stubFree {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
    {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {x : Input D} {r : Record} {d : ℕ}
    (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d) (hf : r.graph.slFinal d = false) :
    ∀ g ∈ r.slPreFaces d, ∀ its ∈ g.2.1, ∀ it ∈ its, it.key ∉ (NormStep.stubs (r.slParts d).steps).map Prod.fst := by
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, hon, -, -⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  intro f' hf' its hits
  unfold Record.slPreFaces at hf'
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf'
  unfold Record.slOtherIdx at hi
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
  obtain ⟨hi, hiW⟩ := hi
  have hfi : r.faces.getD i ([], [], 0) = r.faces[i] := List.getD_eq_getElem _ _ hi
  simp only [hfi] at hits
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hits
  obtain ⟨kk, hkk, rfl⟩ := List.getElem_of_mem hl
  exact sl_other_entry_stubFree hde hu hrun (hrun.stageInv hon) hA hf hi hkk (sl_W_darts_ne hde hu hrun hA hf hi hiW)

end SymPlGH.Paper.Section14Record
