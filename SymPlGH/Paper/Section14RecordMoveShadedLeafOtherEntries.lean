module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafOtherRuns
public import SymPlGH.Paper.Section14RecordMoveShadedFacesEntry
public import SymPlGH.Paper.Section14RecordMoveShadedLeafHubCount

/-!
# The legs of the entries of the faces away from `W` after the shaded doubled leaf (Lemma 14.9(b), proof of
Lemma 14.23)

An entry of a face of the record other than `W` is the stretch on the edge of its dart, then a run of the tree of the
vertex of its white corner between the black corners next to it (`entry_delim`). The stretch survives untouched.
The vertex is not the leaf; when it is not the hub its tree survives untouched, and when it is the hub the run is a
run of the hub's re-rooted tree between corners other than the graft corner, which keeps its legs through the steps
of the move (`Record.sl_hub_run`). So, carried through the move, the entry reads under the naming after the move the
legs it read before (`sl_other_entry_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem cycle_rotate_pred_sl {D : Type} {p : Equiv.Perm D} {l : List D}
    (h : SymPlGH.Decision.Even.Open.IsCycleList p l) (k : ℕ) (hk : k < l.length) :
    (l.rotate (l.length - 1))[k]'(by simp; omega) = p⁻¹ (l[k]) := by
  have hpos := h.length_pos
  rw [List.getElem_rotate, eq_comm, Equiv.Perm.inv_eq_iff_eq]
  have := h.getElem_add ((k + (l.length - 1)) % l.length) (Nat.mod_lt _ hpos) 1
  rw [pow_one] at this
  rw [this]
  congr 1
  rw [Nat.mod_add_mod, show k + (l.length - 1) + 1 = k + l.length by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hk]

section Entries

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **The corner names of a vertex tree are distinct.** -/
theorem vertex_cornerNames_nodup_sl (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    {v : ℕ × RTree} (hv : v ∈ r.vertexTrees) : v.2.cornerNames.Nodup := by
  obtain ⟨vs, hperm, hvs⟩ := hd.2.1.2.2.2.2.2.1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hi' : i < vs.length := by rw [hvs.length_eq]; exact hi
  have hR := (List.forall₂_iff_get.mp hvs).2 i hi' hi
  simp only [List.get_eq_getElem] at hR
  have hmem : vs[i] ∈ st.verts := hperm.mem_iff.mp (List.getElem_mem hi')
  rw [← RTree.leaves_toCTree r.program nm, ← hR.2.1.leaves]
  have := hu.leaves_nodup
  rw [List.flatMap_def] at this
  exact this.sublist (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun v : VRec Dt => v.tree.leaves) hmem))

/-- **The entries of the faces away from `W` keep their legs** through the shaded doubled leaf: each entry, re-keyed
and carried through the steps of the normal forms, reads under the naming after the move, on any extension of its
program, the legs it read before. -/
theorem sl_other_entry_legs (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false)
    (zpx zpy zLx zLy : List ℕ) {ws' : WordProgram} (hws : ∃ m, ws' = r.slProgram d ++ m) {j : ℕ}
    (hj : j < r.faces.length) (hjW : j ≠ faceOf r (r.graph.L d)) {k : ℕ} (hk : k < (r.faces[j]).2.1.length) :
    readingLegs ws' (slNaming r d nm zpx zpy zLx zLy)
        (NormStep.applyAll (r.slParts d).steps (((r.faces[j]).2.1[k]).map (r.slRR d))) =
      readingLegs r.program nm (r.faces[j]).2.1[k] := by
  set f := r.faces[j] with hfdef
  have hf : f ∈ r.faces := List.getElem_mem hj
  have hS := slShape_of_denotes hd hu hI ha
  have hFS := slFaceShape_of_denotes hd hu hI ha hfin
  have hcnt := sl_hub_counts hd hu ha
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
  -- the face as a face of the state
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
  -- the white corner belongs to the face of `w`, which is not `W`
  have hcyc := face_dartsOf_cycle hd hu hf
  have hww : SymPlGH.Decision.Even.Open.facePerm st.S w' = w := by
    have := cycle_rotate_pred_sl hcyc k hkD
    rw [hw', this]; exact Equiv.apply_symm_apply _ _
  have hlc : st.S.left c = w := hww
  have hwf : (e w).val ∈ f.1 := mem_face_of_dartsOf e (List.getElem_mem hkD)
  have hnot : (e (st.S.left c)).val ∉ (r.slW d).1 := by
    rw [hlc]
    intro hmW
    apply hjW
    exact sb_face_idx_unique (ds := Prod.fst) hI.facesNodup.1 ([], [], 0) hj hFS.W_lt
      (by rw [List.getD_eq_getElem _ _ hj]; exact hwf) hmW
  have hw'mem : w' ∈ ds := by
    obtain ⟨-, j₀, -, hds, -⟩ := hm
    rw [hds, List.mem_rotate]
    exact List.mem_rotate.mp (List.getElem_mem _)
  have hcw : st.black c = false := by rw [hc, OState.black_right]; exact hwhite w' hw'mem
  obtain ⟨hyu, hAl, hA0, hBh, hB0⟩ := sl_other_corner hd hu hI ha hFS hy hcol hyd hu' hAB hcw hnot
  -- the black neighbours and the root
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
  -- the entry: the stretch, then the run
  have hEf : f.2.1[k] = r.stretchItems (e (st.S.right w)).val ++ G := hE
  rw [hEf, List.map_append, Record.applyAll_append_items, readingLegs_append, readingLegs_append]
  have hentry : f.2.1[k] ∈ f.2.1 := List.getElem_mem hk
  have hall : ∀ x ∈ f.2.1[k], x ∈ r.allItems := fun x hx =>
    List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨_, hentry, hx⟩⟩
  have hallS : ∀ x ∈ r.stretchItems (e (st.S.right w)).val, x ∈ r.allItems := fun x hx =>
    hall x (by rw [hEf]; exact List.mem_append_left _ hx)
  have hallG : ∀ x ∈ G, x ∈ r.allItems := fun x hx => hall x (by rw [hEf]; exact List.mem_append_right _ hx)
  congr 1
  · -- the stretch survives untouched
    have hx₀ : (e w).val ≠ r.graph.R d ∧ (e w).val ≠ r.graph.L d := by
      have hRW : r.graph.R d ∈ (r.slW d).1 := by
        obtain ⟨M, -, hM⟩ := hFS.ends
        exact List.mem_rotate.mp (show r.graph.R d ∈ (endAt r.program (r.slW d) (r.graph.L d)).1 by rw [hM]; simp)
      refine ⟨fun e₁ => hnot (by rw [hlc, e₁]; exact hRW), fun e₁ => hnot (by rw [hlc, e₁]; exact hFS.L_mem)⟩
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
    rw [hSy] at hallS ⊢
    have hu₁ := Record.sl_stretch_untouched hI hS hyk
    have hid : (r.stretchItems (r.graph.R (e w).val)).map (r.slRR d) = r.stretchItems (r.graph.R (e w).val) :=
      (List.map_congr_left fun it hit => (hu₁ it hit).1).trans (List.map_id _)
    rw [hid, Record.applyAll_untouched _ _ fun x hx it hit => (hu₁ it hit).2.1 x hx]
    conv_lhs => rw [← hid]
    refine Record.sl_old_legs hI d nm zpx zpy zLx zLy hws _ hallS fun n hn => ?_
    obtain ⟨it, hit, hnit⟩ := List.mem_flatMap.mp hn
    unfold Record.stretchItems at hit
    cases hl : r.stretches.lookup (r.graph.R (e w).val) with
    | none => rw [hl] at hit; simp at hit
    | some l =>
      rw [hl] at hit
      obtain ⟨g, hg, hitg⟩ := List.mem_flatMap.mp hit
      refine kept_legs_not_JI hd hu hI hS (mem_of_lookup' hl) hyk hg
        (List.mem_flatMap.mpr ⟨it, hitg, hnit⟩)
  · -- the run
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
    have hσG : ∀ n ∈ readingLegs r.program nm G, n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) := by
      intro n hn
      refine vertex_legs_not_JI hd hu hI hS htr ?_
      obtain ⟨it, hit, hnit⟩ := List.mem_flatMap.mp hn
      have hit' : it ∈ tr.ritems := by
        rw [RTree.ritems_eq]
        exact List.mem_filterMap.mpr ⟨_, mem_of_mem_runs (Delim.mem_runs hG) hit, rfl⟩
      exact List.mem_flatMap.mpr ⟨it, hit', hnit⟩
    have hold := Record.sl_old_legs hI d nm zpx zpy zLx zLy hws G hallG hσG
    have c := Record.sl_seg_count hI hS
    have hkGt : ∀ it ∈ G, (r.vertexTrees.getD k₀ (0, .equality .nil)).2.keys.count it.key ≥ 1 := fun it hit => by
      rw [List.getD_eq_getElem _ _ hk₀, hk₀e]; exact List.count_pos_iff.mpr (hGk it hit)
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
      -- the re-rooted run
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
      have hnodeG : ∀ it ∈ G, it.node < r.program.length := fun it hit => sl_node_lt_of_allItems hI (hallG it hit)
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
        have hrr : G.map (r.slRR d) = G.map fun it => it.reroot b (r.sbParts d).vy.2 := by
          refine List.map_congr_left fun it hit => ?_
          have cc := c it.key
          have hkY : 0 < (r.sbY d).keys.count it.key := by rw [hY]; exact List.count_pos_iff.mpr (hGk it hit)
          show RItem.reroot b (r.sbParts d).vx.2 (RItem.reroot b (r.sbParts d).vy.2 it) = _
          refine RItem.reroot_eq_self _ fun hm => ?_
          have hm' : (it.reroot b (r.sbParts d).vy.2).key ∈ (r.sbX d).keys := sbRerootAt_keys_sub _ _ _ _ _ hm
          rcases RItem.reroot_key_cases b (r.sbParts d).vy.2 it with e₂ | e₂
          · rw [e₂] at hm'; have := List.count_pos_iff.mpr hm'; omega
          · rw [e₂] at hm'
            have := r.keys_lt_sbKeyBound _ (Record.slX_mem hS) _ hm'
            omega
        have hrun := Record.sl_hub_run hI hS hcnt hfin nm zpx zpy zLx zLy hws (Grr := G.map (r.slRR d))
          (c₁ := c₁) (c₂ := c₂) (by simp only [hs₀, Bool.false_eq_true, ↓reduceIte]; rw [hrr]; exact hD₁)
          (by simp only [hs₀, Bool.false_eq_true, ↓reduceIte]; rw [hQ]; exact h₁)
          (by simp only [hs₀, Bool.false_eq_true, ↓reduceIte]; rw [hQ]; exact h₂)
          (by simp only [hs₀, Bool.false_eq_true, ↓reduceIte]; exact hl₁)
          (fun it hit => by
            obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
            have : (r.slRR d it₀).node = it₀.node := by
              show (RItem.reroot b (r.sbParts d).vx.2 (RItem.reroot b (r.sbParts d).vy.2 it₀)).node = _
              unfold RItem.reroot; split <;> split <;> (try split) <;> (try split) <;> rfl
            rw [this]; exact hnodeG it₀ hit₀)
        rw [hrun, hold]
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
        have hrr : G.map (r.slRR d) = G.map fun it => it.reroot b (r.sbParts d).vx.2 := by
          refine List.map_congr_left fun it hit => ?_
          have cc := c it.key
          have hkX : 0 < (r.sbX d).keys.count it.key := by rw [hX]; exact List.count_pos_iff.mpr (hGk it hit)
          have hny : it.key ∉ (r.sbParts d).vy.2 := fun hm => by
            have hm' : it.key ∈ (r.sbY d).keys := sbRerootAt_keys_sub _ _ _ _ _ hm
            have := List.count_pos_iff.mpr hm'; omega
          show RItem.reroot b (r.sbParts d).vx.2 (RItem.reroot b (r.sbParts d).vy.2 it) = _
          rw [RItem.reroot_eq_self (it := it) _ hny]
        have hrun := Record.sl_hub_run hI hS hcnt hfin nm zpx zpy zLx zLy hws (Grr := G.map (r.slRR d))
          (c₁ := c₁) (c₂ := c₂) (by simp only [hs₀, ↓reduceIte]; rw [hrr]; exact hD₁)
          (by simp only [hs₀, ↓reduceIte]; rw [hP']; exact h₁)
          (by simp only [hs₀, ↓reduceIte]; rw [hP']; exact h₂)
          (by simp only [hs₀, ↓reduceIte]; exact hl₁)
          (fun it hit => by
            obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
            have : (r.slRR d it₀).node = it₀.node := by
              show (RItem.reroot b (r.sbParts d).vx.2 (RItem.reroot b (r.sbParts d).vy.2 it₀)).node = _
              unfold RItem.reroot; split <;> split <;> (try split) <;> (try split) <;> rfl
            rw [this]; exact hnodeG it₀ hit₀)
        rw [hrun, hold]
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
      have hun : ∀ it ∈ G, r.slRR d it = it ∧ ∀ x ∈ (r.slParts d).steps, it.key ∉ x.touched := by
        intro it hit
        have cc := c it.key
        have hpos := List.count_pos_iff.mpr (hO it hit)
        obtain ⟨hu₂, nx', ny'⟩ := Record.sl_key_untouched hI hS (Record.sl_seg_lt hI hS (κ := it.key) (by omega))
          (fun hm => by have := List.count_pos_iff.mpr hm; omega)
          (fun hm => by have := List.count_pos_iff.mpr hm; omega)
          (fun hm => by have := List.count_pos_iff.mpr hm; omega)
          (fun hm => by have := List.count_pos_iff.mpr hm; omega)
        refine ⟨?_, hu₂⟩
        unfold Record.slRR; rw [RItem.reroot_eq_self _ ny', RItem.reroot_eq_self _ nx']
      have hid : G.map (r.slRR d) = G := (List.map_congr_left fun it hit => (hun it hit).1).trans (List.map_id _)
      rw [hid, Record.applyAll_untouched _ _ fun x hx it hit => (hun it hit).2 x hx]
      conv_lhs => rw [← hid]
      exact hold

end Entries

end SymPlGH.Paper.Section14Record
