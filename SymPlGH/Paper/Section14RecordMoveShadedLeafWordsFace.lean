module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsGraft
public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvItems
public import SymPlGH.Paper.Section14RecordMoveShadedFacesGraftTx
public import SymPlGH.Paper.Section14RecordMoveShadedCoarseFace

/-!
# The merged face of `W` after the normal forms (proof of Lemma 14.23, `Boxes`)

Away from the final digon, the first entry of the merged face before the normal forms, re-keyed, is a stretch and
then a run of the hub's tree with its graft to the end of the contour (`sl_graft_entry`). Such a run, without the
removed crossings of the hub, merges its strings in the merged reading to the strings after the move of what the
normal forms make of it (`Record.sl_hub_full_coarse`); so, with the other entries (`sl_entry_coarse`), the merged
reading without the removed crossings merges to the reading of the merged face after the move
(`sl_merged_face_coarse`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

section Hub

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
  (scale : ℕ → ℕ) {r r' : Record} {d : ℕ}

/-- **A run of the hub's tree with its graft, without the removed crossings of the hub, merges its strings in the
merged reading to the strings after the move of what the steps of the move make of it**, also without those
crossings. -/
theorem sl_hub_full_coarse (hI : RunInv K r) (hS : SLShape r d)
    (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
    (hfin : r.graph.slFinal d = false) (h : shadedLeafOpAt ops test scale r d = some r') {Gm : List RItem}
    {c₁ c₂ : Option ℕ} (hG : Delim c₁ c₂ Gm (Record.slHubPre r d).citems) :
    Coarsens ((Gm.filter fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)).map (r.slVf d))
      (((NormStep.applyAll (r.slParts d).steps Gm).filter
        fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)).map r'.itemWord) := by
  set b := r.sbKeyBound
  set F₀ := 2 * b + 1 + (r.sbParts d).sL.1.length
  have hx := Record.sl_pre_x hI d
  have hy := Record.sl_pre_y hI d
  have hok := Record.sl_norm_x hI d shadedKit₀ false
  have hoky := Record.sl_norm_y hI d shadedKit₀ false
  have hsteps : (r.slParts d).steps = (r.slParts d).nx.2.2 ++ (r.slParts d).ny.2.2 := rfl
  have hnd' := shadedLeafOp_keysNodup ops test scale hI hS hcnt h
  have hhub := sl_hub_mem ops test scale hS h hfin
  obtain ⟨mR, hmR⟩ := (shadedLeafOp_some ops test scale h).2.2.2.1
  obtain ⟨my, hmy⟩ := hoky.grow
  obtain ⟨mx, hmx⟩ := hok.grow
  obtain ⟨mL, hmL⟩ := (Record.sb_sLL_spec hI d).1
  have hprog : r.slProgram d = (r.slParts d).ny.2.1.1 := rfl
  have hGm := mem_ritems_of_delim hG
  rw [hsteps, applyAll_append]
  cases hs : r.graph.slSide d
  · -- the hub is `y`
    have hcy : r.graph.slClosedY d = false := by unfold DartCode.slClosedY; rw [hs, hfin]; rfl
    have hpre : Record.slHubPre r d = r.slTy d := by unfold Record.slHubPre; rw [hs]; rfl
    rw [hpre] at hG hGm
    have hYn : (r.slTy d).keys.Nodup := by
      have hty : r.slTy d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
          (r.sbParts d).vy.1.2 := by unfold Record.slTy; rw [hcy]; rfl
      rw [hty]; exact (sl_pre_y_keys hI hS (hcnt.2 hcy)).1
    have hGk : ∀ it ∈ Gm, it.key ∈ (r.slTy d).keys := fun it hit => RTree.key_mem_keys_of_ritems _ it (hGm it hit)
    have tX := RTree.norm_touched' (r.slTx d) ((r.sbParts d).sLL.2, F₀)
    rw [← Record.slParts_nx] at tX
    rw [applyAll_untouched (r.slParts d).nx.2.2 Gm fun x hx' it hit hm' => by
      rcases tX x hx' _ hm' with h' | h'
      · exact sl_XY_disj hI hS h' (hGk it hit)
      · have := sl_ty_lt hI hS (hGk it hit); omega]
    -- the removed crossings of the hub are those of its tree
    have hdead : ∀ κ ∈ (r.slTy d).keys, κ ∈ (r.slStubsH d).map Prod.fst ↔ κ ∈ (r.slTy d).deadCross.map Prod.fst := by
      intro κ hκ
      constructor
      · intro hm; have := sl_stubsH_dead (r := r) (d := d) hm; simpa [hs] using this
      · intro hm
        obtain ⟨x, hx₀, rfl⟩ := List.mem_map.mp hm
        refine List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
        · show x ∈ r.slStubs d
          rw [sl_stubs_eq]; exact List.mem_append_right _ hx₀
        · simp only [decide_eq_true_eq]
          rw [Record.slTu₀_side_false r d hs]
          exact fun h' => sl_XY_disj hI hS h' hκ
    have hny : (r.slParts d).ny = (r.slTy d).norm (r.slParts d).nx.2.1 := Record.slParts_ny r d
    obtain ⟨hIC, hmem⟩ := RTree.norm_run_kept shadedKit₀ _ (r.slParts d).nx.2.1 hok.backward hy.1 hy.2.1 hy.2.2
      hYn pairNaming hG
    rw [← hny] at hIC hmem
    have hfil : Gm.filter (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) =
        Gm.filter (fun it => decide (it.key ∉ (r.slTy d).deadCross.map Prod.fst)) :=
      List.filter_congr fun it hit => decide_eq_decide.mpr (not_congr (hdead _ (hGk it hit)))
    have hpost : (NormStep.applyAll (r.slParts d).ny.2.2 Gm).filter
        (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) = NormStep.applyAll (r.slParts d).ny.2.2 Gm := by
      refine List.filter_eq_self.mpr fun it hit => ?_
      simp only [decide_eq_true_eq]
      intro hκ
      have hd₀ : it.key ∈ (r.slTy d).deadCross.map Prod.fst := by
        have := sl_stubsH_dead (r := r) (d := d) hκ; simpa [hs] using this
      have hk₀ := hy.2.1 _ (RTree.mem_deadCross_keys hd₀)
      have hkn : it.key ∈ (r.slParts d).ny.1.keys :=
        RTree.key_mem_keys_of_ritems _ it (mem_ritems_of_citems (hmem it hit))
      rw [hny] at hkn
      rcases RTree.norm_keys_live _ _ hYn _ hkn with h' | h'
      · exact h' hd₀
      · omega
    rw [hfil, hpost]
    have hlet := sl_pre_letters (r := r) (d := d) ⟨my, by rw [hprog, hmy]⟩ (by
      have hty : r.slTy d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
          (r.sbParts d).vy.1.2 := by unfold Record.slTy; rw [hcy]; rfl
      rw [hty]; exact sb_y_passBy hI d) hYn hy.1
    have spec := RTree.norm_spec shadedKit₀ false _ (r.slParts d).nx.2.1 hok.backward hy.1 hy.2.1 hy.2.2
    rw [← hny] at spec
    have hlet' := RTree.norm_letters _ shadedKit₀ _ (r.slParts d).nx.2.1 hok.backward hy.1 hy.2.1 hy.2.2
      pairNaming hlet
    rw [← hny] at hlet'
    have e : r.slHubTree d = (r.slParts d).ny.1 := by unfold Record.slHubTree; rw [hs]; rfl
    have hhub' : (r.slParts d).ny.1 ∈ r'.rtrees := e ▸ hhub
    obtain ⟨bs, e₁, e₂, hbs⟩ := hIC
    refine coarsens_of_icoarse bs _ _ e₁ e₂ hbs (fun it hit => ?_) (fun it hit =>
      post_legs hnd' hhub' hlet' spec.2.1 ⟨mR, by rw [hmR, hprog]⟩ (mem_ritems_of_citems (hmem it hit)))
    have hit' := hGm it (List.mem_filter.mp hit).1
    refine sl_pre_legs hYn hit' ⟨my, by rw [hprog, hmy]⟩ (RTree.mem_ritems _ hy.1 it hit').2
  · -- the hub is `x`
    have hcx : r.graph.slClosedX d = false := by unfold DartCode.slClosedX; rw [hs, hfin]; rfl
    have hpre : Record.slHubPre r d = r.slTx d := by unfold Record.slHubPre; rw [hs]; rfl
    rw [hpre] at hG hGm
    have htx : r.slTx d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
        (r.sbParts d).vx.1.2 := by unfold Record.slTx; rw [hcx]; rfl
    have hXn : (r.slTx d).keys.Nodup := by rw [htx]; exact (sl_pre_x_keys hI hS (hcnt.1 hcx)).1
    have hGk : ∀ it ∈ Gm, it.key ∈ (r.slTx d).keys := fun it hit => RTree.key_mem_keys_of_ritems _ it (hGm it hit)
    have hdead : ∀ κ ∈ (r.slTx d).keys, κ ∈ (r.slStubsH d).map Prod.fst ↔ κ ∈ (r.slTx d).deadCross.map Prod.fst := by
      intro κ hκ
      constructor
      · intro hm; have := sl_stubsH_dead (r := r) (d := d) hm; simpa [hs] using this
      · intro hm
        obtain ⟨x, hx₀, rfl⟩ := List.mem_map.mp hm
        refine List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
        · show x ∈ r.slStubs d
          rw [sl_stubs_eq]; exact List.mem_append_left _ hx₀
        · simp only [decide_eq_true_eq]
          rw [Record.slTu₀_side_true r d hs]
          exact fun h' => sl_XY_disj hI hS hκ h'
    have hnx : (r.slParts d).nx = (r.slTx d).norm ((r.sbParts d).sLL.2, F₀) := Record.slParts_nx r d
    obtain ⟨hIC, hmem⟩ := RTree.norm_run_kept shadedKit₀ _ ((r.sbParts d).sLL.2, F₀) (Record.sb_sLL_spec hI d).2.1
      hx.1 hx.2.1 hx.2.2 hXn pairNaming hG
    rw [← hnx] at hIC hmem
    have spec := RTree.norm_spec shadedKit₀ false _ ((r.sbParts d).sLL.2, F₀) (Record.sb_sLL_spec hI d).2.1
      hx.1 hx.2.1 hx.2.2
    rw [← hnx] at spec
    have kA := (RTree.norm_keys_sub (r.slTx d) ((r.sbParts d).sLL.2, F₀)).1
    rw [← Record.slParts_nx] at kA
    have hG'm : ∀ it ∈ NormStep.applyAll (r.slParts d).nx.2.2 Gm, it ∈ (r.slParts d).nx.1.ritems :=
      fun it hit => mem_ritems_of_citems (hmem it hit)
    have hG'k : ∀ it ∈ NormStep.applyAll (r.slParts d).nx.2.2 Gm, it.key < (r.slParts d).nx.2.1.2 :=
      fun it hit => spec.2.2.1 _ (RTree.key_mem_keys_of_ritems _ it (hG'm it hit))
    have tY := RTree.norm_touched' (r.slTy d) (r.slParts d).nx.2.1
    rw [← Record.slParts_ny] at tY
    rw [applyAll_untouched (r.slParts d).ny.2.2 _ fun x hx'' it hit hm' => by
      have hk := RTree.key_mem_keys_of_ritems _ it (hG'm it hit)
      rcases tY x hx'' _ hm' with h' | h' <;> rcases kA _ hk with h'' | h''
      · exact sl_XY_disj hI hS h'' h'
      · have := sl_ty_lt hI hS h'; omega
      · have := hG'k it hit; omega
      · have := hG'k it hit; omega]
    have hfil : Gm.filter (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) =
        Gm.filter (fun it => decide (it.key ∉ (r.slTx d).deadCross.map Prod.fst)) :=
      List.filter_congr fun it hit => decide_eq_decide.mpr (not_congr (hdead _ (hGk it hit)))
    have hpost : (NormStep.applyAll (r.slParts d).nx.2.2 Gm).filter
        (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) = NormStep.applyAll (r.slParts d).nx.2.2 Gm := by
      refine List.filter_eq_self.mpr fun it hit => ?_
      simp only [decide_eq_true_eq]
      intro hκ
      have hd₀ : it.key ∈ (r.slTx d).deadCross.map Prod.fst := by
        have := sl_stubsH_dead (r := r) (d := d) hκ; simpa [hs] using this
      have hk₀ := hx.2.1 _ (RTree.mem_deadCross_keys hd₀)
      have hkn : it.key ∈ (r.slParts d).nx.1.keys := RTree.key_mem_keys_of_ritems _ it (hG'm it hit)
      rw [hnx] at hkn
      rcases RTree.norm_keys_live _ _ hXn _ hkn with h' | h'
      · exact h' hd₀
      · simp at h'; omega
    rw [hfil, hpost]
    have hwx : ∃ m, r.slProgram d = (r.sbParts d).sLL.2 ++ m := ⟨mx ++ my, by rw [hprog, hmy, hmx]; simp⟩
    have hlet := sl_pre_letters (r := r) (d := d) hwx (by rw [htx]; exact sb_x_passBy hI d) hXn hx.1
    have hlet' := RTree.norm_letters _ shadedKit₀ _ ((r.sbParts d).sLL.2, F₀) (Record.sb_sLL_spec hI d).2.1
      hx.1 hx.2.1 hx.2.2 pairNaming hlet
    rw [← hnx] at hlet'
    have e : r.slHubTree d = (r.slParts d).nx.1 := by unfold Record.slHubTree; rw [hs]; rfl
    have hhub' : (r.slParts d).nx.1 ∈ r'.rtrees := e ▸ hhub
    have hwR : ∃ m, r'.program = (r.slParts d).nx.2.1.1 ++ m := ⟨my ++ mR, by rw [hmR, hprog, hmy, List.append_assoc]⟩
    obtain ⟨bs, e₁, e₂, hbs⟩ := hIC
    refine coarsens_of_icoarse bs _ _ e₁ e₂ hbs (fun it hit => ?_) (fun it hit =>
      post_legs hnd' hhub' hlet' spec.2.1 hwR (mem_ritems_of_citems (hmem it hit)))
    have hit' := hGm it (List.mem_filter.mp hit).1
    refine sl_pre_legs hXn hit' hwx (RTree.mem_ritems _ hx.1 it hit').2

end Hub

end Record

section Face

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **The first entry of the merged face before the normal forms, re-keyed**: a stretch of an edge the move keeps,
then a run of the hub's tree with its graft from a corner (or the start) to the end of the contour. -/
theorem sl_graft_entry (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false) :
    ∃ (S₁ Le : List RItem) (CA : List (RItem ⊕ ℕ)) (c₁ : Option ℕ),
      (r.slE₁ d).map (r.slRR d) = S₁ ++ (Le.map (r.slRR d) ++ (r.slGh d).ritems ++ (r.slSegR d).map (r.slRR d)) ∧
      (∃ w, S₁ = r.stretchItems (r.graph.R w) ∧ ubKeep r.graph d (r.graph.R w) = true) ∧
      (Record.slHubPre r d).citems =
        CA ++ (Le.map (r.slRR d) ++ (r.slGh d).ritems ++ (r.slSegR d).map (r.slRR d)).map Sum.inl ∧
      LeftEnd c₁ CA ∧ (∀ it ∈ S₁, it ∈ r.allItems) ∧
      Record.slHubPre r d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.R d)) (r.slGh d)
        (if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.2 ∧
      (if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.2.citems =
        CA ++ (Le.map (r.slRR d)).map Sum.inl ++ .inr (r.graph.sbCname (r.graph.R d)) ::
          ((r.slSegR d).map (r.slRR d)).map Sum.inl ∧
      (if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.2.cornerNames.count
        (r.graph.sbCname (r.graph.R d)) = 1 ∧
      (r.slEn d).headD [] = S₁ ++ Le ∧ (∀ it ∈ Le, it ∈ r.allItems) ∧ ∀ it ∈ r.slSegR d, it ∈ r.allItems := by
  have hS := slShape_of_denotes hd hu hI ha
  have hFS := slFaceShape_of_denotes hd hu hI ha hfin
  obtain ⟨hRR, hFc⟩ := sb_RR_of_denotes (K := K) hd
  have hdc : d < r.graph.count := ha.1
  have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hFS.RF, (hRR _ (hFc d hdc)).2]
  obtain ⟨S₁, Le, CA, c₁, hhead, ⟨w, hw, hwW, hwR, hwL⟩, hcit, hLE, hLa, hRa⟩ := sl_graft_parts hd hu hI hs ha hfin
  set kP := r.graph.sbCname (r.graph.R d)
  -- the stretch survives untouched
  have hwc : w < r.graph.count := hI.facesNodup.2.1 _ hFS.W_mem w hwW
  have h₁ : w ≠ d := fun e₁ => (hFS.bigon_out _ hFS.W_mem).1 (e₁ ▸ hwW)
  have h₂ : w ≠ r.graph.F d := fun e₁ => (hFS.bigon_out _ hFS.W_mem).2 (e₁ ▸ hwW)
  have hinv := (hRR w hwc).2
  have hyk : ubKeep r.graph d (r.graph.R w) = true := by
    rw [ubKeep_iff, hFS.RF]
    refine ⟨fun e₁ => hwR ?_, fun e₁ => hwL ?_, fun e₁ => h₁ ?_, fun e₁ => h₂ ?_⟩
    · rw [← hinv, e₁]
    · rw [← hinv, e₁, hFS.RF]
    · rw [← hinv, e₁, (hRR d hdc).2]
    · rw [← hinv, e₁, hRL]
  have hu₁ := Record.sl_stretch_untouched hI hS hyk
  have hSrr : S₁.map (r.slRR d) = S₁ := by
    rw [hw]; exact (List.map_congr_left fun it hit => (hu₁ it hit).1).trans (List.map_id _)
  -- the graft
  have hgh : (r.slGh d).citems = (r.slGh d).ritems.map Sum.inl := by
    refine RTree.citems_of_cornerless ?_
    unfold Record.slGh; split
    · exact xgR_cornerNames _ _ _ hS.hangFree
    · exact ygR_cornerNames _ _ _ hS.hangFree
  have hpre : Record.slHubPre r d = RTree.sbSubstCorner kP (r.slGh d)
      (if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.2 := by
    unfold Record.slHubPre Record.slGh
    cases hsd : r.graph.slSide d
    · have hcy : r.graph.slClosedY d = false := by unfold DartCode.slClosedY; rw [hsd, hfin]; rfl
      simp only [Bool.false_eq_true, ite_false]
      unfold Record.slTy; rw [hcy]
      show RTree.sbSubstCorner (r.graph.sbCname (r.graph.R (r.graph.sbE₁ d))) _ _ = _
      unfold DartCode.sbE₁; rw [show r.graph.shore.getD d false = false from hsd]; rfl
    · have hcx : r.graph.slClosedX d = false := by unfold DartCode.slClosedX; rw [hsd, hfin]; rfl
      have hFF : r.graph.F (r.graph.F d) = d := by
        show r.graph.L (r.graph.R (r.graph.F d)) = d
        rw [hFS.RF]; exact ha.2.1
      simp only [ite_true]
      unfold Record.slTx; rw [hcx]
      show RTree.sbSubstCorner (r.graph.sbCname (r.graph.R (r.graph.sbE₂ d))) _ _ = _
      unfold DartCode.sbE₂ DartCode.sbE₁; rw [show r.graph.shore.getD d false = true from hsd]; simp [hFF]; rfl
  have hcntP : (if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.2.cornerNames.count kP = 1 := by
    have hc : ((if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.2.citems.filterMap
        fun x => x.getRight?).count kP = 1 := by
      have hcnt := sl_hub_counts hd hu ha
      rw [RTree.citems_corners]
      cases hsd : r.graph.slSide d
      · have hcy : r.graph.slClosedY d = false := by unfold DartCode.slClosedY; rw [hsd, hfin]; rfl
        have := hcnt.2 hcy
        simp only [Bool.false_eq_true, ite_false]
        have e1 : r.graph.sbQ d = r.graph.R d := by
          show r.graph.R (r.graph.sbE₁ d) = _
          unfold DartCode.sbE₁; rw [show r.graph.shore.getD d false = false from hsd]; rfl
        rw [e1] at this; exact this
      · have hcx : r.graph.slClosedX d = false := by unfold DartCode.slClosedX; rw [hsd, hfin]; rfl
        have := hcnt.1 hcx
        have hFF : r.graph.F (r.graph.F d) = d := by
          show r.graph.L (r.graph.R (r.graph.F d)) = d
          rw [hFS.RF]; exact ha.2.1
        simp only [ite_true]
        have e1 : r.graph.sbP d = r.graph.R d := by
          show r.graph.R (r.graph.sbE₂ d) = _
          unfold DartCode.sbE₂ DartCode.sbE₁; rw [show r.graph.shore.getD d false = true from hsd]; simp [hFF]
        rw [e1] at this; exact this
    rw [RTree.citems_corners] at hc; exact hc
  have hCA : Sum.inr kP ∉ CA := by
    intro hm
    have hc := hcntP
    rw [← RTree.citems_corners, hcit] at hc
    have : kP ∈ CA.filterMap fun x => x.getRight? := List.mem_filterMap.mpr ⟨_, hm, rfl⟩
    simp only [List.filterMap_append, List.filterMap_cons, Sum.getRight?_inr, List.count_append,
      List.count_cons_self] at hc
    have := List.count_pos_iff.mpr this
    simp at hc; omega
  refine ⟨S₁, Le, CA, c₁, ?_, ⟨w, hw, hyk⟩, ?_, hLE, fun it h => ?_, hpre, hcit, hcntP, hhead, hLa, hRa⟩
  · unfold Record.slE₁
    rw [hhead, List.map_append, List.map_append, List.map_append, hSrr]
    have hg := Record.sl_gh_rr hI d
    rw [hg]; simp only [List.append_assoc]
  · rw [hpre, RTree.citems_sbSubstCorner, hcit, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
      flatMap_substCitem_of_not_mem _ _ CA hCA, flatMap_substCitem_map_inl, flatMap_substCitem_map_inl]
    simp only [substCitem, ite_true, hgh, List.map_append, List.append_assoc]
  · have h3 := Record.sl_en_length hI d hFS
    have hmem : (r.slEn d).headD [] ∈ r.slEn d := by
      cases h0 : r.slEn d with
      | nil => rw [h0] at h3; simp at h3
      | cons a l => simp
    have hl' : (r.slEn d).headD [] ∈ (r.slW d).2.1 := List.mem_rotate.mp hmem
    exact List.mem_flatMap.mpr ⟨_, hFS.W_mem, List.mem_flatten.mpr ⟨_, hl', by rw [hhead]; exact List.mem_append_left _ h⟩⟩

/-- **An entry of `W` other than the first and the last two**, listed to end at `L d`, is an entry of the face of
`L d` at a dart other than `R d`, `L d` and the dart after `L d`. -/
theorem sl_mid_entry (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) {d : ℕ}
    (hFS : SLFaceShape r d) {l : List RItem} (hl : l ∈ ((r.slEn d).drop 1).dropLast.dropLast) :
    ∃ (k : ℕ) (hk : k < (r.faces[faceOf r (r.graph.L d)]'hFS.W_lt).2.1.length),
      (r.faces[faceOf r (r.graph.L d)]'hFS.W_lt).2.1[k] = l ∧
      ∀ hk' : k < (r.faces[faceOf r (r.graph.L d)]'hFS.W_lt).1.length,
        (r.faces[faceOf r (r.graph.L d)]'hFS.W_lt).1[k] ≠ r.graph.R d ∧
        (r.faces[faceOf r (r.graph.L d)]'hFS.W_lt).1[k] ≠ r.graph.L d ∧
        (r.faces[faceOf r (r.graph.L d)]'hFS.W_lt).1[k] ≠ r.graph.F (r.graph.L d) := by
  have hW : r.faces[faceOf r (r.graph.L d)]'hFS.W_lt = r.slW d := by
    unfold Record.slW; rw [List.getD_eq_getElem _ _ hFS.W_lt]
  simp only [hW]
  set f := r.slW d with hfdef
  obtain ⟨M, hM0, hM⟩ := hFS.ends
  have hrlr : (endAt r.program f (r.graph.L d)).1 = f.1.rotate (f.1.idxOf (r.graph.L d) + 1) := rfl
  set rl := f.1.rotate (f.1.idxOf (r.graph.L d) + 1) with hrl
  have hM' : rl = M ++ [r.graph.R d, r.graph.L d] := hrlr ▸ hM
  have hn : rl.length = M.length + 2 := by rw [hM']; simp
  have hlenE : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hFS.W_mem
  have hEn : r.slEn d = f.2.1.rotate (f.1.idxOf (r.graph.L d) + 1) := rfl
  have hEl : (r.slEn d).length = M.length + 2 := by rw [hEn]; simp [hlenE]; rw [← hn, hrl]; simp
  have hM1 : 1 ≤ M.length := List.length_pos_of_ne_nil hM0
  have hrl₁ : rl.getD (M.length + 1) 0 = r.graph.L d := by rw [hM']; simp
  have hrl₂ : rl.getD M.length 0 = r.graph.R d := by rw [hM']; simp
  have hrl₀ : rl.getD 0 0 = r.graph.F (r.graph.L d) := by
    have hs' := face_succ_of_denotes hd hu hI hFS.W_mem (f.1.idxOf (r.graph.L d) + 1) (M.length + 1)
      (by rw [← hrl]; omega)
    rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0] at hs'
    have e0 : (M.length + 1 + 1) % rl.length = 0 := by rw [hn]; exact Nat.mod_self _
    rw [e0, hrl₁] at hs'
    exact hs'.symm
  have hnd : rl.Nodup := (List.nodup_rotate).mpr ((List.nodup_flatMap.mp hI.facesNodup.1).1 _ hFS.W_mem)
  -- the index of the entry
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hl
  have htl : t < M.length - 1 := by simp at ht; omega
  set i := t + 1 with hi
  have hlt : ((r.slEn d).drop 1).dropLast.dropLast[t] = (r.slEn d)[i]'(by omega) := by
    simp [List.getElem_dropLast, List.getElem_drop, hi, Nat.add_comm]
  have hrll : rl.length = f.1.length := List.length_rotate _ _
  have hpos : 0 < f.1.length := by omega
  set k := (i + (f.1.idxOf (r.graph.L d) + 1)) % f.1.length with hkdef
  have hk : k < f.2.1.length := by rw [hlenE]; exact Nat.mod_lt _ hpos
  refine ⟨k, hk, ?_, fun hk' => ?_⟩
  · rw [hlt]; simp only [hEn, List.getElem_rotate]; congr 1; rw [hkdef, hlenE]
  · have hrli : rl.getD i 0 = f.1[k] := by
      rw [hrl, List.getD_eq_getElem _ _ (by rw [List.length_rotate]; omega), List.getElem_rotate]
    rw [← hrli, ← hrl₀, ← hrl₂, ← hrl₁]
    have hne : ∀ a b : ℕ, a < rl.length → b < rl.length → a ≠ b → rl.getD a 0 ≠ rl.getD b 0 := by
      intro a b ha hb hab h'
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at h'
      exact hab ((List.Nodup.getElem_inj_iff hnd).mp h')
    exact ⟨hne _ _ (by omega) (by omega) (by omega), hne _ _ (by omega) (by omega) (by omega),
      hne _ _ (by omega) (by omega) (by omega)⟩

/-- **(S3) Without the removed crossings of the hub, the merged reading before the normal forms merges its strings
to the reading of the merged face after the move.** -/
theorem sl_merged_face_coarse {Kt₁ : OpenKit} {letters₁ : List ℕ} {bank₁ : Bool → ℕ → Prop} {Gen₁ : NVal → Prop}
    (ops₁ : KitFormOps K Kt₁ letters₁ bank₁ Gen₁) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale₁ : ℕ → ℕ) {Kt₂ : OpenKit} {letters₂ : List ℕ} {bank₂ : Bool → ℕ → Prop} {Gen₂ : NVal → Prop}
    (ops₂ : KitFormOps K Kt₂ letters₂ bank₂ Gen₂) (scale₂ : ℕ → ℕ) (N : ℕ) {r' : Record}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false)
    (hop : shadedLeafOpAt ops₁ test scale₁ r d = some r') :
    ∃ B : List (List Word), B.flatten = (stubsFilter (r.slStubsH d) (r.slReading₀ d)).map (r.slVf d) ∧
      B.map List.flatten = (Record.faceReading (r.slMerged ops₂ scale₂ d N)).map r'.itemWord := by
  have hS := slShape_of_denotes hd hu hI ha
  have hFS := slFaceShape_of_denotes hd hu hI ha hfin
  have hcnt := sl_hub_counts hd hu ha
  have hnd := hI.keysNodup
  have hnd' := shadedLeafOp_keysNodup ops₁ test scale₁ hI hS hcnt hop
  have hprog' : ∃ m, r'.program = r.program ++ m := by
    obtain ⟨m₁, e₁⟩ := sl_program_ext hI d
    obtain ⟨m₂, e₂⟩ := (shadedLeafOp_some ops₁ test scale₁ hop).2.2.2.1
    exact ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩
  set P : RItem → Bool := fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst) with hPdef
  have hentry : ∀ l ∈ r.slEn d, ∀ x ∈ l, x ∈ r.allItems := by
    intro l hl x hx
    exact List.mem_flatMap.mpr ⟨_, hFS.W_mem, List.mem_flatten.mpr ⟨l, List.mem_rotate.mp hl, hx⟩⟩
  -- each entry
  have hE : ∀ l ∈ (r.slE₁ d :: ((r.slEn d).drop 1).dropLast.dropLast).map (fun e => e.map (r.slRR d)),
      Coarsens ((l.filter P).map (r.slVf d))
        (((NormStep.applyAll (r.slParts d).steps l).filter P).map r'.itemWord) := by
    intro l hl
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp hl
    rcases List.mem_cons.mp he₀ with rfl | hmid
    · -- the first entry
      obtain ⟨S₁, Le, CA, c₁, hsplit, ⟨w, hw, hyk⟩, hcit, hLE, hSa, -⟩ := sl_graft_entry hd hu hI hs ha hfin
      set Gm := Le.map (r.slRR d) ++ (r.slGh d).ritems ++ (r.slSegR d).map (r.slRR d) with hGm
      rw [hsplit, Record.applyAll_append_items, List.filter_append S₁ Gm, List.filter_append _ (NormStep.applyAll _ Gm), List.map_append,
        List.map_append]
      have hu₁ := Record.sl_stretch_untouched hI hS hyk
      have hS₁ : ∀ it ∈ S₁, r.slRR d it = it ∧ (∀ x ∈ (r.slParts d).steps, it.key ∉ x.touched) := by
        intro it hit; rw [hw] at hit; exact ⟨(hu₁ it hit).1, (hu₁ it hit).2.1⟩
      have hfS : S₁.filter P = S₁ := List.filter_eq_self.mpr fun it hit => by
        simp only [hPdef, decide_eq_true_eq]; exact Record.sl_not_stubH (hS₁ it hit).2
      rw [Record.applyAll_untouched _ S₁ fun x hx it hit => (hS₁ it hit).2 x hx, hfS]
      refine Coarsens.append ((Coarsens.refl _).of_eq rfl (List.map_congr_left fun it hit => ?_)) ?_
      · have hall := hSa it hit
        have hrr := (hS₁ it hit).1
        have e1 : r.slVf d it = r.itemWord it := by
          rw [← congrArg (r.slVf d) hrr, Record.sl_Vf_rr hI d hall, Record.sl_flag_word hI d (Record.item_node_lt hI hall)]
        rw [e1]
        rw [hw] at hit
        unfold Record.stretchItems at hit
        cases hl : r.stretches.lookup (r.graph.R w) with
        | none => rw [hl] at hit; simp at hit
        | some l =>
          rw [hl] at hit
          obtain ⟨g, hg, hitg⟩ := List.mem_flatMap.mp hit
          have hsm := mem_of_lookup' hl
          have ht : g.2 ∈ r.rtrees :=
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hsm, List.mem_map.mpr ⟨g, hg, rfl⟩⟩)
          have ht' : g.2 ∈ r'.rtrees := Record.sl_kept_stretch_mem ops₁ test scale₁ hop hfin hsm hyk hg
          exact (sl_kept_word hnd hnd' ht ht' (RTree.key_mem_of_ritems_norm _ it hitg) hprog'
            (Record.item_node_lt hI hall)).symm
      · exact Record.sl_hub_full_coarse ops₁ test scale₁ hI hS hcnt hfin hop (c₁ := c₁) (c₂ := none)
          ⟨CA, [], by rw [hcit]; simp, hLE, rfl⟩
    · -- an entry away from the hub's graft corner
      obtain ⟨k, hk, hkl, hdart⟩ := sl_mid_entry hd hu hI hFS hmid
      obtain ⟨hco, hpre, hpost⟩ := sl_entry_coarse ops₁ test scale₁ hd hu hI hs ha hfin hop hFS.W_lt hk hdart
      rw [hkl] at hco hpre hpost
      have hf₁ : (e₀.map (r.slRR d)).filter P = e₀.map (r.slRR d) :=
        List.filter_eq_self.mpr fun it hit => by simp only [hPdef, decide_eq_true_eq]; exact hpre it hit
      have hf₂ : (NormStep.applyAll (r.slParts d).steps (e₀.map (r.slRR d))).filter P =
          NormStep.applyAll (r.slParts d).steps (e₀.map (r.slRR d)) :=
        List.filter_eq_self.mpr fun it hit => by simp only [hPdef, decide_eq_true_eq]; exact hpost it hit
      rw [hf₁, hf₂]
      have hmem : e₀ ∈ r.slEn d :=
        List.mem_of_mem_drop (List.dropLast_subset _ (List.dropLast_subset _ hmid))
      refine hco.of_eq ?_ rfl
      rw [List.map_map]
      exact List.map_congr_left fun it hit => by
        have hall := hentry _ hmem it hit
        simp only [Function.comp_apply]
        rw [Record.sl_Vf_rr hI d hall, Record.sl_flag_word hI d (Record.item_node_lt hI hall)]
  have hco := Record.coarsens_filter_reverse (P := P) (V := r.slVf d) (W := r'.itemWord)
    (fun l => (NormStep.applyAll (r.slParts d).steps l).filter P) _ hE
  obtain ⟨B, h₁, h₂⟩ := hco
  refine ⟨B, ?_, ?_⟩
  · rw [← h₁, stubsFilter_eq]; rfl
  · rw [← h₂]
    unfold Record.faceReading Record.slMerged renumberFace Record.slMents' Record.slMents
    simp only [List.map_map, Function.comp_def, hPdef]

end Face

end SymPlGH.Paper.Section14Record
