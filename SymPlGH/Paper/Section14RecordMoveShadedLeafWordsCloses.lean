module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsFace
public import SymPlGH.Paper.Section14RecordMoveShadedFacesCloseBlocks
public import SymPlGH.Paper.Section14RecordMoveShadedFacesDeadBlocks
public import SymPlGH.Paper.Section14RecordMoveShadedCoarseEntries
public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvKeyed

/-!
# The removed crossings of the hub close on the merged reading (proof of Lemma 14.23, `Boxes`)

Away from the final digon, the crossings that the normal form of the hub removes are the dead crossings of the hub's
tree before its normal form (`Record.sl_stubsH_eq`); their sides stand in blocks of the merged reading before the
normal forms, within the run of the hub's tree with its graft (`sl_close_blocks`), so they close in turn on the
strings of the merged reading (`sl_closes_items`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

variable {K : RecordKit} {r : Record} {d : ℕ}

/-- **The removed crossings of the hub are the dead crossings of the hub's tree before its normal form.** -/
theorem sl_stubsH_eq (hI : RunInv K r) (hS : SLShape r d) : r.slStubsH d = (Record.slHubPre r d).deadCross := by
  unfold Record.slStubsH
  rw [sl_stubs_eq, List.filter_append]
  cases hs : r.graph.slSide d
  · have hpre : Record.slHubPre r d = r.slTy d := by unfold Record.slHubPre; rw [hs]; rfl
    rw [hpre, Record.slTu₀_side_false r d hs]
    rw [List.filter_eq_nil_iff.mpr fun x hx => by
      simp only [decide_eq_true_eq, not_not]; exact RTree.mem_deadCross_keys (List.mem_map_of_mem hx)]
    rw [List.nil_append, List.filter_eq_self.mpr fun x hx => by
      simp only [decide_eq_true_eq]
      exact fun h' => sl_XY_disj hI hS h' (RTree.mem_deadCross_keys (List.mem_map_of_mem hx))]
  · have hpre : Record.slHubPre r d = r.slTx d := by unfold Record.slHubPre; rw [hs]; rfl
    rw [hpre, Record.slTu₀_side_true r d hs]
    have h0 : (r.slTy d).deadCross.filter (fun x => decide (x.1 ∉ (r.slTy d).keys)) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by
        simp only [decide_eq_true_eq, not_not]; exact RTree.mem_deadCross_keys (List.mem_map_of_mem hx)
    rw [h0]
    rw [List.append_nil, List.filter_eq_self.mpr fun x hx => by
      simp only [decide_eq_true_eq]
      exact fun h' => sl_XY_disj hI hS (RTree.mem_deadCross_keys (List.mem_map_of_mem hx)) h']

/-- The hub's tree before its normal form has distinct keys, away from the final digon. -/
theorem sl_hubPre_keys (hI : RunInv K r) (hS : SLShape r d)
    (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
    (hfin : r.graph.slFinal d = false) : (Record.slHubPre r d).keys.Nodup := by
  unfold Record.slHubPre
  cases hs : r.graph.slSide d
  · have hcy : r.graph.slClosedY d = false := by unfold DartCode.slClosedY; rw [hs, hfin]; rfl
    have hty : r.slTy d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
        (r.sbParts d).vy.1.2 := by unfold Record.slTy; rw [hcy]; rfl
    simp only [Bool.false_eq_true, ite_false]
    rw [hty]; exact (sl_pre_y_keys hI hS (hcnt.2 hcy)).1
  · have hcx : r.graph.slClosedX d = false := by unfold DartCode.slClosedX; rw [hs, hfin]; rfl
    have htx : r.slTx d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
        (r.sbParts d).vx.1.2 := by unfold Record.slTx; rw [hcx]; rfl
    simp only [ite_true]
    rw [htx]; exact (sl_pre_x_keys hI hS (hcnt.1 hcx)).1

/-- The rest `ρ` of `W` is the middle entries read backwards, then the first entry. -/
theorem sl_rho_split (hI : RunInv K r) (hFS : SLFaceShape r d) :
    r.slRho d = (((r.slEn d).drop 1).dropLast.dropLast).reverse.flatten ++ (r.slEn d).headD [] := by
  have h3 := Record.sl_en_length hI d hFS
  obtain ⟨e0, rest, hen⟩ : ∃ e0 rest, r.slEn d = e0 :: rest := by
    cases h : r.slEn d with
    | nil => rw [h] at h3; simp at h3
    | cons a l => exact ⟨a, l, rfl⟩
  have hlen : (r.slEn d).length - 2 = rest.dropLast.dropLast.length + 1 := by
    rw [hen]; simp; rw [hen] at h3; simp at h3; omega
  have htake : (r.slEn d).take ((r.slEn d).length - 2) = e0 :: rest.dropLast.dropLast := by
    rw [hlen, hen, List.take_succ_cons]
    congr 1
    rw [List.dropLast_eq_take, List.dropLast_eq_take, List.take_take]
    simp only [List.length_take]
    congr 1; omega
  unfold Record.slRho
  rw [htake, hen]
  simp

end Record

section Closes

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **The items of the merged reading before the normal forms have distinct keys and sides.** -/
theorem sl_reading₀_keySide (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    {d : ℕ} (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false) :
    ((r.slReading₀ d).map RItem.keySide).Nodup := by
  have hS := slShape_of_denotes hd hu hI ha
  have hFS := slFaceShape_of_denotes hd hu hI ha hfin
  obtain ⟨hRR, hFc⟩ := sb_RR_of_denotes (K := K) hd
  have hdc : d < r.graph.count := ha.1
  have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hFS.RF, (hRR _ (hFc d hdc)).2]
  have hFF : r.graph.F (r.graph.F d) = d := by
    show r.graph.L (r.graph.R (r.graph.F d)) = d
    rw [hFS.RF]; exact ha.2.1
  have hnd := Record.sl_rr_nodup hI hS hFS hRR hRL hdc hFF
  have hsub : List.Sublist (r.slB d) (r.slS d) := by
    unfold Record.slS
    refine List.sublist_flatten_of_mem (List.mem_mapIdx.mpr ⟨_, hFS.W_lt, ?_⟩)
    simp [Record.slP]
  have hnd₁ : (((r.slB d).map (r.slRR d)).map RItem.keySide).Nodup :=
    hnd.sublist ((hsub.map _).map _)
  have hperm : (r.slReading₀ d).Perm ((r.slB d).map (r.slRR d)) := by
    unfold Record.slReading₀ Record.faceReading Record.slMents₀ Record.slB
    simp only
    rw [List.map_flatten]
    exact (List.reverse_perm _).flatten
  exact (hperm.map _).nodup_iff.mpr hnd₁

/-- **The sides of the removed crossings of the hub stand in blocks of the merged reading before the normal
forms**, crossing by crossing. -/
theorem sl_close_blocks {Kt₁ : OpenKit} {letters₁ : List ℕ} {bank₁ : Bool → ℕ → Prop} {Gen₁ : NVal → Prop}
    (ops₁ : KitFormOps K Kt₁ letters₁ bank₁ Gen₁) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale₁ : ℕ → ℕ) {r' : Record} (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} (ha : Applies r .shadedLeaf d)
    (hfin : r.graph.slFinal d = false) (hop : shadedLeafOpAt ops₁ test scale₁ r d = some r') :
    ∀ i (hi : i < (r.slStubsH d).length),
      CloseBlock (r.slStubsH d)[i] (((r.slStubsH d).take i).map Prod.fst) (r.slReading₀ d) := by
  have hS := slShape_of_denotes hd hu hI ha
  have hFS := slFaceShape_of_denotes hd hu hI ha hfin
  have hcnt := sl_hub_counts hd hu ha
  have hTnd := Record.sl_hubPre_keys hI hS hcnt hfin
  have heq := Record.sl_stubsH_eq hI hS
  set T := Record.slHubPre r d with hTdef
  have hnd : ((r.slStubsH d).map Prod.fst).Nodup := by
    rw [heq]; exact subperm_nodup (RTree.deadCross_subperm T) hTnd
  intro i hi
  set x := (r.slStubsH d)[i] with hxdef
  have hxT : x ∈ T.deadCross := heq ▸ List.getElem_mem hi
  obtain ⟨S₁, Le, CA, c₁, hsplit, ⟨w, hw, hyk⟩, hcitT, hLE, hSa, hpre, hcit, hcntP, hhead, hLa, hRa⟩ :=
    sl_graft_entry hd hu hI hs ha hfin
  obtain ⟨hsfx, hsfy⟩ := sb_vx_stubFree hI d
  have hsf : (if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.2.StubFree := by
    split <;> assumption
  rw [hTdef, hpre] at hxT
  obtain ⟨A, Z, C, eA, hD⟩ := RTree.dead_subst _ _ _ hsf (by rw [hcntP]) hxT
  have hgh : (r.slGh d).citems = (r.slGh d).ritems.map Sum.inl := by
    refine RTree.citems_of_cornerless ?_
    unfold Record.slGh; split
    · exact xgR_cornerNames _ _ _ hS.hangFree
    · exact ygR_cornerNames _ _ _ hS.hangFree
  have hk1 : ((if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.2.citems.filterMap
      fun x => x.getRight?).count (r.graph.sbCname (r.graph.R d)) = 1 := by
    rw [RTree.citems_corners]; exact hcntP
  obtain ⟨W₁, B, W₂, hb, hBk⟩ := block_of_case hD hgh hcit hLE hk1
  have hl : r.slStubsH d = A ++ C ++ x :: Z := by rw [heq, hTdef, hpre, eA]
  have ht := take_of_keys_nodup hnd hl hi rfl
  -- the merged reading
  set Gm := Le.map (r.slRR d) ++ (r.slGh d).ritems ++ (r.slSegR d).map (r.slRR d) with hGm
  set Xm := ((r.slEn d).drop 1).dropLast.dropLast with hXm
  have hread : r.slReading₀ d = (Xm.reverse.flatten ++ S₁).map (r.slRR d) ++ Gm := by
    rw [Record.sl_reading₀_eq hI d hFS, Record.sl_rho_split hI hFS, hhead]
    have hg := Record.sl_gh_rr hI d
    simp only [List.map_append, hg, hGm, List.append_assoc]
    rfl
  have hR : r.slReading₀ d = ((Xm.reverse.flatten ++ S₁).map (r.slRR d) ++ W₁) ++ nearI x :: (B ++ farI x :: W₂) := by
    rw [hread, hb]; simp
  -- the items with the key of the crossing have sides
  have hsides : ∀ it ∈ r.slReading₀ d, it.key = x.1 → it.side.isSome = true := by
    intro it hit hkey
    have hxk : x.1 ∈ (r.slStubsH d).map Prod.fst := List.mem_map_of_mem (List.getElem_mem hi)
    rw [hread] at hit
    rcases List.mem_append.mp hit with h' | h'
    · rw [List.map_append] at h'
      rcases List.mem_append.mp h' with h'' | h''
      · obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp h''
        obtain ⟨l, hl', hit₁⟩ := List.mem_flatten.mp hit₀
        have hl'' := List.mem_reverse.mp hl'
        obtain ⟨k, hk, hkl, hdart⟩ := sl_mid_entry hd hu hI hFS hl''
        obtain ⟨-, hpre', -⟩ := sl_entry_coarse ops₁ test scale₁ hd hu hI hs ha hfin hop hFS.W_lt hk hdart
        rw [hkl] at hpre'
        exact absurd (hkey ▸ hxk) (hpre' _ (List.mem_map_of_mem hit₁))
      · obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp h''
        have hu₁ := Record.sl_stretch_untouched hI hS hyk
        rw [hw] at hit₀
        rw [(hu₁ it₀ hit₀).1] at hkey ⊢
        exact absurd (hkey ▸ hxk) (Record.sl_not_stubH (hu₁ it₀ hit₀).2.1)
    · have hDel : Delim c₁ none Gm T.citems := ⟨CA, [], by rw [hTdef, hcitT]; simp, hLE, rfl⟩
      have hr := Record.mem_ritems_of_delim hDel it h'
      exact RTree.dead_side T hTnd x (heq ▸ List.getElem_mem hi) it hr hkey
  refine ⟨_, B, W₂, hR, no_other_key hR (sl_reading₀_keySide hd hu hI ha hfin) hsides, fun it hit => ?_⟩
  rw [ht]
  simp only [List.map_append, List.mem_append]
  exact .inr (hBk it hit)

/-- **(S2′) The removed crossings of the hub close in turn on the strings of the merged reading before the normal
forms.** -/
theorem sl_closes_items {Kt₁ : OpenKit} {letters₁ : List ℕ} {bank₁ : Bool → ℕ → Prop} {Gen₁ : NVal → Prop}
    (ops₁ : KitFormOps K Kt₁ letters₁ bank₁ Gen₁) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale₁ : ℕ → ℕ) {r' : Record} (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} (ha : Applies r .shadedLeaf d)
    (hfin : r.graph.slFinal d = false) (hop : shadedLeafOpAt ops₁ test scale₁ r d = some r') :
    SbClosesItems (r.slProgram d) (r.slVf d) (r.slStubsH d) (r.slReading₀ d) := by
  have hS := slShape_of_denotes hd hu hI ha
  have hFS := slFaceShape_of_denotes hd hu hI ha hfin
  have hcnt := sl_hub_counts hd hu ha
  have hTnd := Record.sl_hubPre_keys hI hS hcnt hfin
  have heq := Record.sl_stubsH_eq hI hS
  set T := Record.slHubPre r d with hTdef
  have hnd : ((r.slStubsH d).map Prod.fst).Nodup := by
    rw [heq]; exact subperm_nodup (RTree.deadCross_subperm T) hTnd
  have hPass : T.PassBy r.sbInv := by
    rw [hTdef]; unfold Record.slHubPre
    cases hsd : r.graph.slSide d
    · have hcy : r.graph.slClosedY d = false := by unfold DartCode.slClosedY; rw [hsd, hfin]; rfl
      simp only [Bool.false_eq_true, ite_false]
      unfold Record.slTy; rw [hcy]; exact Record.sb_y_passBy hI d
    · have hcx : r.graph.slClosedX d = false := by unfold DartCode.slClosedX; rw [hsd, hfin]; rfl
      simp only [ite_true]
      unfold Record.slTx; rw [hcx]; exact Record.sb_x_passBy hI d
  refine sbClosesItems_of_blocks _ _ _ _ hnd (fun x hx => ?_)
    (sl_close_blocks ops₁ test scale₁ hd hu hI hs ha hfin hop)
  have hinv : r.sbInv x.1 = x.2.2 := hPass.dead x (heq ▸ hx)
  obtain ⟨key, p, inv⟩ := x
  simp only at hinv
  unfold Record.slVf itemWordBy nearI farI closeWord crossWord
  simp only [hinv]
  cases inv <;> simp [dualWord_dualWord_sb]

end Closes

end SymPlGH.Paper.Section14Record
