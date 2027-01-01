module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreMerged
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsCloses
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesMergedLegs

/-!
# The legs of the merged face of the shaded doubled leaf (proof of Lemma 14.23)

Away from the final digon, a run of the hub's tree with its graft keeps, through the steps of the two normal forms,
the legs it reads without the removed crossings of the hub, and what the steps make of it reads no removed crossing
of the hub (`Record.sl_hub_run_legs_off`). An entry at a dart other than `R d`, `L d` and the dart after `L d` keeps
its legs through the move (`sl_entry_steps_legs`, `sl_entry_rr_legs`). On items of a reading in which the sides of
some crossings stand in blocks, dropping those crossings drops exactly the legs of their closings
(`filter_legs_of_blocks`). So each entry of the merged face after the move reads the legs of the corresponding entry
before the normal forms without the legs of the closings of the removed crossings of the hub
(`SlAt.merged_entry_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

variable {K : RecordKit} {r : Record} {d : ℕ}

section Hub

variable (hI : RunInv K r) (hS : SLShape r d)
  (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
  (hfin : r.graph.slFinal d = false) (nm : Naming) (zpx zpy zLx zLy : List ℕ)
include hI hS hcnt hfin

/-- **A run of the hub's tree with its graft keeps through the steps of the normal forms the legs it reads without
the removed crossings of the hub**, and what the steps make of it reads no removed crossing of the hub. -/
theorem sl_hub_run_legs_off {ws' : WordProgram} (hws : ∃ m, ws' = r.slProgram d ++ m) {c₁ c₂ : Option ℕ}
    {G : List RItem} (hG : Delim c₁ c₂ G (Record.slHubPre r d).citems) :
    (NormStep.applyAll (r.slParts d).steps G).filter (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) =
        NormStep.applyAll (r.slParts d).steps G ∧
      readingLegs ws' (slNaming r d nm zpx zpy zLx zLy) (NormStep.applyAll (r.slParts d).steps G) =
        readingLegs (r.slProgram d) (slNaming r d nm zpx zpy zLx zLy)
          (G.filter fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) := by
  set b := r.sbKeyBound
  set F₀ := 2 * b + 1 + (r.sbParts d).sL.1.length with hF₀
  set nm₀ := sbNaming₀ r d nm zpx zpy zLx zLy with hnm₀
  have hok := Record.sl_norm_x hI d shadedKit₀ false
  have hoky := Record.sl_norm_y hI d shadedKit₀ false
  have hkey : F₀ ≤ (r.slParts d).nx.2.1.2 := hok.keys
  have hsteps : (r.slParts d).steps = (r.slParts d).nx.2.2 ++ (r.slParts d).ny.2.2 := rfl
  have hnm : slNaming r d nm zpx zpy zLx zLy =
      normNaming (r.slParts d).ny.2.2 (normNaming (r.slParts d).nx.2.2 nm₀) := by
    unfold slNaming; rw [hsteps, normNaming_append]
  obtain ⟨m, hm⟩ := hws
  obtain ⟨my, hmy⟩ := hoky.grow
  obtain ⟨mx, hmx⟩ := hok.grow
  have hprog : r.slProgram d = (r.slParts d).ny.2.1.1 := rfl
  have hlow : ∀ κ, κ < F₀ → slNaming r d nm zpx zpy zLx zLy κ = nm₀ κ := fun κ hκ =>
    sl_naming_low_keep (hI := hI) (d := d) (nm := nm) (zpx := zpx) (zpy := zpy) (zLx := zLx) (zLy := zLy) hκ
  have heq := Record.sl_stubsH_eq hI hS
  have hGi : ∀ it ∈ G, it ∈ (Record.slHubPre r d).ritems := mem_ritems_of_delim hG
  cases hs : r.graph.slSide d
  · -- the hub is `y`
    have hpre : Record.slHubPre r d = r.slTy d := by unfold Record.slHubPre; rw [hs]; rfl
    rw [hpre] at hG hGi heq
    have hcy : r.graph.slClosedY d = false := by unfold DartCode.slClosedY; rw [hs, hfin]; rfl
    have hty : r.slTy d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
        (r.sbParts d).vy.1.2 := by unfold Record.slTy; rw [hcy]; rfl
    have hYn : (r.slTy d).keys.Nodup := by rw [hty]; exact (sl_pre_y_keys hI hS (hcnt.2 hcy)).1
    have hy := Record.sl_pre_y hI d
    set nm₁ := normNaming (r.slParts d).nx.2.2 nm₀ with hnm₁
    obtain ⟨hIC, hmem⟩ := RTree.norm_run_kept shadedKit₀ (r.slTy d) (r.slParts d).nx.2.1 hok.backward hy.1 hy.2.1
      hy.2.2 hYn nm₁ hG
    have hnye : (r.slTy d).norm (r.slParts d).nx.2.1 = (r.slParts d).ny := (Record.slParts_ny r d).symm
    rw [hnye] at hIC hmem
    have hGk : ∀ it ∈ G, it.key ∈ (r.slTy d).keys := fun it hit => RTree.key_mem_of_ritems_norm _ it (hGi it hit)
    set G' := NormStep.applyAll (r.slParts d).ny.2.2 G with hG'
    have e2 : NormStep.applyAll (r.slParts d).steps G = G' := by
      have tX := RTree.norm_touched' (r.slTx d) ((r.sbParts d).sLL.2, F₀)
      rw [← Record.slParts_nx] at tX
      rw [hsteps, NormStep.applyAll_append, Record.applyAll_untouched (r.slParts d).nx.2.2 G fun x hx' it hit hm' => by
        rcases tX x hx' _ hm' with h' | h'
        · exact sl_XY_disj hI hS h' (hGk it hit)
        · have := sl_ty_lt hI hS (hGk it hit); omega]
    have spec := RTree.norm_spec shadedKit₀ false (r.slTy d) (r.slParts d).nx.2.1 hok.backward hy.1 hy.2.1 hy.2.2
    rw [hnye] at spec
    have hG'i : ∀ it ∈ G', it ∈ (r.slParts d).ny.1.ritems := fun it hit => mem_ritems_of_citems (hmem it hit)
    have e3 : G'.filter (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) = G' := by
      refine List.filter_eq_self.mpr fun it hit => ?_
      have hk := RTree.key_mem_of_ritems_norm _ it (hG'i it hit)
      rw [← hnye] at hk
      simp only [decide_eq_true_eq]
      rw [heq]
      rcases RTree.norm_keys_live (r.slTy d) (r.slParts d).nx.2.1 hYn it.key hk with h₁ | h₁
      · exact h₁
      · intro hm'
        have := sl_ty_lt hI hS (RTree.mem_deadCross_keys hm')
        omega
    obtain ⟨-, hL⟩ := ICoarse.eq hIC
    rw [e2]
    refine ⟨e3, ?_⟩
    have e1 : G.filter (fun it => decide (it.key ∉ (r.slTy d).deadCross.map Prod.fst)) =
        G.filter (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) := by rw [heq]
    rw [e1] at hL
    calc readingLegs ws' (slNaming r d nm zpx zpy zLx zLy) G'
        = readingLegs (r.slParts d).ny.2.1.1 (normNaming (r.slParts d).ny.2.2 nm₁) G' := by
          refine readingLegs_congr_sl _ fun it hit => ⟨by rw [hnm], ?_⟩
          rw [hm, hprog]; exact WordProgram.word_append _ _ (RTree.mem_ritems _ spec.2.1 it (hG'i it hit)).2
      _ = readingLegs (r.slParts d).nx.2.1.1 nm₁
            (G.filter fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) := hL
      _ = readingLegs (r.slProgram d) (slNaming r d nm zpx zpy zLx zLy)
            (G.filter fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) := by
          refine (readingLegs_congr_sl _ fun it hit => ⟨?_, ?_⟩).symm
          · have hit' := (List.mem_filter.mp hit).1
            have hk := sl_ty_lt hI hS (hGk it hit')
            rw [hlow _ hk, hnm₁, hok.naming _ _ (.inl hk)]
          · have hit' := (List.mem_filter.mp hit).1
            rw [hprog, hmy]
            exact WordProgram.word_append _ _ (RTree.mem_ritems _ hy.1 it (hGi it hit')).2
  · -- the hub is `x`
    have hpre : Record.slHubPre r d = r.slTx d := by unfold Record.slHubPre; rw [hs]; rfl
    rw [hpre] at hG hGi heq
    have hcx : r.graph.slClosedX d = false := by unfold DartCode.slClosedX; rw [hs, hfin]; rfl
    have htx : r.slTx d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
        (r.sbParts d).vx.1.2 := by unfold Record.slTx; rw [hcx]; rfl
    have hXn : (r.slTx d).keys.Nodup := by rw [htx]; exact (sl_pre_x_keys hI hS (hcnt.1 hcx)).1
    have hx := Record.sl_pre_x hI d
    have hB := (Record.sb_sLL_spec hI d).2.1
    obtain ⟨hIC, hmem⟩ := RTree.norm_run_kept shadedKit₀ (r.slTx d) ((r.sbParts d).sLL.2, F₀) hB hx.1 hx.2.1
      hx.2.2 hXn nm₀ hG
    have hnxe : (r.slTx d).norm ((r.sbParts d).sLL.2, F₀) = (r.slParts d).nx := (Record.slParts_nx r d).symm
    rw [hnxe] at hIC hmem
    have hGk : ∀ it ∈ G, it.key ∈ (r.slTx d).keys := fun it hit => RTree.key_mem_of_ritems_norm _ it (hGi it hit)
    set G' := NormStep.applyAll (r.slParts d).nx.2.2 G with hG'
    have spec := RTree.norm_spec shadedKit₀ false (r.slTx d) ((r.sbParts d).sLL.2, F₀) hB hx.1 hx.2.1 hx.2.2
    rw [hnxe] at spec
    have hG'i : ∀ it ∈ G', it ∈ (r.slParts d).nx.1.ritems := fun it hit => mem_ritems_of_citems (hmem it hit)
    have hG'k : ∀ it ∈ G', it.key < (r.slParts d).nx.2.1.2 := fun it hit =>
      spec.2.2.1 _ (RTree.key_mem_keys_of_ritems _ it (hG'i it hit))
    have kA := (RTree.norm_keys_sub (r.slTx d) ((r.sbParts d).sLL.2, F₀)).1
    rw [hnxe] at kA
    have e2 : NormStep.applyAll (r.slParts d).steps G = G' := by
      have tY := RTree.norm_touched' (r.slTy d) (r.slParts d).nx.2.1
      rw [← Record.slParts_ny] at tY
      rw [hsteps, NormStep.applyAll_append, ← hG', Record.applyAll_untouched (r.slParts d).ny.2.2 G'
        fun x hx'' it hit hm' => by
        have hk := RTree.key_mem_keys_of_ritems _ it (hG'i it hit)
        rcases tY x hx'' _ hm' with h' | h' <;> rcases kA _ hk with h'' | h''
        · exact sl_XY_disj hI hS h'' h'
        · have := sl_ty_lt hI hS h'; omega
        · have := hG'k it hit; omega
        · have := hG'k it hit; omega]
    have e3 : G'.filter (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) = G' := by
      refine List.filter_eq_self.mpr fun it hit => ?_
      have hk := RTree.key_mem_keys_of_ritems _ it (hG'i it hit)
      rw [← hnxe] at hk
      simp only [decide_eq_true_eq]
      rw [heq]
      rcases RTree.norm_keys_live (r.slTx d) ((r.sbParts d).sLL.2, F₀) hXn it.key hk with h₁ | h₁
      · exact h₁
      · intro hm'
        have := hx.2.1 _ (RTree.mem_deadCross_keys hm')
        simp only at h₁
        omega
    obtain ⟨-, hL⟩ := ICoarse.eq hIC
    rw [e2]
    refine ⟨e3, ?_⟩
    have e1 : G.filter (fun it => decide (it.key ∉ (r.slTx d).deadCross.map Prod.fst)) =
        G.filter (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) := by rw [heq]
    rw [e1] at hL
    calc readingLegs ws' (slNaming r d nm zpx zpy zLx zLy) G'
        = readingLegs (r.slParts d).nx.2.1.1 (normNaming (r.slParts d).nx.2.2 nm₀) G' := by
          refine readingLegs_congr_sl _ fun it hit => ⟨?_, ?_⟩
          · rw [hnm, hoky.naming _ _ (.inl (hG'k it hit))]
          · rw [hm, hprog, hmy, List.append_assoc]
            exact WordProgram.word_append _ _ (RTree.mem_ritems _ spec.2.1 it (hG'i it hit)).2
      _ = readingLegs (r.sbParts d).sLL.2 nm₀
            (G.filter fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) := hL
      _ = readingLegs (r.slProgram d) (slNaming r d nm zpx zpy zLx zLy)
            (G.filter fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) := by
          refine (readingLegs_congr_sl _ fun it hit => ⟨?_, ?_⟩).symm
          · have hit' := (List.mem_filter.mp hit).1
            exact hlow _ (hx.2.1 _ (hGk it hit'))
          · have hit' := (List.mem_filter.mp hit).1
            rw [hprog, hmy, hmx, List.append_assoc]
            exact WordProgram.word_append _ _ (RTree.mem_ritems _ hx.1 it (hGi it hit')).2

end Hub

end Record


section Filter

/-- **On items of a reading where the sides of some crossings stand in blocks, dropping those crossings drops exactly
the legs of their closings**, when the legs of the reading are distinct. -/
theorem filter_legs_of_blocks (ws : WordProgram) (g : Naming) (S : List (ℕ × ℕ × Bool)) (Rd : List RItem)
    (hblk : ∀ i (hi : i < S.length), CloseBlock S[i] ((S.take i).map Prod.fst) Rd)
    (hnd : (readingLegs ws g Rd).Nodup) :
    ∀ l : List RItem, (∀ it ∈ l, it ∈ Rd) →
      readingLegs ws g (l.filter fun it => decide (it.key ∉ S.map Prod.fst)) =
        (readingLegs ws g l).filter fun n => decide (n ∉ closeNames ws g S)
  | [], _ => rfl
  | it :: l, hl => by
    have ih := filter_legs_of_blocks ws g S Rd hblk hnd l fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hit := hl it List.mem_cons_self
    have hsplit : ∀ m : List RItem, readingLegs ws g (it :: m) = it.legs ws g ++ readingLegs ws g m := fun m => by
      simp [readingLegs]
    have hsides : ∀ x ∈ S, nearI x ∈ Rd ∧ farI x ∈ Rd := fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨A, B, C, hrd, -, -⟩ := hblk j hj
      rw [hrd]
      exact ⟨by simp, by simp⟩
    rw [hsplit, List.filter_append, ← ih, List.filter_cons]
    by_cases hk : it.key ∈ S.map Prod.fst
    · have hdec : decide (it.key ∉ S.map Prod.fst) = false := decide_eq_false (not_not.mpr hk)
      rw [hdec]
      simp only [Bool.false_eq_true, if_false]
      obtain ⟨x, hx, hxk⟩ := List.mem_map.mp hk
      have hone : it = nearI x ∨ it = farI x := by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨A, B, C, hrd, hkey, -⟩ := hblk j hj
        have hit' := hit
        rw [hrd] at hit'
        simp only [List.mem_append, List.mem_cons] at hit'
        rcases hit' with h | h | h | h | h
        · exact absurd hxk.symm (hkey it (by simp [h]))
        · exact .inl h
        · exact absurd hxk.symm (hkey it (by simp [h]))
        · exact .inr h
        · exact absurd hxk.symm (hkey it (by simp [h]))
      have hnil : (it.legs ws g).filter (fun n => decide (n ∉ closeNames ws g S)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun n hn => ?_
        simp only [decide_eq_true_eq, not_not]
        refine mem_closeNames_of_sb ws g hx ?_
        rcases hone with rfl | rfl
        · exact .inl hn
        · exact .inr hn
      rw [hnil, List.nil_append]
    · have hdec : decide (it.key ∉ S.map Prod.fst) = true := decide_eq_true hk
      rw [hdec, if_pos rfl, hsplit]
      congr 1
      refine (List.filter_eq_self.mpr fun n hn => ?_).symm
      simp only [decide_eq_true_eq]
      intro hc
      obtain ⟨x, hx, hnx⟩ := mem_closeNames_sb ws g hc
      have hs' := hsides x hx
      have hkx : x.1 ∈ S.map Prod.fst := List.mem_map_of_mem hx
      rcases hnx with hnx | hnx
      · have : it = nearI x := flatMap_unique_sb hnd hit hs'.1 hn (by exact hnx)
        exact hk (by rw [this]; exact hkx)
      · have : it = farI x := flatMap_unique_sb hnd hit hs'.2 hn (by exact hnx)
        exact hk (by rw [this]; exact hkx)

end Filter

section Entries

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **An entry at a dart other than `R d`, `L d` and the dart after `L d` keeps its legs** through the shaded
doubled leaf: re-keyed and carried through the steps of the normal forms, it reads under the naming after the move, on
any extension of its program, the legs it read before. -/
theorem sl_entry_steps_legs (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false)
    (zpx zpy zLx zLy : List ℕ) {ws' : WordProgram} (hws : ∃ m, ws' = r.slProgram d ++ m) {j : ℕ}
    (hj : j < r.faces.length) {k : ℕ} (hk : k < (r.faces[j]).2.1.length)
    (hW₀ : ∀ hk' : k < (r.faces[j]).1.length, (r.faces[j]).1[k] ≠ r.graph.R d ∧ (r.faces[j]).1[k] ≠ r.graph.L d ∧
      (r.faces[j]).1[k] ≠ r.graph.F (r.graph.L d)) :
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

/-- **An entry at a dart other than `R d`, `L d` and the dart after `L d`, re-keyed, reads its old legs** under the
naming after the shaded doubled leaf, on any extension of its program. -/
theorem sl_entry_rr_legs (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false)
    (zpx zpy zLx zLy : List ℕ) {ws' : WordProgram} (hws : ∃ m, ws' = r.slProgram d ++ m) {j : ℕ}
    (hj : j < r.faces.length) {k : ℕ} (hk : k < (r.faces[j]).2.1.length)
    (hW₀ : ∀ hk' : k < (r.faces[j]).1.length, (r.faces[j]).1[k] ≠ r.graph.R d ∧ (r.faces[j]).1[k] ≠ r.graph.L d ∧
      (r.faces[j]).1[k] ≠ r.graph.F (r.graph.L d)) :
    readingLegs ws' (slNaming r d nm zpx zpy zLx zLy) (((r.faces[j]).2.1[k]).map (r.slRR d)) =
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
  have hentry : f.2.1[k] ∈ f.2.1 := List.getElem_mem hk
  have hall : ∀ x ∈ f.2.1[k], x ∈ r.allItems := fun x hx =>
    List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨_, hentry, hx⟩⟩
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
  refine Record.sl_old_legs hI d nm zpx zpy zLx zLy hws _ hall fun n hn => ?_
  rw [hEf, readingLegs_append, List.mem_append] at hn
  rcases hn with hn | hn
  · rw [hSy] at hn
    obtain ⟨it, hit, hnit⟩ := List.mem_flatMap.mp hn
    unfold Record.stretchItems at hit
    cases hl : r.stretches.lookup (r.graph.R (e w).val) with
    | none => rw [hl] at hit; simp at hit
    | some l =>
      rw [hl] at hit
      obtain ⟨g, hg, hitg⟩ := List.mem_flatMap.mp hit
      exact kept_legs_not_JI hd hu hI hS (mem_of_lookup' hl) hyk hg (List.mem_flatMap.mpr ⟨it, hitg, hnit⟩)
  · refine vertex_legs_not_JI hd hu hI hS htr ?_
    obtain ⟨it, hit, hnit⟩ := List.mem_flatMap.mp hn
    have hit' : it ∈ tr.ritems := by
      rw [RTree.ritems_eq]
      exact List.mem_filterMap.mpr ⟨_, mem_of_mem_runs (Delim.mem_runs hG) hit, rfl⟩
    exact List.mem_flatMap.mpr ⟨it, hit', hnit⟩

/-- **The entries of the merged face after the shaded doubled leaf read the legs of the entries before the normal
forms without the legs of the closings of the removed crossings of the hub**, on the program after the move and under
the naming after the move, when the legs of the merged reading before the normal forms are distinct. -/
theorem sl_merged_entry_legs (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false)
    {Kt₁ : OpenKit} {letters₁ : List ℕ} {bank₁ : Bool → ℕ → Prop} {Gen₁ : NVal → Prop}
    (ops₁ : KitFormOps K Kt₁ letters₁ bank₁ Gen₁) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale₁ : ℕ → ℕ) {r' : Record} (hop : shadedLeafOpAt ops₁ test scale₁ r d = some r')
    (zpx zpy zLx zLy : List ℕ)
    (hnd₀ : (readingLegs (r.slProgram d) (slNaming r d nm zpx zpy zLx zLy) (r.slReading₀ d)).Nodup) :
    List.Forall₂ (fun (E₀ E : List RItem) =>
        readingLegs r'.program (slNaming r d nm zpx zpy zLx zLy) E =
          (readingLegs (r.slProgram d) (slNaming r d nm zpx zpy zLx zLy) E₀).filter
            (fun n => decide (n ∉ closeNames (r.slProgram d) (slNaming r d nm zpx zpy zLx zLy) (r.slStubsH d))))
      (r.slMents₀ d) (r.slMents' d) := by
  set nm' := slNaming r d nm zpx zpy zLx zLy with hnm'
  set P : RItem → Bool := fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst) with hP
  have hS := slShape_of_denotes hd hu hI ha
  have hFS := slFaceShape_of_denotes hd hu hI ha hfin
  have hcnt := sl_hub_counts hd hu ha
  have hblk := sl_close_blocks ops₁ test scale₁ hd hu hI hs ha hfin hop
  obtain ⟨m₂, e₂⟩ := (shadedLeafOp_some ops₁ test scale₁ hop).2.2.2.1
  obtain ⟨m₁, e₁⟩ := sl_program_ext hI d
  have hws' : ∃ m, r'.program = r.slProgram d ++ m := ⟨m₂, e₂⟩
  have hws₀ : ∃ m, r.slProgram d = r.slProgram d ++ m := ⟨[], by simp⟩
  set X := r.slE₁ d :: ((r.slEn d).drop 1).dropLast.dropLast with hX
  have hM₀ : r.slMents₀ d = X.map fun l => l.map (r.slRR d) := rfl
  have hM' : r.slMents' d = X.map fun l => (NormStep.applyAll (r.slParts d).steps (l.map (r.slRR d))).filter P := by
    show ((r.slMents d).map fun e => e.filter P) = _
    unfold Record.slMents
    rw [List.map_map]
    rfl
  rw [hM₀, hM', List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro l hl
  have hEr : ∀ it ∈ l.map (r.slRR d), it ∈ r.slReading₀ d := fun it hit => by
    unfold Record.slReading₀ Record.faceReading
    refine List.mem_flatten.mpr ⟨l.map (r.slRR d), List.mem_reverse.mpr ?_, hit⟩
    rw [hM₀]; exact List.mem_map_of_mem hl
  rw [← filter_legs_of_blocks (r.slProgram d) nm' (r.slStubsH d) (r.slReading₀ d) hblk hnd₀ _ hEr]
  rcases List.mem_cons.mp hl with rfl | hmid
  · -- the first entry
    obtain ⟨S₁, Le, CA, c₁, heq, ⟨w, hw, hyk⟩, hcit, hLE, hSa, -, -, -, -, -, -⟩ :=
      sl_graft_entry hd hu hI hs ha hfin
    set Gm := Le.map (r.slRR d) ++ (r.slGh d).ritems ++ (r.slSegR d).map (r.slRR d) with hGm
    have hDel : Delim c₁ none Gm (Record.slHubPre r d).citems := ⟨CA, [], by rw [hcit]; simp, hLE, rfl⟩
    have hu₁ := Record.sl_stretch_untouched hI hS hyk
    rw [← hw] at hu₁
    have hS₁P : S₁.filter P = S₁ := List.filter_eq_self.mpr fun it hit => by
      simp only [hP, decide_eq_true_eq]; exact Record.sl_not_stubH (hu₁ it hit).2.1
    have hS₁a : NormStep.applyAll (r.slParts d).steps S₁ = S₁ :=
      Record.applyAll_untouched _ _ fun x hx it hit => (hu₁ it hit).2.1 x hx
    obtain ⟨hcl, hlegs⟩ := Record.sl_hub_run_legs_off hI hS hcnt hfin nm zpx zpy zLx zLy hws' hDel
    rw [heq, NormStep.applyAll_append_items, hS₁a, List.filter_append, List.filter_append, hS₁P, hcl,
      readingLegs_append, readingLegs_append, hlegs]
    congr 1
    refine readingLegs_congr_sl _ fun it hit => ⟨rfl, ?_⟩
    have hn := sl_node_lt_of_allItems hI (hSa it hit)
    rw [e₂, e₁, List.append_assoc]
    exact (WordProgram.word_append _ _ hn).trans (WordProgram.word_append _ _ hn).symm
  · -- a middle entry
    obtain ⟨k, hk, hkl, hW₀⟩ := sl_mid_entry hd hu hI hFS hmid
    obtain ⟨-, hpre, hpost⟩ := sl_entry_coarse ops₁ test scale₁ hd hu hI hs ha hfin hop hFS.W_lt hk hW₀
    rw [hkl] at hpre hpost
    have h₁ : (l.map (r.slRR d)).filter P = l.map (r.slRR d) :=
      List.filter_eq_self.mpr fun it hit => by simp only [hP, decide_eq_true_eq]; exact hpre it hit
    have h₂ : (NormStep.applyAll (r.slParts d).steps (l.map (r.slRR d))).filter P =
        NormStep.applyAll (r.slParts d).steps (l.map (r.slRR d)) :=
      List.filter_eq_self.mpr fun it hit => by simp only [hP, decide_eq_true_eq]; exact hpost it hit
    rw [h₁, h₂]
    have a₁ := sl_entry_steps_legs hd hu hI hs ha hfin zpx zpy zLx zLy hws' hFS.W_lt hk hW₀
    have a₂ := sl_entry_rr_legs hd hu hI hs ha hfin zpx zpy zLx zLy hws₀ hFS.W_lt hk hW₀
    rw [hkl] at a₁ a₂
    rw [a₁, a₂]

/-- **The sides of the removed crossings of the hub read the strings of their closings** by the letters of the merged
reading. -/
theorem sl_stubH_Vf (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) {d : ℕ}
    (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false) :
    ∀ x ∈ r.slStubsH d, r.slVf d (nearI x) = closeWord (r.slProgram d) x.2.1 (!x.2.2) ∧
      r.slVf d (farI x) = WordNode.dualWord (closeWord (r.slProgram d) x.2.1 (!x.2.2)) := by
  have hS := slShape_of_denotes hd hu hI ha
  have heq := Record.sl_stubsH_eq hI hS
  have hPass : (Record.slHubPre r d).PassBy r.sbInv := by
    unfold Record.slHubPre
    cases hsd : r.graph.slSide d
    · have hcy : r.graph.slClosedY d = false := by unfold DartCode.slClosedY; rw [hsd, hfin]; rfl
      simp only [Bool.false_eq_true, ite_false]
      unfold Record.slTy; rw [hcy]; exact Record.sb_y_passBy hI d
    · have hcx : r.graph.slClosedX d = false := by unfold DartCode.slClosedX; rw [hsd, hfin]; rfl
      simp only [ite_true]
      unfold Record.slTx; rw [hcx]; exact Record.sb_x_passBy hI d
  intro x hx
  have hinv : r.sbInv x.1 = x.2.2 := hPass.dead x (heq ▸ hx)
  obtain ⟨key, p, inv⟩ := x
  simp only at hinv
  unfold Record.slVf itemWordBy nearI farI closeWord crossWord
  simp only [hinv]
  cases inv <;> simp [dualWord_dualWord_sb]

/-- **The closings of the removed crossings of the hub fit the letters**, when the items of the merged reading
before the normal forms read their strings. -/
theorem sl_closeOK_of_letters (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false)
    {Kt₁ : OpenKit} {letters₁ : List ℕ} {bank₁ : Bool → ℕ → Prop} {Gen₁ : NVal → Prop}
    (ops₁ : KitFormOps K Kt₁ letters₁ bank₁ Gen₁) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale₁ : ℕ → ℕ) {r' : Record} (hop : shadedLeafOpAt ops₁ test scale₁ r d = some r') (g : Naming)
    (ltr : ℕ → Letter) (hL : ∀ it ∈ r.slReading₀ d, (it.legs (r.slProgram d) g).map ltr = r.slVf d it) :
    CloseOK (r.slProgram d) g ltr (r.slStubsH d) (r.slReading₀ d) := by
  have hS := slShape_of_denotes hd hu hI ha
  have hcnt := sl_hub_counts hd hu ha
  have hTnd := Record.sl_hubPre_keys hI hS hcnt hfin
  have heq := Record.sl_stubsH_eq hI hS
  have hnd : ((r.slStubsH d).map Prod.fst).Nodup := by
    rw [heq]; exact subperm_nodup (RTree.deadCross_subperm _) hTnd
  have hblk := sl_close_blocks ops₁ test scale₁ hd hu hI hs ha hfin hop
  refine closeOK_of_blocks _ _ _ _ _ hnd (fun x hx => ?_) hblk
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨A, B, C, hABC, -, -⟩ := hblk i hi
  have hnear : nearI (r.slStubsH d)[i] ∈ r.slReading₀ d := by rw [hABC]; simp
  have hfar : farI (r.slStubsH d)[i] ∈ r.slReading₀ d := by rw [hABC]; simp
  obtain ⟨hv₁, hv₂⟩ := sl_stubH_Vf hd hu hI ha hfin _ hx
  show ((farI _).legs (r.slProgram d) g).map ltr = WordNode.dualWord (((nearI _).legs (r.slProgram d) g).map ltr)
  rw [hL _ hnear, hL _ hfar, hv₁, hv₂]

end Entries

end SymPlGH.Paper.Section14Record
