module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsOther
public import SymPlGH.Paper.Section14RecordMoveShadedFacesGraftRun

/-!
# The graft corner of the hub in the face `W` (proof of Lemma 14.23, `Boxes`)

Away from the final digon, the face `W`, listed to end at `L d`, reads the hub at its first entry and at the entry of
`R d`: after the stretches, a run of the hub's tree before the hub's black corner in the bigon, and the white corner
`S_h` of the hub after it (`sl_W_entry`, `sl_hub_runs`). Re-rooted for the move, the hub's tree reads the first run,
the graft corner and `S_h`, to its end (`sl_graft_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked


theorem Delim.of_ends {c₁ c₂ c₁' c₂' : Option ℕ} {G : List RItem} {L : List (RItem ⊕ ℕ)} (h : Delim c₁ c₂ G L)
    (h₁ : c₁ = c₁') (h₂ : c₂ = c₂') : Delim c₁' c₂' G L := by subst h₁ h₂; exact h

section Graft

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **An entry of `W` listed to end at `L d`**: the stretch of its dart `w`, then a run of the tree of the vertex of
the white corner after the dart `w'` before it. -/
theorem sl_W_entry (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (hFS : SLFaceShape r d) (i : ℕ) (hi : i < (r.slEn d).length) :
    ∃ (u : VRec Dt) (A B : List Dt) (w w' : Dt), u ∈ st.verts ∧
      (e w).val = (endAt r.program (r.slW d) (r.graph.L d)).1.getD i 0 ∧
      SymPlGH.Decision.Even.Open.facePerm st.S w' = w ∧ u.ds = A ++ st.S.right w' :: B ∧
      ∃ tr, ((e u.root).val, tr) ∈ r.vertexTrees ∧ ∃ G,
        (r.slEn d)[i] = r.stretchItems (e (st.S.right w)).val ++ G ∧
        Delim (A.getLast?.map st.cname) (B.head?.map st.cname) G tr.citems := by
  set f := r.slW d with hfdef
  have hf : f ∈ r.faces := hFS.W_mem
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
  have hEn : r.slEn d = f.2.1.rotate (f.1.idxOf (r.graph.L d) + 1) := rfl
  have hi' : i < f.2.1.length := by rw [hEn] at hi; simpa using hi
  have hpos : 0 < f.1.length := by omega
  set k := (i + (f.1.idxOf (r.graph.L d) + 1)) % f.1.length with hkdef
  have hk : k < f.2.1.length := by rw [hlenE]; exact Nat.mod_lt _ hpos
  have hkD : k < (dartsOf e f.1).length := by rw [hlenD]; exact Nat.mod_lt _ hpos
  obtain ⟨u, A, B, hu', hAB, tr, htr, G, hE, hG⟩ := entry_delim hd hu hs hf hm hwhite k hk hkD
  set D := dartsOf e f.1 with hD
  have hcyc := face_dartsOf_cycle hd hu hf
  refine ⟨u, A, B, D[k], (D.rotate (D.length - 1))[k]'(by simp; omega), hu', ?_, ?_, hAB, tr, htr, G, ?_, hG⟩
  · have hv := congrArg (·[k]?) (dartsOf_val_norm e f.1 hlt)
    simp only [List.getElem?_map] at hv
    rw [List.getElem?_eq_getElem hkD, List.getElem?_eq_getElem (by omega)] at hv
    have hv' : (e D[k]).val = f.1[k]'(by omega) := by simpa using hv
    rw [hv']
    have hil : i < (f.1.rotate (f.1.idxOf (r.graph.L d) + 1)).length := by simp; omega
    show _ = (f.1.rotate (f.1.idxOf (r.graph.L d) + 1)).getD i 0
    rw [List.getD_eq_getElem _ _ hil, List.getElem_rotate]
  · have := cycle_rotate_pred_sl hcyc k hkD
    rw [this]; exact Equiv.apply_symm_apply _ _
  · have : (r.slEn d)[i] = f.2.1[k] := by
      simp only [hEn, List.getElem_rotate]
      congr 1; rw [hkdef, hlenE]
    rw [this]; exact hE

/-- **The hub in `W`**: the first entry of `W` listed to end at `L d` is a stretch, then a run of the hub's tree up to
the hub's black corner in the bigon; the white corner `S_h` of the hub runs from that corner to the next black corner
of the hub. -/
theorem sl_hub_runs (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (hFS : SLFaceShape r d) {y : Dt}
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hyd : (e y).val = d) :
    ∃ u ∈ st.verts, st.S.right y ∈ u.root :: u.ds ∧ ∃ tr, ((e u.root).val, tr) ∈ r.vertexTrees ∧
      ∃ (S₁ G₀ : List RItem) (c₁ : Option ℕ), (r.slEn d).headD [] = S₁ ++ G₀ ∧
        (∃ w, S₁ = r.stretchItems (r.graph.R w) ∧ w ∈ (r.slW d).1 ∧ w ≠ r.graph.R d ∧ w ≠ r.graph.L d) ∧
        Delim c₁ (if u.root = st.S.right y then none else some (st.cname (st.S.right y))) G₀ tr.citems ∧
        Delim (if u.root = st.S.right y then none else some (st.cname (st.S.right y)))
          (if u.root = st.S.left⁻¹ (st.S.left⁻¹ (st.S.right y)) then none
            else some (st.cname (st.S.left⁻¹ (st.S.left⁻¹ (st.S.right y))))) (r.slSegR d) tr.citems := by
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have eL : ∀ z, (e (st.S.left z)).val = r.graph.L (e z) := hL
  have eR : ∀ z, (e (st.S.right z)).val = r.graph.R (e z) := hR
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hinj : ∀ a b : Dt, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
  have hpair : ∀ z, st.S.right (st.S.right z) = z := st.C.pairInvolutive
  have hfp : ∀ z, SymPlGH.Decision.Even.Open.facePerm st.S z = st.S.left (st.S.right z) := fun _ => rfl
  -- the darts of `W` listed to end at `L d`
  obtain ⟨M, hM0, hM⟩ := hFS.ends
  have hrlr : (endAt r.program (r.slW d) (r.graph.L d)).1 =
      (r.slW d).1.rotate ((r.slW d).1.idxOf (r.graph.L d) + 1) := rfl
  set rl := (r.slW d).1.rotate ((r.slW d).1.idxOf (r.graph.L d) + 1) with hrl
  have hM' : rl = M ++ [r.graph.R d, r.graph.L d] := hrlr ▸ hM
  have hn : rl.length = M.length + 2 := by rw [hM']; simp
  have hEnl : (r.slEn d).length = rl.length := by
    have := hI.facesNodup.2.2 _ hFS.W_mem
    simp [Record.slEn, endAt, hrl]; omega
  have hM1 : 1 ≤ M.length := List.length_pos_of_ne_nil hM0
  have hrl₁ : rl.getD (M.length + 1) 0 = r.graph.L d := by rw [hM']; simp
  have hrl₂ : rl.getD M.length 0 = r.graph.R d := by rw [hM']; simp
  have hrl₀ : rl.getD 0 0 = r.graph.F (r.graph.L d) := by
    have hs' := face_succ_of_denotes hd hu hI hFS.W_mem ((r.slW d).1.idxOf (r.graph.L d) + 1) (M.length + 1)
      (by rw [← hrl]; omega)
    rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0] at hs'
    have e0 : (M.length + 1 + 1) % rl.length = 0 := by rw [hn]; exact Nat.mod_self _
    rw [e0, hrl₁] at hs'
    exact hs'.symm
  have hnd : rl.Nodup := (List.nodup_rotate).mpr ((List.nodup_flatMap.mp hI.facesNodup.1).1 _ hFS.W_mem)
  have hne₀₂ : rl.getD 0 0 ≠ rl.getD M.length 0 := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    intro h; have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  have hne₀₁ : rl.getD 0 0 ≠ rl.getD (M.length + 1) 0 := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    intro h; have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  -- the first entry
  obtain ⟨u₀, A₀, B₀, w₀, w₀', hu₀, hew₀, hww₀, hAB₀, tr₀, htr₀, G₀, hE₀, hG₀⟩ :=
    sl_W_entry hd hu hI hs hFS 0 (by omega)
  rw [hrlr, hrl₀] at hew₀
  have hw₀ : w₀ = SymPlGH.Decision.Even.Open.facePerm st.S (st.S.left y) := hinj _ _ (by rw [hew₀, hF, eL, hyd])
  have hw₀' : w₀' = st.S.left y := (SymPlGH.Decision.Even.Open.facePerm st.S).injective (by rw [hww₀, hw₀])
  have hc₀ : st.S.right w₀' = st.S.left (st.S.right y) := by rw [hw₀', ← hfp]; exact move.2.2.1.symm
  -- the entry of `R d`
  obtain ⟨u₂, A₂, B₂, w₂, w₂', hu₂, hew₂, hww₂, hAB₂, tr₂, htr₂, G₂, hE₂, hG₂⟩ :=
    sl_W_entry hd hu hI hs hFS M.length (by omega)
  rw [hrlr, hrl₂] at hew₂
  have hw₂ : w₂ = st.S.right y := hinj _ _ (by rw [hew₂, eR, hyd])
  have hc₂ : st.S.left (st.S.right w₂') = st.S.right y := by rw [← hfp, hww₂, hw₂]
  set P := st.S.right y with hP
  set c₂ := st.S.right w₂' with hc₂def
  -- one vertex: the hub
  have hcyc₀ : IsCycleList st.S.left⁻¹ (u₀.root :: u₀.ds) :=
    hu.records.vertCycle (u₀.root, u₀.ds) (List.mem_map_of_mem hu₀)
  have hcyc₂ : IsCycleList st.S.left⁻¹ (u₂.root :: u₂.ds) :=
    hu.records.vertCycle (u₂.root, u₂.ds) (List.mem_map_of_mem hu₂)
  have hc₀m : st.S.left P ∈ u₀.root :: u₀.ds := by rw [← hc₀, hAB₀]; simp
  have hc₂m : c₂ ∈ u₂.root :: u₂.ds := by rw [hAB₂]; simp
  have hP₀ : P ∈ u₀.root :: u₀.ds := uinv_mem_vert_of_sameCycle hu hu₀
    ((Equiv.Perm.sameCycle_inv.mp (hcyc₀.sameCycle_of_mem List.mem_cons_self hc₀m)).trans ⟨-1, by simp⟩)
  have hP₂ : P ∈ u₂.root :: u₂.ds := uinv_mem_vert_of_sameCycle hu hu₂
    ((Equiv.Perm.sameCycle_inv.mp (hcyc₂.sameCycle_of_mem List.mem_cons_self hc₂m)).trans ⟨1, by
      simp only [zpow_one]; exact hc₂⟩)
  have huu : u₂ = u₀ := uinv_vert_unique hu hu₂ hu₀ hP₂ hP₀
  subst huu
  have hnd₀ := vertexTrees_fst_nodup hd hu
  have htt : tr₂ = tr₀ := by
    have := eq_of_fst_nodup hnd₀ htr₂ htr₀ rfl
    simpa using this
  subst htt
  have hrnd := hcyc₀.nodup
  refine ⟨u₂, hu₂, hP₂, tr₂, htr₂, r.stretchItems (e (st.S.right w₀)).val, G₀, A₀.getLast?.map st.cname, ?_, ?_, ?_, ?_⟩
  · rw [List.headD_eq_head?_getD]
    have h0 : (r.slEn d)[0]'(by omega) = r.stretchItems (e (st.S.right w₀)).val ++ G₀ := hE₀
    rw [← h0, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
  · refine ⟨(e w₀).val, by rw [eR], ?_, ?_, ?_⟩
    · rw [hew₀, ← hrl₀]
      have : rl.getD 0 0 ∈ rl := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      exact List.mem_rotate.mp this
    · rw [hew₀, ← hrl₀, ← hrl₂]; exact hne₀₂
    · rw [hew₀, ← hrl₀, ← hrl₁]; exact hne₀₁
  · -- the right end of the first run is the hub's black corner
    rw [hAB₀] at hcyc₀
    have hc₀' : st.S.right w₀' = st.S.left P := hc₀
    refine hG₀.of_ends rfl ?_
    cases B₀ with
    | nil =>
      have h := cycle_wrap_sl (a := u₂.root) (Y := A₀) (z := st.S.right w₀') (by simpa using hcyc₀)
      rw [hc₀'] at h
      have hr : u₂.root = P := by rw [← h]; simp
      simp [hr]
    | cons b B' =>
      have h := cycle_step_sl (X := u₂.root :: A₀) (a := st.S.right w₀') (b := b) (Y := B') (by simpa using hcyc₀)
      rw [hc₀'] at h
      have hb : b = P := by rw [← h]; simp
      have hr : u₂.root ≠ P := by
        intro e₁; rw [hAB₀] at hrnd
        exact (List.nodup_cons.mp hrnd).1 (by rw [e₁, ← hb]; simp)
      simp [hr, hb]
  · -- the white corner of the hub runs between the black corner and the next one
    have hE₂' : (r.slEn d).getD ((r.slEn d).length - 2) [] = r.stretchItems (e (st.S.right w₂)).val ++ G₂ := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      have : (r.slEn d).length - 2 = M.length := by omega
      simp only [this]; exact hE₂
    have hseg : r.slSegR d = G₂ := by
      unfold Record.slSegR
      rw [hE₂', hw₂, hpair, hyd]
      exact List.drop_left
    rw [hseg]
    rw [hAB₂] at hcyc₂
    refine hG₂.of_ends ?_ ?_
    · rcases List.eq_nil_or_concat A₂ with h₀ | ⟨A', a, rfl⟩
      · subst h₀
        have h := cycle_step_sl (X := []) (a := u₂.root) (b := c₂) (Y := B₂) (by simpa using hcyc₂)
        have hr : u₂.root = P := by rw [← hc₂, ← h]; simp
        simp [hr]
      · have h := cycle_step_sl (X := u₂.root :: A') (a := a) (b := c₂) (Y := B₂) (by simpa using hcyc₂)
        have ha : a = P := by rw [← hc₂, ← h]; simp
        have hr : u₂.root ≠ P := by
          intro e₁; rw [hAB₂] at hrnd
          exact (List.nodup_cons.mp hrnd).1 (by rw [e₁, ← ha]; simp)
        simp [hr, ha]
    · have hL2 : st.S.left⁻¹ (st.S.left⁻¹ P) = st.S.left⁻¹ c₂ := by
        rw [← hc₂]; simp
      rw [hL2]
      cases B₂ with
      | nil =>
        have h := cycle_wrap_sl (a := u₂.root) (Y := A₂) (z := c₂) (by simpa using hcyc₂)
        have hr : u₂.root = st.S.left⁻¹ c₂ := h.symm
        simp [hr]
      | cons b B' =>
        have h := cycle_step_sl (X := u₂.root :: A₂) (a := c₂) (b := b) (Y := B') (by simpa using hcyc₂)
        have hr : u₂.root ≠ st.S.left⁻¹ c₂ := by
          intro e₁; rw [hAB₂] at hrnd
          exact (List.nodup_cons.mp hrnd).1 (by rw [e₁, h]; simp)
        rw [h] at hr
        simp [hr, h]

/-- **An item of the hub's tree is re-keyed by the re-rooting of the hub alone.** -/
theorem sl_rr_hub {d : ℕ} (hI : RunInv K r) (hS : SLShape r d) {it : RItem}
    (hk : it.key ∈ (if r.graph.slSide d then r.sbX d else r.sbY d).keys) :
    r.slRR d it = it.reroot r.sbKeyBound (if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).2 := by
  have cc := Record.sl_seg_count hI hS it.key
  cases hs : r.graph.slSide d
  · simp only [hs, Bool.false_eq_true, ite_false] at hk ⊢
    have hkY : 0 < (r.sbY d).keys.count it.key := List.count_pos_iff.mpr hk
    show RItem.reroot r.sbKeyBound (r.sbParts d).vx.2 (RItem.reroot r.sbKeyBound (r.sbParts d).vy.2 it) = _
    refine RItem.reroot_eq_self _ fun hm => ?_
    have hm' : (it.reroot r.sbKeyBound (r.sbParts d).vy.2).key ∈ (r.sbX d).keys := sbRerootAt_keys_sub _ _ _ _ _ hm
    rcases RItem.reroot_key_cases r.sbKeyBound (r.sbParts d).vy.2 it with e₂ | e₂
    · rw [e₂] at hm'; have := List.count_pos_iff.mpr hm'; omega
    · rw [e₂] at hm'
      have := r.keys_lt_sbKeyBound _ (Record.slX_mem hS) _ hm'
      omega
  · simp only [hs, ite_true] at hk ⊢
    have hkX : 0 < (r.sbX d).keys.count it.key := List.count_pos_iff.mpr hk
    have hny : it.key ∉ (r.sbParts d).vy.2 := fun hm => by
      have hm' : it.key ∈ (r.sbY d).keys := sbRerootAt_keys_sub _ _ _ _ _ hm
      have := List.count_pos_iff.mpr hm'; omega
    show RItem.reroot r.sbKeyBound (r.sbParts d).vx.2 (RItem.reroot r.sbKeyBound (r.sbParts d).vy.2 it) = _
    rw [RItem.reroot_eq_self (it := it) _ hny]

/-- **The hub's tree at the graft corner** (away from the final digon): re-rooted for the move, it reads the run of
the first entry of `W` listed to end at `L d` (after the stretch at its head), the corner of the hub in the bigon,
and the white corner `S_h` of the hub, re-keyed, to its end. -/
theorem sl_graft_parts (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false) :
    ∃ (S₁ Le : List RItem) (CA : List (RItem ⊕ ℕ)) (c₁ : Option ℕ),
      (r.slEn d).headD [] = S₁ ++ Le ∧
      (∃ w, S₁ = r.stretchItems (r.graph.R w) ∧ w ∈ (r.slW d).1 ∧ w ≠ r.graph.R d ∧ w ≠ r.graph.L d) ∧
      (if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.2.citems =
        CA ++ (Le.map (r.slRR d)).map Sum.inl ++ .inr (r.graph.sbCname (r.graph.R d)) ::
          ((r.slSegR d).map (r.slRR d)).map Sum.inl ∧
      LeftEnd c₁ CA ∧ (∀ it ∈ Le, it ∈ r.allItems) ∧ ∀ it ∈ r.slSegR d, it ∈ r.allItems := by
  have hS := slShape_of_denotes hd hu hI ha
  have hFS := slFaceShape_of_denotes hd hu hI ha hfin
  have hcnt := sl_hub_counts hd hu ha
  obtain ⟨y, hy, hcol, hyd⟩ := leafAt_of_applies hd ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, -, hN, -⟩, -⟩ := hd'
  have eL : ∀ z, (e (st.S.left z)).val = r.graph.L (e z) := hL
  have eR : ∀ z, (e (st.S.right z)).val = r.graph.R (e z) := hR
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hLinv : ∀ z, r.graph.sbLinv (e z).val = (e (st.S.left⁻¹ z)).val := fun z => by
    show r.graph.Lpre (e z) = _
    rw [Lpre_enum r.graph e hL hR]
  set b := r.sbKeyBound
  set P := st.S.right y with hP
  set Rx := st.S.left⁻¹ (st.S.left⁻¹ P) with hRx
  obtain ⟨u, hu', hPu, tr, htr, S₁, G, c₁, hhead, hw₁, hD₁, hD₂⟩ := sl_hub_runs hd hu hI hs hFS hy hyd
  -- the hub's tree in the record
  have hfP : SymPlGH.Decision.Even.Open.facePerm st.S y = st.S.left P := rfl
  obtain ⟨hlt, v, hv, hLPv, hroot, hMv⟩ := sb_findIdx_spec hd hu (st.S.left P)
  have hcycu : IsCycleList st.S.left⁻¹ (u.root :: u.ds) :=
    hu.records.vertCycle (u.root, u.ds) (List.mem_map_of_mem hu')
  have hLPu : st.S.left P ∈ u.root :: u.ds := uinv_mem_vert_of_sameCycle hu hu'
    ((Equiv.Perm.sameCycle_inv.mp (hcycu.sameCycle_of_mem List.mem_cons_self hPu)).trans ⟨1, by rw [zpow_one]⟩)
  have hvu : v = u := uinv_vert_unique hu hv hu' hLPv hLPu
  subst hvu
  have hFd : (e (st.S.left P)).val = r.graph.F d := by rw [← hfP, hF, hyd]
  set ih := if r.graph.slSide d then (r.sbParts d).ix else (r.sbParts d).iy with hih
  have hidx : r.vertexTrees.findIdx (fun w => decide (r.graph.SameCycle r.graph.L w.1 (e (st.S.left P)))) = ih := by
    rw [hFd, hih]
    cases hsd : r.graph.slSide d
    · show _ = r.vertexTrees.findIdx fun w => decide (r.graph.SameCycle r.graph.L w.1 (r.graph.sbE₂ d))
      unfold DartCode.sbE₂ DartCode.sbE₁
      rw [show r.graph.shore.getD d false = false from hsd]; rfl
    · show _ = r.vertexTrees.findIdx fun w => decide (r.graph.SameCycle r.graph.L w.1 (r.graph.sbE₁ d))
      unfold DartCode.sbE₁
      rw [show r.graph.shore.getD d false = true from hsd]; rfl
  rw [hidx] at hlt hroot hMv
  have hnd₀ := vertexTrees_fst_nodup hd hu
  have hmemh : r.vertexTrees.getD ih (0, .equality .nil) ∈ r.vertexTrees := by
    rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
  have hvh : r.vertexTrees.getD ih (0, .equality .nil) = ((e v.root).val, tr) :=
    eq_of_fst_nodup hnd₀ hmemh htr hroot.symm
  have hcn : tr.cornerNames.Nodup := by
    have hl := hMv.1.1
    rw [hvh] at hl
    have h1 : tr.cornerNames = v.tree.leaves := by
      rw [← RTree.leaves_toCTree r.program nm, CTree.leaves_eq_items, CTree.leaves_eq_items, ← hl]
    rw [h1]
    exact (List.nodup_flatMap.mp hu.leaves_nodup).1 v hv
  have hkn : tr.keys.Nodup :=
    (List.nodup_flatMap.mp hI.keysNodup).1 tr (List.mem_append_left _ (List.mem_map.mpr ⟨_, htr, rfl⟩))
  have hkeys : ∀ {c₁ c₂ : Option ℕ} {G : List RItem}, Delim c₁ c₂ G tr.citems → ∀ it ∈ G, it.key ∈ tr.keys := by
    intro c₁ c₂ G hD it hit
    obtain ⟨CA, CB, hc, -, -⟩ := hD
    exact RTree.citems_key tr it (by rw [hc]; simp [hit])
  have hk₁ := hkeys hD₁
  have hk₂ := hkeys hD₂
  -- black corners and names
  have hPb : st.black P = true := by rw [hP, OState.black_right]; exact hcol
  have hRxb : st.black Rx = true := by rw [hRx, OState.black_leftInv, OState.black_leftInv, hPb]; rfl
  have hcP : st.cname P = r.graph.sbCname (r.graph.R d) := by rw [hN _ hPb, hP, eR, hyd]; rfl
  have heRx : (e Rx).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.R d)) := by
    rw [hRx, ← hLinv, ← hLinv, hP, eR, hyd]
  have hcRx : st.cname Rx = r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.R d))) := by
    rw [hN _ hRxb, ← heRx]; rfl
  have hneRx : P ≠ Rx := by
    intro h
    have e1 : st.S.left (st.S.left Rx) = P := by rw [hRx]; simp
    rw [← h] at e1
    have h3 : r.graph.L (r.graph.L (r.graph.R d)) = r.graph.R d := by
      have := congrArg (fun z => (e z).val) e1
      simp only [eL] at this
      rwa [hP, eR, hyd] at this
    unfold DartCode.slFinal at hfin
    simp [h3] at hfin
  have hcne : st.cname P ≠ st.cname Rx := fun h => hneRx (hu.cname_inj _ _ hPb hRxb h)
  -- the graft corner is the hub's corner in the bigon
  have hQ : (if r.graph.slSide d then r.graph.sbP d else r.graph.sbQ d) = r.graph.R d := by
    cases hsd : r.graph.slSide d
    · show r.graph.R (r.graph.sbE₁ d) = _
      unfold DartCode.sbE₁; rw [show r.graph.shore.getD d false = false from hsd]; rfl
    · show r.graph.R (r.graph.sbE₂ d) = _
      unfold DartCode.sbE₂ DartCode.sbE₁
      rw [show r.graph.shore.getD d false = true from hsd, _root_.if_pos rfl]
      have hFF : r.graph.F (r.graph.F d) = d := by
        show r.graph.L (r.graph.R (r.graph.F d)) = d
        rw [hFS.RF]; exact ha.2.1
      simp [hFF]
  have hvhdef : (if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy) = sbRerootAt r.graph b
      (r.vertexTrees.getD ih (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.R d))) := by
    rw [← hQ, hih]; split <;> rfl
  have hcntP : (if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.2.cornerNames.count
      (r.graph.sbCname (r.graph.R d)) = 1 := by
    have hcx : r.graph.slClosedX d = false ∨ r.graph.slSide d = false := by
      cases hsd : r.graph.slSide d
      · exact Or.inr rfl
      · left; unfold DartCode.slClosedX; rw [hsd, hfin]; rfl
    cases hsd : r.graph.slSide d
    · have hcy : r.graph.slClosedY d = false := by unfold DartCode.slClosedY; rw [hsd, hfin]; rfl
      have := hcnt.2 hcy
      simp only [Bool.false_eq_true, ite_false]
      rw [← hQ, hsd] at *; simpa using this
    · have hcx' : r.graph.slClosedX d = false := by unfold DartCode.slClosedX; rw [hsd, hfin]; rfl
      have := hcnt.1 hcx'
      simp only [ite_true]
      rw [← hQ, hsd] at *; simpa using this
  have hrootH : (r.vertexTrees.getD ih (0, .equality .nil)).1 ≠ r.graph.sbLinv (r.graph.sbLinv (r.graph.R d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.R d))) ∈
        (r.vertexTrees.getD ih (0, .equality .nil)).2.cornerNames := by
    have hX := hS.rootX
    have hY := hS.rootY
    cases hsd : r.graph.slSide d
    · rw [hih, hsd]; simp only [Bool.false_eq_true, ite_false]
      have e1 : r.graph.sbQ d = r.graph.R d := by have := hQ; rw [hsd] at this; simpa using this
      rw [e1] at hY; exact hY
    · rw [hih, hsd]; simp only [ite_true]
      have e1 : r.graph.sbP d = r.graph.R d := by have := hQ; rw [hsd] at this; simpa using this
      rw [e1] at hX; exact hX
  rw [hvhdef, hvh] at hcntP ⊢
  rw [hvh] at hrootH
  have hcntC : ∀ T : RTree, T.cornerNames.count (r.graph.sbCname (r.graph.R d)) = 1 →
      (T.citems.filterMap fun x => x.getRight?).count (r.graph.sbCname (r.graph.R d)) = 1 := fun T h => by
    rw [RTree.citems_corners]; exact h
  -- the re-keying of the hub's items
  have hhubtree : (if r.graph.slSide d then r.sbX d else r.sbY d) = tr := by
    have : (if r.graph.slSide d then r.sbX d else r.sbY d) = (r.vertexTrees.getD ih (0, .equality .nil)).2 := by
      rw [hih]; unfold Record.sbX Record.sbY; split <;> rfl
    rw [this, hvh]
  have hrrE : ∀ L : List RItem, (∀ it ∈ L, it.key ∈ tr.keys) → L.map (r.slRR d) =
      L.map fun it => it.reroot b (sbRerootAt r.graph b ((e v.root).val, tr)
        (r.graph.sbLinv (r.graph.sbLinv (r.graph.R d)))).2 := by
    intro L hL
    refine List.map_congr_left fun it hit => ?_
    rw [sl_rr_hub hI hS (by rw [hhubtree]; exact hL it hit), hvhdef, hvh]
  have hall : ∀ it ∈ G ++ r.slSegR d, it ∈ r.allItems := by
    intro it hit
    have hentry : ∀ l ∈ r.slEn d, ∀ x ∈ l, x ∈ r.allItems := by
      intro l hl x hx
      have hl' : l ∈ (r.slW d).2.1 := List.mem_rotate.mp hl
      exact List.mem_flatMap.mpr ⟨_, hFS.W_mem, List.mem_flatten.mpr ⟨l, hl', hx⟩⟩
    have h3 := Record.sl_en_length hI d hFS
    rcases List.mem_append.mp hit with h | h
    · have hmem : (r.slEn d).headD [] ∈ r.slEn d := by
        cases h0 : r.slEn d with
        | nil => rw [h0] at h3; simp at h3
        | cons a l => simp
      refine hentry _ hmem it ?_
      rw [hhead]; exact List.mem_append_right _ h
    · unfold Record.slSegR at h
      exact hentry _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _) it
        (List.mem_of_mem_drop h)
  refine ⟨S₁, G, ?_⟩
  rw [hrrE G hk₁, hrrE _ hk₂]
  by_cases hr : v.root = Rx
  · -- no re-rooting
    have hr' : (e v.root).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.R d)) := by rw [hr, heRx]
    have hRP : v.root ≠ P := fun h => hneRx (h.symm.trans hr)
    simp only [sbRerootAt, hr', if_true] at hcntP ⊢
    rw [if_neg hRP, if_pos hr, hcP] at hD₂
    rw [if_neg hRP, hcP] at hD₁
    obtain ⟨CA, hCA, hLE⟩ := delim_join hD₁ hD₂ (hcntC tr hcntP)
    have hid : ∀ L : List RItem, (L.map fun it => it.reroot b []) = L := fun L => by
      simp [RItem.reroot]
    refine ⟨CA, c₁, hhead, hw₁, ?_, hLE, fun it h => hall it (List.mem_append_left _ h),
      fun it h => hall it (List.mem_append_right _ h)⟩
    rw [hid, hid, hCA]
  · -- re-rooted at the corner of the new root
    have hr' : (e v.root).val ≠ r.graph.sbLinv (r.graph.sbLinv (r.graph.R d)) := fun h => hr (by
      apply e.injective; apply Fin.ext; rw [h, heRx])
    have hk := hrootH hr'
    simp only [sbRerootAt, hr', if_false] at hcntP ⊢
    set k := r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.R d))) with hkdef
    set c₀ := r.graph.sbCname (e v.root).val with hc₀
    rw [if_neg hr, hcRx] at hD₂
    have h₂ := Delim.rerootIn b k c₀ tr hk hkn hcn hD₂
    have h₁ := Delim.rerootIn b k c₀ tr hk hkn hcn hD₁
    have hcPk : r.graph.sbCname (r.graph.R d) ≠ k := fun h => hcne (hcP.trans (h.trans hcRx.symm))
    have hend : ∀ o : Option ℕ, o = (if v.root = P then none else some (st.cname P)) →
        rerootLeft k c₀ o = some (r.graph.sbCname (r.graph.R d)) ∧
          rerootRight k c₀ o = some (r.graph.sbCname (r.graph.R d)) := by
      intro o ho
      by_cases hRP : v.root = P
      · rw [if_pos hRP] at ho
        subst ho
        have : c₀ = r.graph.sbCname (r.graph.R d) := by
          rw [hc₀, hRP, hP, eR, hyd]
        refine ⟨?_, ?_⟩ <;> simp only [rerootLeft, rerootRight, this]
      · rw [if_neg hRP, hcP] at ho
        subst ho
        refine ⟨?_, ?_⟩ <;> simp [rerootLeft, rerootRight, hcPk]
    rw [(hend _ rfl).1] at h₂
    rw [(hend _ rfl).2] at h₁
    have hnone : rerootRight k c₀ (some k) = none := by simp [rerootRight]
    rw [hnone] at h₂
    obtain ⟨CA, hCA, hLE⟩ := delim_join h₁ h₂ (hcntC _ hcntP)
    exact ⟨CA, _, hhead, hw₁, hCA, hLE, fun it h => hall it (List.mem_append_left _ h),
      fun it h => hall it (List.mem_append_right _ h)⟩

end Graft

end SymPlGH.Paper.Section14Record
