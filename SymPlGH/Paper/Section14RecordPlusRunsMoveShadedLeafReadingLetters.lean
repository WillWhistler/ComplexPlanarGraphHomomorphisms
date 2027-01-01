module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafMergedLegs
public import SymPlGH.Paper.Section14RecordMoveShadedLeafMergedEntries
public import SymPlGH.Paper.Section14RecordMoveShadedFacesReadingLetters

/-!
# The letters of the merged reading of the shaded doubled leaf, item by item (proof of Lemma 14.23)

Away from the final digon, every item of the merged reading before the normal forms reads, with its legs after the
move, the letters of its string (`SlAt.reading₀_letters`): an old item of `W`, re-keyed, reads its old legs, which
are no legs of the hanging trees of the bigon (`sl_entry_legs_off_JI`, `sl_reading₀_old_letters`), and an item of
the graft at the hub reads the letters of its string as the grafts of the shaded bigon do (`Record.sl_graft_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

variable {K : RecordKit} {r : Record}

/-- **An old item reads its old string** on any extension of the program of the record. -/
theorem itemWordBy_old_sl (hI : RunInv K r) {ws' : WordProgram} (hws : ∃ m, ws' = r.program ++ m) {it : RItem}
    (hk : it.key < r.sbKeyBound) (hn : it.node < r.program.length) : itemWordBy ws' r.sbInv it = r.itemWord it := by
  rw [Record.itemWord_by]
  obtain ⟨more, rfl⟩ := hws
  have h2 : r.sbInv it.key = r.passOf it.key := by unfold Record.sbInv; rw [if_pos hk]
  rcases it with ⟨key, _ | _ | _, node⟩ <;>
    simp only [itemWordBy, h2, crossWord_append_prog r.program more hn, WordProgram.word_append _ _ hn] at *

/-- **An item of a hanging tree of the bigon reads its string** on any extension of the program of the record, under
a naming that agrees below the key bound with the naming before the normal forms, when the renaming of the moved
trees keeps the letters. -/
theorem hang_letters_sl (hI : RunInv K r) (d : ℕ) (nm : Naming) (zpx zpy zLx zLy : List ℕ) (ltr : ℕ → Letter)
    (hold : ∀ it ∈ r.rtrees.flatMap RTree.ritems, (it.legs r.program nm).map ltr = r.itemWord it)
    (hσ : ∀ n, ltr (sbσ r d nm zpy zLx n) = ltr n) {ws' : WordProgram} {nm' : Naming}
    (hws : ∃ m, ws' = r.program ++ m) (hnm : ∀ κ < r.sbKeyBound, nm' κ = sbNaming₀ r d nm zpx zpy zLx zLy κ)
    {f : Bool × RTree} (hf : f ∈ (r.sbParts d).J ++ (r.sbParts d).I) {it : RItem} (hit : it ∈ f.2.ritems) :
    (it.legs ws' nm').map ltr = itemWordBy ws' r.sbInv it := by
  have hfine := Record.sb_JI_fine hI d f hf
  obtain ⟨hk, hn⟩ := hfine.ritems it hit
  have hrt : f.2 ∈ r.rtrees := by
    unfold Record.rtrees
    refine List.mem_append_right _ ?_
    rcases List.mem_append.mp hf with h | h
    · exact r.mem_stretchTrees_lookup _ f h
    · exact r.mem_stretchTrees_lookup _ f h
  obtain ⟨more, hmore⟩ := hws
  have hlegs : it.legs ws' nm' = (it.legs r.program nm).map (sbσ r d nm zpy zLx) := by
    rw [RItem.legs_congr (ws := r.program) (nm := renameNaming (sbσ r d nm zpy zLx) nm) it ?_ ?_]
    · simp only [RItem.legs, names_rename]
    · rw [hnm _ hk, sbNaming₀_lt_b r d nm zpx zpy zLx zLy hk]
    · rw [hmore]; exact WordProgram.word_append _ _ hn
  rw [hlegs, List.map_map, show (ltr ∘ sbσ r d nm zpy zLx) = ltr from funext hσ,
    hold it (List.mem_flatMap.mpr ⟨f.2, hrt, hit⟩), itemWordBy_old_sl hI ⟨more, hmore⟩ hk hn]

/-- **The items of the grafts read their strings** on any extension of the program of the grafted trees, under a
naming that agrees below the first fresh key with the naming before the normal forms, when the hanging trees and
the new legs of the grafts read the letters of the library's grafts. -/
theorem sl_graft_letters (hI : RunInv K r) (d : ℕ) (nm : Naming) (zpx zpy zLx zLy : List ℕ) (ltr : ℕ → Letter)
    {Kt : OpenKit} {FJ FI : List (Bool × CTree)} (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI)
    (hFr : ∀ F ∈ FJ ++ FI, F.2.legs.map ltr = F.2.word (Kt.strand F.1))
    (hpy : zpy.map ltr = fringeWord (FI.map (toFringe Kt)))
    (hpx : zpx.map ltr = (fringeWord (FI.map (toFringe Kt))).map flipLetter)
    (hLx : zLx.map ltr = lWord ((FJ ++ FI).map (toFringe Kt)))
    (hLy : zLy.map ltr = (lWord ((FJ ++ FI).map (toFringe Kt))).map flipLetter)
    (hold : ∀ it ∈ r.rtrees.flatMap RTree.ritems, (it.legs r.program nm).map ltr = r.itemWord it)
    {ws' : WordProgram} {nm' : Naming} (hws : ∃ m, ws' = (r.sbParts d).sLL.2 ++ m)
    (hnm : ∀ κ < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length,
      nm' κ = sbNaming₀ r d nm zpx zpy zLx zLy κ) :
    (∀ it ∈ (r.sbParts d).xg.ritems, (it.legs ws' nm').map ltr = itemWordBy ws' r.sbInv it) ∧
      ∀ it ∈ (r.sbParts d).yg.ritems, (it.legs ws' nm').map ltr = itemWordBy ws' r.sbInv it := by
  have hwsP : ∃ m, ws' = r.program ++ m := by
    obtain ⟨m, hm⟩ := hws
    obtain ⟨m₀, e₀⟩ := (Record.sb_sLL_spec hI d).1
    exact ⟨m₀ ++ m, by rw [hm, e₀, List.append_assoc]⟩
  have hTr := FrMatch.letters H.fr hFr
  have hread : (intervalLegs (FI)).map ltr = fringeWord ((FI).map (toFringe Kt)) := by
    rw [fringeWord_map_toFringe]
    unfold intervalLegs
    rw [List.map_flatMap]
    exact List.flatMap_congr fun F hF => hFr F (List.mem_append_right _ hF)
  have hSI : (stretchLegs r.program nm (r.sbParts d).I).map ltr = zpy.map ltr := by
    rw [hpy, ← H.frI.legs, hread]
  have hSL : (stretchLegs r.program nm (leftTrees ((r.sbParts d).J ++ (r.sbParts d).I))).map ltr =
      zLx.map ltr := by
    rw [hLx, lWord_map_toFringe, ← H.fr.lLegs]
    unfold lLegs intervalLegs
    rw [List.map_flatMap]
    refine List.flatMap_congr fun F hF => ?_
    obtain ⟨hm, hsF⟩ := List.mem_filter.mp hF
    have h1 : F.1 = false := by simpa using hsF
    rw [hFr F hm, h1]
  have hσ := sbσ_letters r d nm zpy zLx ltr hSL hSI
  have hang : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ it ∈ f.2.ritems,
      (it.legs ws' nm').map ltr = itemWordBy ws' r.sbInv it :=
    fun f hf it hit => hang_letters_sl hI d nm zpx zpy zLx zLy ltr hold hσ hwsP
      (fun κ hκ => hnm κ (by omega)) hf hit
  obtain ⟨more, hmore⟩ := hws
  -- the graft at `P_x`
  have hxg : ∀ it ∈ (r.sbParts d).xg.ritems,
      (it.legs ws' nm').map ltr = itemWordBy ws' r.sbInv it := by
    intro it hit
    rw [sbParts_xg] at hit
    rcases xgR_ritems_cases _ _ _ it hit with ⟨q, hq, hit'⟩ | ⟨f, hf, h⟩
    · have hIne : (r.sbParts d).I ≠ [] := fun h0 => by
        rw [(sbI_node r d H.backward H.hang).1 h0] at hq; cases hq
      obtain ⟨P, hP, hw⟩ := (sbI_node r d H.backward H.hang).2 hIne
      rw [hP] at hq
      have hPq := Option.some.inj hq
      subst hPq
      obtain ⟨-, -, hPb⟩ := Record.sb_sI_spec hI d
      obtain ⟨-, -, ⟨m₃, e₃⟩, -⟩ := Record.sb_sLL_spec hI d
      have hPl : P < (r.sbParts d).sLL.2.length := by
        rw [e₃, List.length_append]; have := hPb P hP; omega
      have hWI : fringeWord ((FI).map (toFringe Kt)) =
          itemsString r.program (stretchContour (r.sbParts d).I) :=
        H.frI.fringeWord fun f hf => H.readout f (List.mem_append_right _ hf)
      have hlenI := length_fringeWord_wf Kt (FI) fun f hf => H.wf f (List.mem_append_right _ hf)
      have hW : ws'.word P = fringeWord ((FI).map (toFringe Kt)) := by
        rw [hmore, WordProgram.word_append _ _ hPl, hw, hWI]
      have hN : nm' (2 * r.sbKeyBound) =
          sbNaming₀ r d nm zpx zpy zLx zLy (2 * r.sbKeyBound) :=
        hnm _ (by omega)
      have hinv := Record.sbInv_of_ge r (le_refl (2 * r.sbKeyBound))
      rcases hit' with rfl | rfl
      · show (names (nm') (2 * r.sbKeyBound) nearSide 0
            (ws'.word P).length).map ltr =
          itemWordBy ws' r.sbInv ⟨2 * r.sbKeyBound, some false, P⟩
        rw [names_key_congr hN, hW, names_of_getD _ _ _ _ _ hlenI.symm fun i => by
          rw [sbNaming₀_x_near, H.frI.legs], hread]
        simp only [itemWordBy, hinv, crossWord, if_true, hW, dualWord_dualWord_sb]
      · show (names (nm') (2 * r.sbKeyBound) farSide 0
            (ws'.word P).length).map ltr =
          itemWordBy ws' r.sbInv ⟨2 * r.sbKeyBound, some true, P⟩
        rw [names_key_congr hN, hW, names_of_getD _ _ _ _ _ (by rw [List.length_reverse, H.lzpx, hlenI])
          fun i => sbNaming₀_x_far r d nm _ _ _ _ i, List.map_reverse, hpx]
        simp only [itemWordBy, hinv, crossWord, if_true, hW, dualWord_eq_map_flip]
    · exact hang f hf it h
  -- the graft at `Q_y`
  have hyg : ∀ it ∈ (r.sbParts d).yg.ritems,
      (it.legs ws' nm').map ltr = itemWordBy ws' r.sbInv it := by
    intro it hit
    obtain ⟨hk, hn⟩ := (Record.sb_yg_fine hI d).ritems it hit
    rw [sbParts_yg] at hit
    obtain ⟨more₀, e₀'⟩ := sbProgram_grow₀ r d H.backward H.hang
    have hT : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I,
        f.2.toCTree (r.sbParts d).sLL.2 nm = f.2.toCTree r.program nm := fun f hf => by
      rw [e₀']; exact sb_toCTree_grow r H.backward more₀ nm f.2 (H.hang.below f hf)
    have hSLc : ∀ fs : List (Bool × RTree), (∀ f ∈ fs, f ∈ (r.sbParts d).J ++ (r.sbParts d).I) →
        (fs.flatMap fun f => (f.2.toCTree (r.sbParts d).sLL.2 nm).legs) = stretchLegs r.program nm fs := by
      intro fs hfs
      unfold stretchLegs
      exact List.flatMap_congr fun f hf => by rw [hT f (hfs f hf)]
    obtain ⟨hlenL, -⟩ := sbLeft_nodes r d H.backward H.hang
    have hz : (stretchLegs r.program nm (r.sbParts d).J ++ zpy).map ltr =
        (((r.sbParts d).J ++ (r.sbParts d).I).flatMap fun f => (f.2.toCTree (r.sbParts d).sLL.2 nm).legs).map
          ltr := by
      rw [hSLc _ fun f hf => hf, stretchLegs_append, List.map_append, List.map_append, hSI]
    have hL : zLy.map ltr = (((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).flatMap
        fun f => (f.2.toCTree (r.sbParts d).sLL.2 nm).legs).map ltr).map flipLetter := by
      rw [hLy, ← hLx, ← hSL, hSLc _ fun f hf => (List.mem_filter.mp hf).1]
      rfl
    have hlen : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤
        ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i).length := by
      rw [List.length_map, List.length_range, hlenL]
      exact le_refl _
    rcases ygR_new_letters Kt (r.sbParts d).sLL.2 nm (sbNaming₀ r d nm zpx zpy zLx zLy) ltr _ _ _ _ _
        H.ygOK hlen (fun f hf => by rw [hT f hf]; exact hTr f hf) hz hL it hit with ⟨f, hf, h⟩ | ⟨hkey, h⟩
    · exact hang f hf it h
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp hkey
      obtain ⟨-, -, -, ⟨m₄, e₄⟩⟩ := Record.sb_sLL_spec hI d
      have hnl : it.node < (r.sbParts d).sLL.2.length := by rw [e₄, List.length_append]; omega
      have hw : ws'.word it.node = (r.sbParts d).sLL.2.word it.node := by
        rw [hmore]; exact WordProgram.word_append _ _ hnl
      rw [RItem.legs_congr (ws := (r.sbParts d).sLL.2) (nm := sbNaming₀ r d nm zpx zpy zLx zLy) it
        (hnm _ hk) hw, h]
      exact (itemWordBy_congr it hw (Record.sbInv_of_ge r (by omega))).symm
  exact ⟨hxg, hyg⟩

end Record

section Old

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **An entry at a dart other than `R d`, `L d` and the dart after `L d` reads no leg of a hanging tree of the
bigon.** -/
theorem sl_entry_legs_off_JI (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false)
    {j : ℕ}
    (hj : j < r.faces.length) {k : ℕ} (hk : k < (r.faces[j]).2.1.length)
    (hW₀ : ∀ hk' : k < (r.faces[j]).1.length, (r.faces[j]).1[k] ≠ r.graph.R d ∧ (r.faces[j]).1[k] ≠ r.graph.L d ∧
      (r.faces[j]).1[k] ≠ r.graph.F (r.graph.L d)) :
    ∀ n ∈ readingLegs r.program nm (r.faces[j]).2.1[k],
      n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) := by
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
  have hallS : ∀ x ∈ r.stretchItems (e (st.S.right w)).val, x ∈ r.allItems := fun x hx =>
    hall x (by rw [hEf]; exact List.mem_append_left _ hx)
  have hallG : ∀ x ∈ G, x ∈ r.allItems := fun x hx => hall x (by rw [hEf]; exact List.mem_append_right _ hx)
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
  intro n hn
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

/-- **The old items of the merged reading, re-keyed, read their strings** with their legs after the move: the items
of `ρ` and of the white corner `S_h` of the hub. -/
theorem sl_reading₀_old_letters (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false)
    (zpx zpy zLx zLy : List ℕ) :
    ∀ it ∈ r.slRho d ++ r.slSegR d,
      ((r.slRR d it).legs (r.slProgram d) (slNaming r d nm zpx zpy zLx zLy)).map st.ltr = r.slVf d (r.slRR d it) := by
  have hS := slShape_of_denotes hd hu hI ha
  have hFS := slFaceShape_of_denotes hd hu hI ha hfin
  obtain ⟨hRR, hFc⟩ := sb_RR_of_denotes (K := K) hd
  have hdc : d < r.graph.count := ha.1
  have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hFS.RF, (hRR _ (hFc d hdc)).2]
  -- an old item whose legs are no legs of the hanging trees of the bigon
  have old : ∀ it, it ∈ r.allItems →
      (∀ n ∈ it.legs r.program nm, n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) →
      ((r.slRR d it).legs (r.slProgram d) (slNaming r d nm zpx zpy zLx zLy)).map st.ltr =
        r.slVf d (r.slRR d it) := by
    intro it hall hσ
    have h1 := Record.sl_old_legs (ws' := r.slProgram d) hI d nm zpx zpy zLx zLy ⟨[], by simp⟩ [it]
        (by simpa using hall) fun n hn => by
      refine hσ n ?_
      simpa [readingLegs] using hn
    simp only [readingLegs, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at h1
    rw [h1, Denotes.allItems_letters hd.denotes hu hI it hall, Record.sl_Vf_rr hI d hall,
      Record.sl_flag_word hI d (Record.item_node_lt hI hall)]
  obtain ⟨y, hy, -, hyd⟩ := leafAt_of_applies hd ha
  obtain ⟨u, hu', -, tr, htr, S₁, G₀, c₁, hhead, ⟨w, hw, hwW, hwR, hwL⟩, hG₀, hSR⟩ :=
    sl_hub_runs hd hu hI hs hFS hy hyd
  have h3 := Record.sl_en_length hI d hFS
  have hheadW : (r.slEn d).headD [] ∈ (r.slW d).2.1 := by
    have hmem : (r.slEn d).headD [] ∈ r.slEn d := by
      cases h0 : r.slEn d with
      | nil => rw [h0] at h3; simp at h3
      | cons a l => simp
    exact List.mem_rotate.mp hmem
  have hallW : ∀ l ∈ (r.slW d).2.1, ∀ it ∈ l, it ∈ r.allItems := fun l hl it hit =>
    List.mem_flatMap.mpr ⟨_, hFS.W_mem, List.mem_flatten.mpr ⟨l, hl, hit⟩⟩
  have hvtree : ∀ {c₁ c₂ : Option ℕ} {G : List RItem}, Delim c₁ c₂ G tr.citems → ∀ it ∈ G,
      ∀ n ∈ it.legs r.program nm, n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) := by
    intro c₁ c₂ G hG it hit n hn
    refine vertex_legs_not_JI hd hu hI hS htr ?_
    have hit' : it ∈ tr.ritems := by
      rw [RTree.ritems_eq]
      exact List.mem_filterMap.mpr ⟨_, mem_of_mem_runs (Delim.mem_runs hG) hit, rfl⟩
    exact List.mem_flatMap.mpr ⟨it, hit', hn⟩
  -- the kept stretch of the first entry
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
  have hS₁ : ∀ it ∈ S₁, ∀ n ∈ it.legs r.program nm,
      n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) := by
    intro it hit n hn
    rw [hw] at hit
    unfold Record.stretchItems at hit
    cases hl : r.stretches.lookup (r.graph.R w) with
    | none => rw [hl] at hit; simp at hit
    | some l =>
      rw [hl] at hit
      obtain ⟨g, hg, hitg⟩ := List.mem_flatMap.mp hit
      exact kept_legs_not_JI hd hu hI hS (mem_of_lookup' hl) hyk hg (List.mem_flatMap.mpr ⟨it, hitg, hn⟩)
  intro it hit
  rcases List.mem_append.mp hit with hit | hit
  · rw [Record.sl_rho_split hI hFS] at hit
    rcases List.mem_append.mp hit with hit | hit
    · obtain ⟨l, hl, hitl⟩ := List.mem_flatten.mp hit
      have hl' := List.mem_reverse.mp hl
      obtain ⟨k, hk, hkl, hW₀⟩ := sl_mid_entry hd hu hI hFS hl'
      have hoff := sl_entry_legs_off_JI hd hu hI hs ha hfin hFS.W_lt hk hW₀
      rw [hkl] at hoff
      have hlW : l ∈ (r.slW d).2.1 := List.mem_rotate.mp
        (List.mem_of_mem_drop (List.dropLast_subset _ (List.dropLast_subset _ hl')))
      refine old it (hallW l hlW it hitl) fun n hn => hoff n ?_
      exact List.mem_flatMap.mpr ⟨it, hitl, hn⟩
    · have hall := hallW _ hheadW it hit
      rw [hhead] at hit
      rcases List.mem_append.mp hit with hit | hit
      · exact old it hall (hS₁ it hit)
      · exact old it hall (hvtree hG₀ it hit)
  · have hall : it ∈ r.allItems := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hRa⟩ := sl_graft_entry hd hu hI hs ha hfin
      exact hRa it hit
    exact old it hall (hvtree hSR it hit)

end Old

/-- The letters of the normalized lifted state of a case of the shaded doubled leaf are those of the state. -/
theorem SLCase.Valid.S₀_ltr {Kt : OpenKit} {D : Type} [Fintype D] [DecidableEq D] {st : OState D} {c y : D}
    {k : SLCase D} (h : SLCase.Valid Kt st c y k) : k.S₀.ltr = st.ltr := by
  cases h <;> rfl

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The items of the merged reading before the normal forms of the shaded doubled leaf read their strings**, away
from the final digon: with its legs after the move, every item reads, by the letters of the state, its string on the
program of the normal forms. -/
theorem reading₀_letters (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) :
    ∀ it ∈ r.slReading₀ d,
      (it.legs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)).map st.ltr = r.slVf d it := by
  have hrun := h.run
  have hFS := slFaceShape_of_denotes h.den h.uinv hrun h.applies hf
  have hold := Denotes.rtrees_letters h.den.denotes h.uinv hrun
  -- the graft at the hub
  have H := h.slGraftIn
  have inv := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
  have fresh := SLCase.Valid.fresh h.valid
  have hltr := SLCase.Valid.S₀_ltr h.valid
  have hFr : ∀ F ∈ k.S₀.bbJ k.pl ++ k.S₀.bbI k.pl, F.2.legs.map st.ltr = F.2.word (Kt.strand F.1) := by
    intro F hF
    rcases List.mem_append.mp hF with h' | h'
    · have h₀ := (inv.fringe_ok _ F h').2.2.1.symm
      rwa [OState.legWord, hltr] at h₀
    · have h₀ := (inv.fringe_ok _ F h').2.2.1.symm
      rwa [OState.legWord, hltr] at h₀
  have hws : ∃ m, r.slProgram d = (r.sbParts d).sLL.2 ++ m := by
    obtain ⟨a, ea⟩ := (Record.sl_norm_x hrun d shadedKit₀ false).grow
    obtain ⟨b, eb⟩ := (Record.sl_norm_y hrun d shadedKit₀ false).grow
    exact ⟨a ++ b, by show (r.slParts d).ny.2.1.1 = _; rw [eb, ea, List.append_assoc]⟩
  obtain ⟨hxg, hyg⟩ := Record.sl_graft_letters hrun d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy st.ltr H hFr
    (hltr ▸ fresh.letters_py) (hltr ▸ fresh.letters_px) (hltr ▸ fresh.letters_Lx) (hltr ▸ fresh.letters_Ly) hold hws
    fun κ hκ =>
      sl_naming_low_keep (hI := hrun) (d := d) (nm := nm) (zpx := k.pl.zpx) (zpy := k.pl.zpy) (zLx := k.pl.zLx)
        (zLy := k.pl.zLy) hκ
  have hgh : ∀ it ∈ (r.slGh d).ritems,
      (it.legs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)).map st.ltr = r.slVf d it := by
    intro it hit
    unfold Record.slGh at hit
    split at hit
    · exact hxg it hit
    · exact hyg it hit
  have hrr : ∀ it ∈ (r.slGh d).ritems, r.slRR d it = it := by
    intro it hit
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hit
    have e₁ := congrArg (fun l => l[i]?) (Record.sl_gh_rr hrun d)
    simpa [List.getElem?_map, hi] using e₁
  have hold' := sl_reading₀_old_letters h.den h.uinv hrun h.stageInv h.applies hf k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy
  rw [Record.sl_reading₀_eq hrun d hFS]
  intro it hit
  obtain ⟨it₀, h0, rfl⟩ := List.mem_map.mp hit
  rcases List.mem_append.mp h0 with h0 | h0
  · rcases List.mem_append.mp h0 with h0 | h0
    · exact hold' it₀ (List.mem_append_left _ h0)
    · rw [hrr it₀ h0]; exact hgh it₀ h0
  · exact hold' it₀ (List.mem_append_right _ h0)

end SlAt

end SymPlGH.Paper.Section14Record
