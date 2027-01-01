module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassLeaves
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeOld
public import SymPlGH.Paper.Section14RecordPlusRunsFormChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivMapTop
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupPortCovers
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivPieces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivPiecesRuns

/-!
# A pass by a new crossing keeps the runs of the stored forms (Theorem 14.10, `Clearing`; Lemma 14.23)

The forms of the record before the pass other than that of the content of the face of `k` keep their runs in the
record after the pass (`Record.formRuns_lift_sep`). The new form of the content of the face of `k` has the chains of
cups on the map and on the node of the old form; its runs follow those of the old form in the grown record
(`formRunsE_chainE`), the placed cups having no occurrence of a shared leaf. So the pass keeps the runs of the stored
forms (`passRec_formsRun_fresh`), and it keeps the invariant of the expansion and the cover of the faces
(`plusInvCover_passRec_fresh`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-- **Appending expressions keeps the nodes below the contents and the maps visited once each.** -/
theorem belowSep_of_append {s s' : Record} {new : List ENode} (hp : s'.faces = s.faces) (hfm : s'.forms = s.forms)
    (he : s'.exprs = s.exprs ++ new) (hB : s.ExprsBackward) (hc : ∀ f ∈ s.faces, f.2.2 < s.exprs.length)
    (hm : ∀ fm ∈ s.forms, fm.map < s.exprs.length) (h : s.BelowSep) : s'.BelowSep := by
  have hlen : s.exprs.length ≤ s'.exprs.length := by rw [he]; simp
  have hb : ∀ u, u < s.exprs.length → s'.below (s'.exprs.length + 1) u = s.below (s.exprs.length + 1) u := by
    intro u hu
    rw [below_append_eq he hB _ u hu, below_fuel_eq hB u (s'.exprs.length + 1) (s.exprs.length + 1) (by omega) (by omega)]
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [hp]
    have e : ((s.faces.map fun f => f.2.2).flatMap (s'.below (s'.exprs.length + 1))) =
        ((s.faces.map fun f => f.2.2).flatMap (s.below (s.exprs.length + 1))) := by
      refine List.flatMap_congr fun x hx => ?_
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
      exact hb _ (hc f hf)
    rw [e]; exact h1
  · rw [hfm]
    have e : ((s.forms.map BVForm.map).flatMap (s'.below (s'.exprs.length + 1))) =
        ((s.forms.map BVForm.map).flatMap (s.below (s.exprs.length + 1))) := by
      refine List.flatMap_congr fun x hx => ?_
      obtain ⟨fm, hfm', rfl⟩ := List.mem_map.mp hx
      exact hb _ (hm fm hfm')
    rw [e]; exact h2
  · intro f hf fm hfm' hne x hx hx'
    rw [hp] at hf; rw [hfm] at hfm'
    rw [hb _ (hc f hf)] at hx
    rw [hb _ (hm fm hfm')] at hx'
    exact h3 f hf fm hfm' hne x hx hx'

section Fresh

variable (hS : StageInv K letters r) (hs : PassSpot r k) (hf : r.passFresh k = true)
include hS hs hf

omit hf in
theorem passGrown_belowSep : (r.passGrown k).BelowSep := by
  obtain ⟨-, ⟨new, hnew⟩⟩ := passRec_extends hS hs
  refine belowSep_of_append (s := r) rfl rfl (by rw [passGrown_exprs]; exact hnew) hS.exprBackward
    (fun f hf' => ?_) (fun fm hfm => (form_lt' hS hfm).2) hS.belowSep
  obtain ⟨its, hl, -⟩ := hS.contentItems f hf'
  exact lt_of_exprLegs_some hl


/-- **A pass by a new crossing keeps the runs of the stored forms.** -/
theorem passRec_formsRun_fresh (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hWL : Cat.WordsListed (r.passRec k).program)
    (hOW : Cat.OldWords (r.passRec k).program) (hSP : StageInv K letters (r.passRec k))
    (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2) (hkW : ∀ f ∈ r.faces, r.passA k ∈ f.1 → k ∉ f.1)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) : Record.FormsRun Cat K (r.passRec k) := by
  obtain ⟨fa, fW, Pre, Rest, Pw, Qw, sp, hfa, H, hk, Hy, F, htop, hs1, hs2, hpnw, hspl⟩ :=
    passWrap_data hS hs hf hF htr hCat hNew hK hWL hOW hSP hform hkW hP
  obtain ⟨hRg, -, hCg⟩ := passGrown_head htr hCat hNew hK hS hs hSP hP
  have hfz := hs.fz_ne
  have hmemA : r.faces[fa] ∈ r.faces := List.getElem_mem hfa
  have hcf : r.passCupFace k = r.faces[fa] := passCupFace_eq hS hs hmemA hk
  obtain ⟨hfm0, hfn0⟩ := passForm_mem hform
  rw [hcf] at hfn0
  have hE := passRec_extends hS hs
  obtain ⟨⟨more, hm⟩, ⟨new, hnew⟩⟩ := hE
  have hle : r.program.length ≤ (r.passRec k).program.length := by rw [hm]; simp
  have hcovP : Record.Covered Cat K (r.passRec k) := passRec_covered hCat hK hS hs hP.1.covered
  have hshR : ∀ q < r.program.length, Record.SharedLeaf K (r.passRec k) q ↔ Record.SharedLeaf K r q :=
    fun q hq => (passRec_shared_grown hS hs hf q).trans (passGrown_shared hS hs hf hCat hNew hK hP.1.covered hq)
  have hpn : r.passPn k ≠ [] := passPn_ne hs
  have htopN : cupChainTop (r.passPn k) (r.faces[fa]).2.2 r.exprs.length = r.exprs.length + ((r.passPn k).length - 1) :=
    cupChainTop_of_ne hpn _ _
  have hlenF : (r.passRec k).faces.length = r.faces.length := by rw [passRec_faces hfz, List.length_map]
  -- the contents after the pass
  have hcontP : ∀ f (hf' : f < r.faces.length), Record.faceContent (r.passRec k) f =
      if k ∈ (r.faces[f]).1 then cupChainTop (r.passPn k) (r.faces[f]).2.2 r.exprs.length else (r.faces[f]).2.2 := by
    intro f hf'
    unfold Record.faceContent
    rw [passRec_faces hfz, List.getD_eq_getElem _ _ (by simpa using hf'), List.getElem_map]
  intro fm hfm f hf' hcf'
  rw [hlenF] at hf'
  have hfm' := hfm
  rw [passRec_forms hfz] at hfm
  rcases List.mem_append.mp hfm with hold | hnewf
  · -- an old form
    obtain ⟨hfmr, -⟩ := List.mem_filter.mp hold
    obtain ⟨hn_lt, hm_lt⟩ := form_lt' hS hfmr
    have hcr : Record.faceContent r f = fm.node := by
      rw [hcontP f hf'] at hcf'
      split at hcf'
      · have : r.exprs.length ≤ cupChainTop (r.passPn k) (r.faces[f]).2.2 r.exprs.length := by
          rw [cupChainTop_of_ne hpn]; omega
        omega
      · show (r.faces.getD f ([], [], 0)).2.2 = _
        rw [List.getD_eq_getElem _ _ hf']; exact hcf'
    have H0 := hP.1.forms fm hfmr f hf' hcr
    exact Record.formRuns_lift_sep htr hCat hNew hK hS.growInv hP.1.covered (passRec_extends hS hs) hSP.backward
      (fun e he => ENode.nodesBelow_mono hle e (hS.exprsBelow e he)) hshR hcovP hSP.belowSep hfm' hm_lt hn_lt H0
  · -- the new form of the content of the face of `k`
    simp only [List.mem_singleton] at hnewf
    subst hnewf
    obtain ⟨hn_lt, hm_lt⟩ := form_lt' hS hfm0
    have hsepG := passGrown_belowSep hS hs
    have hlenG : r.program.length ≤ (r.passGrown k).program.length := passGrown_lenLe hS hs hf
    have H0 : Record.FormRuns Cat K (r.passGrown k) (r.passForm k) := by
      have hc0 : Record.faceContent r fa = (r.passForm k).node := by
        show (r.faces.getD fa ([], [], 0)).2.2 = _
        rw [List.getD_eq_getElem _ _ hfa, hfn0]
      exact Record.formRuns_lift_sep htr hCat hNew hK hS.growInv hP.1.covered
        ⟨⟨more, by rw [passGrown_program, hm]⟩, ⟨new, by rw [passGrown_exprs, hnew]⟩⟩ (passGrown_backward hS hs hf)
        (fun e he => ENode.nodesBelow_mono hlenG e (hS.exprsBelow e he))
        (fun q hq => passGrown_shared hS hs hf hCat hNew hK hP.1.covered hq) hCg hsepG hfm0 hm_lt hn_lt
        (hP.1.forms _ hfm0 fa hfa hc0)
    obtain ⟨back, fwd, bB, bF, NM, NC, HE⟩ := H0
    set ws := (r.passGrown k).program with hws
    have hT := passGrown_wellTyped hS hs hf hform hK
    obtain ⟨srcm, tgt, s', hlc, hlm, hsplit, -, hchains⟩ := pass_chains_typed hS hs hform hK
    rw [hcf] at hlc
    have hc : (r.faces[fa]).2.2 < r.exprs.length := lt_of_exprLegs_some hlc
    have hlegsG : ∀ i, (r.passGrown k).exprLegs K i = (r.passRec k).exprLegs K i := fun i => by
      rw [exprLegs_congr (s := r.passRec k) (V := r.passGrown k) rfl rfl]
    have hEP : r.Extends (r.passRec k) := passRec_extends hS hs
    have hlcG : (r.passGrown k).exprLegs K (r.faces[fa]).2.2 = some ([], tgt) := by
      rw [hlegsG, exprLegs_extend hK hEP hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hc, hlc]
    have hlmG : (r.passGrown k).exprLegs K (r.passForm k).map = some (srcm, tgt) := by
      rw [hlegsG, exprLegs_extend hK hEP hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hm_lt, hlm]
    have hct : Record.faceContent (r.passGrown k) fa = (r.faces[fa]).2.2 := by
      show (r.faces.getD fa ([], [], 0)).2.2 = _
      rw [List.getD_eq_getElem _ _ hfa]
    have htgt : tgt = sp.1 ++ sp.2 := by
      have := Hy.hlegs
      rw [hct, hlcG] at this
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at this
      exact this
    have hss : s' = sp := by
      have hP' : r.passWs k = ws := by rw [hws, passGrown_program, passRec_program hfz]
      rw [hP', htgt, hspl] at hsplit
      exact (Option.some.inj hsplit).symm
    subst hss
    have hlenP := List.length_pos_of_ne_nil hpn
    have hne : ∀ it ∈ s'.1 ++ fwdItems (r.passPn k), it.word ws ≠ [] := by
      intro it hit
      obtain ⟨-, -, -, hne', -⟩ := passWs_facts hS hs
      have hP' : r.passWs k = ws := by rw [hws, passGrown_program, passRec_program hfz]
      rw [← hP']
      refine item_word_ne_nil hne' ?_
      rcases List.mem_append.mp hit with h | h
      · obtain ⟨src', tgt', he, -, -, hon⟩ := hS.typed _ hc
        rw [hlc] at he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨-, rfl⟩ := he
        have := hon it (List.mem_append_right _ (by rw [htgt]; exact List.mem_append_left _ h))
        rw [← passRec_program hfz, hm]; exact this.append _
      · unfold fwdItems at h
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        exact ((passPn_facts hS hs).2 j hj).1
    obtain ⟨X, hX⟩ := Record.plusFrom_some (Cat := Cat) (r := r.passGrown k) (by rw [passGrown_program]; exact hWL)
      (by rw [passGrown_program]; exact hOW) hT hCg hlmG
    have hmapC := plusFrom_cupChain_src (Cat := Cat) ws (Cat.legTag ws) K ((r.passGrown k).exprLegs K)
      (r.passGrown k).exprs (r.passPn k) (r.passForm k).map (r.passPos k) (r.exprs.length + (r.passPn k).length)
      (fun j hj => by
        obtain ⟨hlt, he⟩ := passRec_getElem_second hs j hj
        exact ⟨hlt, he⟩)
      (by omega) hX hlmG (by rw [htgt]; exact hspl)
      (fun j hj => by rw [hlegsG]; exact (hchains j hj).2.1)
      hne ((r.passPn k).length - 1) (by omega)
    have hlen1 : (r.passPn k).length - 1 + 1 = (r.passPn k).length := by omega
    have hcorner : Record.faceContent (r.passGrown k) fa = (r.passForm k).node := by rw [hct, hfn0]
    rw [hcf]
    refine formRunsE_chainE HE ws (Cat.cupDatas ws s' (r.passPn k) (r.passPn k).length) rfl ?_ ?_ rfl rfl rfl
      (passRec_shared_grown hS hs hf) ?_ ?_
    · -- the map
      show Record.nodeTagged Cat K (r.passRec k) (cupChainTop (r.passPn k) (r.passForm k).map
        (r.exprs.length + (r.passPn k).length)) = _
      rw [nodeTagged_congr (Cat := Cat) (K := K) (r := r.passGrown k) (r' := r.passRec k) rfl rfl,
        cupChainTop_of_ne hpn]
      unfold Record.nodeTagged
      rw [hmapC, hX, hlen1]
      rfl
    · -- the node
      show Record.nodeTagged Cat K (r.passRec k) (cupChainTop (r.passPn k) (r.faces[fa]).2.2 r.exprs.length) = _
      rw [nodeTagged_congr (Cat := Cat) (K := K) (r := r.passGrown k) (r' := r.passRec k) rfl rfl, Hy.htag,
        hcorner]
    · -- the placed cups have no occurrence of a shared leaf
      intro x hx q hsh p y hy
      obtain ⟨Hc, C⟩ := Record.cupWrap_data F hK hWL hOW Hy
      have O := C.cupOcc Hc
      obtain ⟨⟨c0, o0, hlet, -, -⟩, -⟩ := id hsh
      have hq : q < r.program.length := passGrown_oldLetter hS hs hf ⟨c0, o0, hlet⟩
      have hq' : q < ws.length := lt_of_lt_of_le hq hlenG
      have hno := hRg.sharedNoOcc q hq' hsh
      have hp : p < Record.itemLen Cat (r.passGrown k) q := by
        have := hy.1
        rw [← itemLen_eq_qLen (Cat := Cat) hq'] at this
        exact this
      have hdel : q + passDelay r k q < ws.length := passDelay_of_old hq hlenG
      obtain ⟨w, hw, kd, hkd⟩ := occLetter_cupStepM_port hq' hy
      rw [cupDatas_eq_cupSeq] at hx
      unfold cupSeq at hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have hj' := List.mem_range.mp hj
      simp only [List.mem_append, List.mem_cons] at hw
      rcases hw with (hw | hw) | hw | hw | hw
      · exact portCover_noOcc (O.coverA q hq') hno hp (List.mem_append_left _ hw) hkd
      · exact portCover_noOcc (O.coverC q hdel) hno hp (List.mem_of_mem_take hw) hkd
      · subst hw
        exact portCover_noOcc (O.coverC q hdel) hno hp
          (by rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj') hkd
      · exact portCover_noOcc (O.coverD q hdel) hno hp (mem_dualPorts_take hw) hkd
      · exact portCover_noOcc (O.coverA q hq') hno hp (List.mem_append_right _ hw) hkd
    · -- the codes of the other contents
      intro f hf' hne'
      rw [hlenF] at hf'
      have hkf : k ∉ (r.faces[f]).1 := by
        intro hkf
        have := face_idx_unique hS.facesNodup.1 hf' hfa hkf hk
        subst this
        apply hne'
        rw [hcontP f hf', if_pos hkf]
      have hcPf : Record.faceContent (r.passRec k) f = Record.faceContent (r.passGrown k) f := by
        rw [hcontP f hf', if_neg hkf]
        show _ = (r.faces.getD f ([], [], 0)).2.2
        rw [List.getD_eq_getElem _ _ hf']
      refine ⟨f, hf', ?_, ?_⟩
      · rw [← hcorner]
        show (r.faces.getD f ([], [], 0)).2.2 ≠ (r.faces.getD fa ([], [], 0)).2.2
        rw [List.getD_eq_getElem _ _ hf', List.getD_eq_getElem _ _ hfa]
        intro heq
        have hnd := hS.contentsFree.1
        have hfa' : fa < (r.faces.map fun g => g.2.2).length := by simpa using hfa
        have hf'' : f < (r.faces.map fun g => g.2.2).length := by simpa using hf'
        have := (hnd.getElem_inj_iff (i := f) (j := fa) (hi := hf'') (hj := hfa')).mp (by simpa using heq)
        subst this
        exact hkf hk
      · rw [hcPf, nodeTagged_congr (Cat := Cat) (K := K) (r := r.passGrown k) (r' := r.passRec k) rfl rfl]


/-- **A pass by a new crossing keeps the invariant of the expansion and the cover of the faces.** -/
theorem plusInvCover_passRec_fresh (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hWL : Cat.WordsListed (r.passRec k).program)
    (hOW : Cat.OldWords (r.passRec k).program) (hSP : StageInv K letters (r.passRec k))
    (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2) (hkW : ∀ f ∈ r.faces, r.passA k ∈ f.1 → k ∉ f.1)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    PlusInv Cat K (r.passRec k) ∧ FaceCover Cat K (r.passRec k) := by
  have h := passRec_runsCover_fresh hS hs hf hF htr hCat hNew hK hWL hOW hSP hform hkW hP
  exact ⟨⟨h.1, passRec_covered hCat hK hS hs hP.1.covered,
    passRec_formsRun_fresh hS hs hf hF htr hCat hNew hK hWL hOW hSP hform hkW hP⟩, h.2⟩

end Fresh

end SymPlGH.Paper.Section14Record
