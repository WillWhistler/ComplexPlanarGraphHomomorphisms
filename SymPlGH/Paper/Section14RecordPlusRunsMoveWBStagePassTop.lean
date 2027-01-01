module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassRead
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivTagged
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivAlign
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivPorts
public import SymPlGH.Paper.Section14RecordPlusRunsExpansionTotal
public import SymPlGH.Paper.Section14RecordPlusRunsRotStep
public import SymPlGH.Paper.Section14RecordMoveWBClearWrapPush

/-!
# The content of the face of `k` with its cups (Theorem 14.10, `Clearing`)

In the record before the pass with the program and the expressions of the pass (`Record.passGrown`), the content of
the face of `k` has the target items `s.1 ++ s.2`, cut at the letters of the items `Pre` read before the cups; the top
of the chain of cups expands to the expansion of the content with the cups of the pieces placed one after the other
at the cut, and its target items carry the pieces and their duals at the cut (`passGrown_top`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

theorem passGrown_itemWord (hS : StageInv K letters r) (hs : PassSpot r k) {it : RItem} (hit : it ∈ r.allItems) :
    (r.passGrown k).itemWord it = r.itemWord it := by
  obtain ⟨⟨more, hm⟩, -⟩ := passRec_extends hS hs
  have e : (r.passGrown k).itemWord it = (r.pushWords more).itemWord it := by
    unfold Record.itemWord
    simp only [Record.passGrown, Record.pushWords, hm]
    rfl
  rw [e, pushWords_itemWord (more := more) hS it hit]

/-- **The content of the face of `k` and the top of its chain of cups, in the grown record.** -/
theorem passGrown_top (hK : K.DetachedLocal) (hS : StageInv K letters r) (hs : PassSpot r k)
    (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2)
    (hWL : Cat.WordsListed (r.passRec k).program) (hOW : Cat.OldWords (r.passRec k).program)
    (hcov : Record.Covered Cat K (r.passGrown k)) (hT : (r.passGrown k).WellTyped K)
    {fa : ℕ} (hfa : fa < r.faces.length) (hk : k ∈ (r.faces[fa]).1) {Pre Rest : List RItem}
    (hrA : Record.faceReading (r.faces.getD fa ([], [], 0)) = Pre ++ Rest)
    (hpos : r.passPos k = itemLetters (r.passWs k) Pre) :
    ∃ s : List Item × List Item,
      (r.passGrown k).exprLegs K (Record.faceContent (r.passGrown k) fa) = some ([], s.1 ++ s.2) ∧
      Record.nodeTagged Cat K (r.passGrown k) (cupChainTop (r.passPn k) (r.faces[fa]).2.2 r.exprs.length) =
        Cat.chainE (r.passGrown k).program (Record.nodeTagged Cat K (r.passGrown k) (Record.faceContent (r.passGrown k) fa))
          (Cat.cupDatas (r.passGrown k).program s (r.passPn k) (r.passPn k).length) ∧
      Cat.pLen (r.passGrown k).program (Cat.ports (r.passGrown k).program s.1) =
        (Record.itemSlots Cat (r.passGrown k) Pre).length ∧
      itemsWord (r.passGrown k).program s.1 = Pre.flatMap (r.passGrown k).itemWord ∧
      itemsWord (r.passGrown k).program s.2 = Rest.flatMap (r.passGrown k).itemWord ∧
      (r.passGrown k).exprLegs K (cupChainTop (r.passPn k) (r.faces[fa]).2.2 r.exprs.length) =
        some ([], s.1 ++ fwdItems (r.passPn k) ++ dualRevItems (r.passPn k) ++ s.2) ∧
      splitItems (r.passGrown k).program (r.passPos k) (s.1 ++ s.2) = some s := by
  have hfz := hs.fz_ne
  have hmem : r.faces[fa] ∈ r.faces := List.getElem_mem hfa
  have hcf : r.passCupFace k = r.faces[fa] := passCupFace_eq hS hs hmem hk
  obtain ⟨srcm, tgt, s, hlc, -, hsplit, -, hchains⟩ := pass_chains_typed hS hs hform hK
  rw [hcf] at hlc
  obtain ⟨⟨more, hm⟩, hext⟩ := passRec_extends hS hs
  have hE : r.Extends (r.passRec k) := passRec_extends hS hs
  have hct : Record.faceContent (r.passGrown k) fa = (r.faces[fa]).2.2 := by
    show (r.faces.getD fa ([], [], 0)).2.2 = _
    rw [List.getD_eq_getElem _ _ hfa]
  have hc : (r.faces[fa]).2.2 < r.exprs.length := lt_of_exprLegs_some hlc
  have hlegsG : ∀ i, (r.passGrown k).exprLegs K i = (r.passRec k).exprLegs K i := fun i => by
    rw [exprLegs_congr (s := r.passRec k) (V := r.passGrown k) rfl rfl]
  have hlc' : (r.passGrown k).exprLegs K (r.faces[fa]).2.2 = some ([], tgt) := by
    rw [hlegsG, exprLegs_extend hK hE hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hc, hlc]
  obtain ⟨e₁, hn₁⟩ := splitItems_spec' (r.passWs k) _ _ _ hsplit
  -- the words of the target
  obtain ⟨src', tgt', he, -, hw, hon⟩ := hS.typed _ hc
  rw [hlc] at he
  cases he
  have hon' : ∀ it ∈ tgt, it.InProgram r.program := fun it hit => hon it (List.mem_append_right _ hit)
  have hwP : (r.passWs k) = r.program ++ more := by rw [← passRec_program hfz, hm]
  have hwG : (r.passGrown k).program = r.program ++ more := by rw [passGrown_program, hm]
  have hreadI : ∀ it ∈ Pre ++ Rest, it ∈ r.allItems := fun it hit =>
    faceReading_mem_allItems (t := r) (f := fa) (by rw [hrA]; exact hit)
  have hwt0 : itemsWord (r.passGrown k).program tgt = (Pre ++ Rest).flatMap (r.passGrown k).itemWord := by
    rw [hwG, itemsWord_append_prog _ _ _ hon', hw, hS.contentWord _ hmem, ← List.getD_eq_getElem _ _ hfa, hrA]
    exact List.flatMap_congr fun it hit => (passGrown_itemWord hS hs (hreadI it hit)).symm
  have hwt := hwt0
  have hlenPre : (Pre.flatMap (r.passGrown k).itemWord).length = (itemsWord (r.passGrown k).program s.1).length := by
    rw [hwG, ← hwP, hn₁, hpos]
    unfold itemLetters
    rw [List.length_flatMap]
    congr 1
    refine List.map_congr_left fun it hit => ?_
    rw [passGrown_itemWord hS hs (hreadI it (List.mem_append_left _ hit))]
    have := pass_itemWord_length r it
    rw [this, hwP, WordProgram.word_append _ _ (node_lt_of_allItems hS (hreadI it (List.mem_append_left _ hit)))]
  rw [e₁, pass_itemsWord_append' , List.flatMap_append] at hwt
  have hs1 : itemsWord (r.passGrown k).program s.1 = Pre.flatMap (r.passGrown k).itemWord := by
    have h := congrArg (List.take (itemsWord (r.passGrown k).program s.1).length) hwt
    rw [List.take_left, ← hlenPre, List.take_left] at h
    exact h
  have hs2 : itemsWord (r.passGrown k).program s.2 = Rest.flatMap (r.passGrown k).itemWord := by
    rw [hs1] at hwt
    exact List.append_cancel_left hwt
  refine ⟨s, by rw [hct, hlc', e₁], ?_, ?_, hs1, hs2, ?_, by rw [hwG, ← hwP, ← e₁]; exact hsplit⟩
  · -- the top of the chain of cups
    have hpn : r.passPn k ≠ [] := passPn_ne hs
    obtain ⟨X, hX⟩ := Record.plusFrom_some (Cat := Cat) (r := r.passGrown k) (by rw [passGrown_program]; exact hWL)
      (by rw [passGrown_program]; exact hOW) hT hcov hlc'
    have hchain := plusFrom_cupChain (Cat := Cat) (r.passGrown k).program (Cat.legTag (r.passGrown k).program) K
      ((r.passGrown k).exprLegs K) (r.passGrown k).exprs (r.passPn k) (r.faces[fa]).2.2 (r.passPos k)
      r.exprs.length
      (fun j hj => by
        obtain ⟨hlt, he⟩ := passRec_getElem_first hs j hj
        rw [hcf] at he
        exact ⟨hlt, he⟩)
      hc hX hlc' (by rw [hwG, ← hwP]; exact hsplit)
      (fun j hj => by rw [hlegsG]; exact (hchains j hj).1.1)
      (fun it hit => by
        obtain ⟨-, -, -, hne, -⟩ := passWs_facts hS hs
        rw [hwG, ← hwP]
        refine item_word_ne_nil hne ?_
        rcases List.mem_append.mp hit with h | h
        · rw [hwP]; exact (hon' it (by rw [e₁]; exact List.mem_append_left _ h)).append _
        · unfold fwdItems at h
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
          rw [hwP]
          show (r.passPn k)[j] < (r.program ++ more).length
          rw [← hwP]; exact ((passPn_facts hS hs).2 j hj).1)
      ((r.passPn k).length - 1) (by have := List.length_pos_of_ne_nil hpn; omega)
    have htop : cupChainTop (r.passPn k) (r.faces[fa]).2.2 r.exprs.length = r.exprs.length + ((r.passPn k).length - 1) :=
      cupChainTop_of_ne hpn _ _
    have hlen1 : (r.passPn k).length - 1 + 1 = (r.passPn k).length := by
      have := List.length_pos_of_ne_nil hpn; omega
    unfold Record.nodeTagged
    rw [htop, hchain, hct, hX, hlen1]
    rfl
  · -- the letters of the cut
    have hon1 : ∀ it ∈ s.1, it.InProgram r.program := fun it hit => hon' it (by rw [e₁]; exact List.mem_append_left _ hit)
    rw [pLen_ports_flat _ _ (fun it hit => by rw [hwG]; exact (hon1 it hit).append _)]
    refine flatLen_cut_prefix (Cat := Cat) (r := r.passGrown k) (ws := (r.passGrown k).program) (tgt := tgt)
      (by rw [hwG, ← hwP]; exact hsplit) hwt0 ?_
    rw [passGrown_program, passRec_program hfz, ← hpos]
  · have hpn : r.passPn k ≠ [] := passPn_ne hs
    have htop : cupChainTop (r.passPn k) (r.faces[fa]).2.2 r.exprs.length = r.exprs.length + ((r.passPn k).length - 1) :=
      cupChainTop_of_ne hpn _ _
    have hlt : (r.passPn k).length - 1 < (r.passPn k).length := by have := List.length_pos_of_ne_nil hpn; omega
    rw [htop, hlegsG, (hchains _ hlt).1.1]
    unfold m2ChainTgt
    rw [show (r.passPn k).length - 1 + 1 = (r.passPn k).length by omega, List.take_length]

end SymPlGH.Paper.Section14Record
