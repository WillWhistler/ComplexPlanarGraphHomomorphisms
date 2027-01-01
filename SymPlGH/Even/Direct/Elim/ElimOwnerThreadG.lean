module

public import SymPlGH.Even.Direct.Cut.CutGraphBaseRuns

/-!
# The members threaded through the owner recipes at a terminal state, in every group

See Section 12.

The flow of an owner recipe carries the values of the ends of its letters in every group: the members an owner recipe
threads to its ports are the members of the port segments read in any group (`thread_terminalG`), and the member of
every run of an owner is the value of the target end of its port position read in any group
(`member_owner_terminalG`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Thread

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {NT : NodeTables R.signature}
  {p : MacroState} (hF : SegFacts listOne tsrc p)

include hF

/-- **The members threaded through every owner recipe to its ports are the members of the port segments**
(`DecoThread`, Lemmas 14.34 and 14.37): the member of a leaving segment is the one the owner threads, and the value of
the target end of an entering letter is its anchor value, the frame of its run or the unit at a reset read. -/
theorem thread_terminalG (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ (G : Type) [Group G] (leaf fr : ℕ → G),
      (memOut NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
        (cwDecoOf NT (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).progOf
          (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).addrOf
          (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf
          (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt
          (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt
          (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v)
        (cvDecoOf NT (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).progOf
          (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).addrOf
          (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf
          (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt
          (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt
          (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v) r 0 0 []).map
        (AccTerm.eval leaf fr) =
      ((v.2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p)).map
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v)).map (AccTerm.eval leaf fr) := by
  intro v hv r hr G _ leaf fr
  have hnd := owner_nodup hF hv hr
  have hTy : r.Typed p.1.1 := (hF.words v hv r hr).1
  obtain ⟨hLT, hSrc, -⟩ := ownerLab_spec hF hv hr
  have hsrc0 : r.srcPos p.1.1 = [] := by
    have h := congrArg List.length hSrc
    rw [Expr.lblSrc_eq p.1.1 listOne tsrc _ r hLT] at h
    simp only [List.length_map, List.length_nil] at h
    exact List.eq_nil_of_length_eq_zero h
  have hpn := derivedDeco_portsNodup NT (fun _ => terminalDatum listOne tsrc rail NT p) p hports
  simp only [cwDecoOf, cvDecoOf, hr]
  -- the members at the target are the values of the target ends
  obtain ⟨hl, hfl⟩ := memOut_flow NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v) _ _ p.1.1
    (ownerVal listOne tsrc rail NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p) p
      (anchorValue listOne tsrc rail NT p v r) v r) r 0 0 [] hTy
    (fun a ha => by rw [segsAt_terminal (rail := rail) hF hv hr ha, List.length_map, Expr.length_posWord])
    (creatorsAt_self NT _ _ _ _ _ r) (flowLaws_terminal hF X carries hC hv hr (hOnce v hv r hr)) (by simp [hsrc0])
    (by simp [hsrc0])
  -- the keys of the target segments are those of the port segments
  have hkeys : (r.segTgt ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)).map segKey =
        (v.2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p)).map segKey :=
    (ownerSegs_terminal hF (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p)
      (circleCuts listOne tsrc rail p) X NT carries hC (fun _ hc => lt_of_mem_circleCuts _ _ _ hc) v hv r hr).2.2
  rw [segTgt_eq_map p.1.1 ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p) _ r
    fun a ha => segsAt_terminal (rail := rail) (NT := NT) hF hv hr ha] at hkeys
  have hP : (v.2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p)).length =
      (r.tgtPos p.1.1).length := by
    have h := congrArg List.length hkeys
    simp only [List.length_map] at h
    exact h.symm
  apply List.ext_getElem
  · simp only [List.length_map]
    rw [hl, hP]
  intro k hk1 hk2
  simp only [List.getElem_map]
  have hkt : k < (r.tgtPos p.1.1).length := by simpa [hl] using hk1
  have hkP : k < (v.2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p)).length := by
    rw [hP]
    exact hkt
  obtain ⟨k', i, q, hq, hi, hk⟩ := exists_runIndex _ v.2 k hkP
  obtain ⟨s, hs⟩ : ∃ s, ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q)[i]? = some s :=
    ⟨_, List.getElem?_eq_getElem hi⟩
  have hPs : (v.2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p))[k]? =
      some s := by
    rw [hk]
    exact getElem?_flatMap_runIndex _ v.2 k' i q hq hs
  rw [(List.getElem?_eq_some_iff.mp hPs).2]
  have hport : s ∈ v.2.flatMap (portSegsAt (derivedSegs NT (fun _ => terminalDatum listOne tsrc rail NT p) p)
      (wrapperAddr p)) := List.mem_of_getElem? hPs
  cases hdir : s.2.2.1
  · -- an entering segment: the value of the target end is its anchor value
    obtain ⟨⟨x, b⟩, hxb⟩ : ∃ xb, (r.tgtPos p.1.1)[k]? = some xb := ⟨_, List.getElem?_eq_getElem hkt⟩
    have hval := hfl k hkt _ leaf fr
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hkt)] at hval
    rw [hval]
    have htgt : (Expr.tgtEnds p.1.1 r).getD k ((0, 0), false) = (x, !b) := by
      simp [Expr.tgtEnds, List.getD_eq_getElem?_getD, List.getElem?_map, hxb]
    have hmemT : (x, !b) ∈ Expr.tgtEnds p.1.1 r :=
      List.mem_map.mpr ⟨(x, b), List.mem_of_getElem? hxb, rfl⟩
    have hidx : (Expr.tgtEnds p.1.1 r).idxOf (x, !b) = k := by
      have hlt : k < (Expr.tgtEnds p.1.1 r).length := by simpa [Expr.tgtEnds] using hkt
      have he : (Expr.tgtEnds p.1.1 r)[k] = (x, !b) := by
        rw [← List.getD_eq_getElem _ ((0, 0), false) hlt]
        exact htgt
      rw [← he]
      exact (Expr.tgtEnds_nodup p.1.1 r hnd).idxOf_getElem _ hlt
    -- the direction of the letter at the port
    have hkey := congrArg (fun l => l[k]?) hkeys
    simp only [List.getElem?_map, hxb, hPs, Option.map_some, Option.some.injEq] at hkey
    have hlab : (Expr.labOf (ownerLab listOne tsrc p v) x).2.2 = b := by
      rw [← letterKey_dir (listOne := listOne) (tsrc := tsrc) p v r x]
      have h3 := congrArg (fun t => t.2.2) hkey
      cases b
      · simpa [segKey, hdir] using h3
      · simpa [segKey, dualSeg, hdir] using h3
    have hout : Expr.endOut (ownerLab listOne tsrc p v) (x, !b) = false := by
      show ((Expr.labOf (ownerLab listOne tsrc p v) x).2.2 == !b) = false
      rw [hlab]
      cases b <;> rfl
    have hcut : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r x := fun h =>
      Expr.tgtPos_not_capAddrs p.1.1 r hnd (x, b) (List.mem_of_getElem? hxb) h.1
    have hcf : Expr.CutFree p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r (x, !b) := by
      left
      simp only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte]
      exact Expr.joinPartner_boundary p.1.1 listOne tsrc r hnd _ (Or.inr hmemT)
    rw [htgt, ownerVal_start hF hv hr (hOnce v hv r hr) _ hcf ⟨hcut, hout⟩]
    simp only [anchorValue, hmemT, hout, and_self, ↓reduceIte, hidx]
    rw [hk, resetPlace_run NT hq hi]
    by_cases hrd : (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetRun NT p q i
    · have hflag :=
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetFlags_getD NT p q i).mpr ⟨hi, hrd⟩
      rw [hflag, derivedDeco_readStart NT _ p v hv k' q i s hq hs hdir hrd]
      rfl
    · have hflag : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetFlags NT p q).getD i false =
          false := by
        cases h : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetFlags NT p q).getD i false
        · rfl
        · exact absurd
            (((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetFlags_getD NT p q i).mp h).2 hrd
      rw [hflag, derivedDeco_enter NT _ p hpn v hv k' q i s hq hs hdir hrd]
      rfl
  · -- a leaving segment: its member is the one the owner threads
    have hidx : (v.2.flatMap (portSegsAt (derivedSegs NT (fun _ => terminalDatum listOne tsrc rail NT p) p)
        (wrapperAddr p))).idxOf s = k := by
      rw [← (List.getElem?_eq_some_iff.mp hPs).2]
      exact (hpn v hv).idxOf_getElem _ hkP
    show _ = (derivedMem NT (fun _ => terminalDatum listOne tsrc rail NT p) p v s).eval leaf fr
    simp only [derivedMem, hport, hdir, ↓reduceIte, hr, hidx]
    rw [threaded_terminal hF hv hr, List.getD_eq_getElem _ _ (by rw [hl]; exact hkt)]


end Thread

namespace CutGraph

section Terminal

variable {NT : NodeTables R.signature} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
  {p : MacroState}

/-- **The member of every run of an owner is the value of the target end of its port position**
(Section 12), at every value of the variables and the frames. -/
theorem member_owner_terminalG (hF : SegFacts listOne tsrc p) (X : CompressedExpansion R.signature)
    (carries : Fin R.signature.coupons → Bool) {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) {i : ℕ} (hi : i < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p i).1 = .inr r) {m j : ℕ} (hm : m < (vertexAt p i).2.length) (hj : j < portLen p (portOf p i m))
    (hK : portOffset p i m + j < (Expr.tgtEnds p.1.1 r).length) :
    ∀ (G : Type) [Group G] (leaf fr : ℕ → G), (((nodePortsDeco (termDeco NT listOne tsrc rail p).addrOf
        (termDeco NT listOne tsrc rail p).segsAt (termDeco NT listOne tsrc rail p).memOf
        ((termDeco NT listOne tsrc rail p).resetFlags NT) p (vertexAt p i)).getD m []).getD j .one).eval leaf fr =
      (ownerVal listOne tsrc rail NT ((termDeco NT listOne tsrc rail p).words p)
        ((termDeco NT listOne tsrc rail p).raOf p) ((termDeco NT listOne tsrc rail p).cutsAt p)
        ((termDeco NT listOne tsrc rail p).segsAt p) p (anchorValue listOne tsrc rail NT p (vertexAt p i) r)
        (vertexAt p i) r (Expr.tgtEnds p.1.1 r)[portOffset p i m + j]).eval leaf fr := by
  set Dd := termDeco NT listOne tsrc rail p with hDd
  have hvm := vertexAt_mem p hi
  have hq : (vertexAt p i).2[m]? = some (portOf p i m) := by rw [List.getElem?_eq_getElem hm, portOf_eq p hm]
  have hlenq : (Dd.portSegs p (portOf p i m)).length = portLen p (portOf p i m) :=
    length_portSegs_terminal' hF (port_mem_ribbons hF hi hm)
  obtain ⟨s, hs⟩ : ∃ s, (Dd.portSegs p (portOf p i m))[j]? = some s :=
    ⟨_, List.getElem?_eq_getElem (by rw [hlenq]; exact hj)⟩
  rw [member_eq_memOf hports hi hq hs]
  -- the index of the segment among the port segments of the node
  have hidx := getElem?_flatMap_runIndex (Dd.portSegs p) (vertexAt p i).2 m j (portOf p i m) hq hs
  rw [sum_portSegs_terminal hF hi m] at hidx
  -- the members threaded to the ports are the decorations of the port segments
  have hth := thread_terminalG (rail := rail) hF X carries hC hOnce hports (vertexAt p i) hvm r hr
  simp only [cwDecoOf, cvDecoOf, hr] at hth
  -- the members threaded to the target are the values of the target ends
  have hnd := owner_nodup hF hvm hr
  have hTy : r.Typed p.1.1 := (hF.words _ hvm r hr).1
  obtain ⟨hLT, hSrc, -⟩ := ownerLab_spec hF hvm hr
  have hsrc0 : r.srcPos p.1.1 = [] := by
    have h := congrArg List.length hSrc
    rw [Expr.lblSrc_eq p.1.1 listOne tsrc _ r hLT] at h
    simp only [List.length_map, List.length_nil] at h
    exact List.eq_nil_of_length_eq_zero h
  obtain ⟨hl, hfl⟩ := memOut_flow NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.memOf p (vertexAt p i))
    _ _ p.1.1 (ownerVal listOne tsrc rail NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p
      (anchorValue listOne tsrc rail NT p (vertexAt p i) r) (vertexAt p i) r) r 0 0 [] hTy
    (fun a ha => by rw [segsAt_terminal (rail := rail) hF hvm hr ha, List.length_map, Expr.length_posWord])
    (creatorsAt_self NT _ _ _ _ _ r) (flowLaws_terminal hF X carries hC hvm hr (hOnce _ hvm r hr))
    (by simp [hsrc0]) (by simp [hsrc0])
  have hKt : portOffset p i m + j < (r.tgtPos p.1.1).length := by simpa [Expr.tgtEnds] using hK
  intro G _ leaf fr
  have h1 := congrArg (fun l => l[portOffset p i m + j]?) (hth G leaf fr)
  simp only [List.getElem?_map] at h1
  have hidx' : ((vertexAt p i).2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs
      p))[portOffset p i m + j]? = some s := hidx
  have hlt : portOffset p i m + j < (memOut NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      (cwAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.memOf p (vertexAt p i)) r 0)
      (cvAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.memOf p (vertexAt p i)) r 0)
      r 0 0 []).length := by rw [hl]; exact hKt
  rw [hidx', List.getElem?_eq_getElem hlt] at h1
  simp only [Option.map_some, Option.some.injEq] at h1
  rw [← h1, ← List.getD_eq_getElem _ AccTerm.one hlt, hfl _ hKt _ leaf fr,
    List.getD_eq_getElem _ _ hK]

end Terminal

end CutGraph

end SymPlGH.Record.Direct
