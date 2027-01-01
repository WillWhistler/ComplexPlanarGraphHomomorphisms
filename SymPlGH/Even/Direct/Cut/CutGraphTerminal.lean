module

public import SymPlGH.Even.Direct.Cut.CutGraphStarts
public import SymPlGH.Even.Direct.Cut.CutGraphFrames

/-!
# The facts of the cut graph at a terminal state

Lemma 14.23 (each segment references a ribbon interval forward or in reversed
dual order; the two ends of each ribbon are oppositely oriented) and Section 14 (the rank counts passages of the
strand through owners and increases on the ribbons).

At a terminal state the decorated replay of the terminal datum (`termDeco`) has segments of one letter at the ports
(`len_portSegs_terminal`): the run of a port position is the position (`runIndex_terminal`), the reads and the
directions of the two ends of a ribbon letter are those of one segment read from either end (`readSymm_terminal`,
`leavesDual_terminal`), and the rank of the run of a port position is the rank of its ribbon letter (`rkDual_terminal`).
The facts of the drawing (`portFacts_terminal`) and of the typing of the owners follow from the facts of the segments of
the state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## Runs of one letter -/

section Unit

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco) (p :
    MacroState)

/-- The first index of a range at which a monotone test holds. -/
theorem find?_range_first {n i : ℕ} (hi : i < n) (P : ℕ → Bool) (hP : P i = true) (hlt : ∀ j < i, P j = false) :
    (List.range n).find? P = some i := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨hP, i, by simpa using hi, by simp, fun j hj => ?_⟩
  simp only [List.getElem_range]
  rw [hlt j hj]
  rfl

/-- **The run of a port position is the position** when every segment of the port is one letter. -/
theorem runIndex_of_unit {q : ℕ × Bool} (hunit : ∀ s ∈ Dd.portSegs p q, (Dd.prog p).len s.1 = 1) {i : ℕ}
    (hi : i < (Dd.portSegs p q).length) : runIndex Dd p q i = i := by
  have hmap : (Dd.portSegs p q).map (fun s => (Dd.prog p).len s.1) =
      List.replicate (Dd.portSegs p q).length 1 := by
    rw [List.eq_replicate_iff]
    exact ⟨by simp, fun b hb => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
      exact hunit s hs⟩
  have hsum : ∀ j, j < (Dd.portSegs p q).length →
      (((Dd.portSegs p q).map fun s => (Dd.prog p).len s.1).take (j + 1)).sum = j + 1 := by
    intro j hj
    rw [hmap, List.take_replicate, List.sum_replicate, smul_eq_mul, mul_one]
    omega
  unfold runIndex
  rw [find?_range_first hi _ (by simp [hsum i hi]) (fun j hj => by simp [hsum j (by omega)]; omega)]
  rfl

/-- **The read of a port position is the read of its run**, with runs of one letter. -/
theorem readAt_of_unit {q : ℕ × Bool} (hunit : ∀ s ∈ Dd.portSegs p q, (Dd.prog p).len s.1 = 1) {i : ℕ}
    (hi : i < (Dd.portSegs p q).length) : readAt NT Dd p q i = (Dd.resetFlags NT p q).getD i false := by
  unfold readAt
  rw [runIndex_of_unit Dd p hunit hi]

/-- **The direction of a port position is the direction of its run**, with runs of one letter. -/
theorem leavesAt_of_unit {q : ℕ × Bool} (hunit : ∀ s ∈ Dd.portSegs p q, (Dd.prog p).len s.1 = 1) {i : ℕ}
    (hi : i < (Dd.portSegs p q).length) :
    leavesAt Dd p q i = ((Dd.portSegs p q).getD i (0, false, false, 0)).2.2.1 := by
  unfold leavesAt
  rw [runIndex_of_unit Dd p hunit hi]

end Unit

/-! ## The decorated replay of the terminal datum -/

section Terminal

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The decorated replay of the terminal datum of a state.** -/
abbrev termDeco (NT : NodeTables R.signature) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (rail : Letter → Bool) (p : MacroState) : ReplayDeco :=
  derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p

variable {NT : NodeTables R.signature} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
  {rail : Letter → Bool} {p : MacroState}

/-- **A segment of a port is a leaf occurrence of the word of its ribbon.** -/
theorem mem_portSegs_terminal {q : ℕ × Bool} {s : ℕ × Bool × Bool × ℕ}
    (hs : s ∈ (termDeco NT listOne tsrc rail p).portSegs p q) :
    ∃ x ∈ ((termDeco NT listOne tsrc rail p).prog p).occs (wrapperAddr p q.1), s.1 = x.1 := by
  simp only [ReplayDeco.portSegs, portSegsAt] at hs
  rw [show (termDeco NT listOne tsrc rail p).segsAt p = derivedSegs NT (fun _ => terminalDatum listOne tsrc rail NT p) p
    from rfl, show (termDeco NT listOne tsrc rail p).addrOf p = wrapperAddr p from rfl, derivedSegs_wrapperAddr] at hs
  have hocc : ∀ t ∈ occSegs (compressDeco (derivedProg fun _ => terminalDatum listOne tsrc rail NT p) wrapperAddr p)
      (wrapperAddr p q.1) (fun i => ribbonRank NT (fun _ => terminalDatum listOne tsrc rail NT p) p
        (ribbonOf p (wrapperAddr p q.1), i)),
      ∃ x ∈ (compressDeco (derivedProg fun _ => terminalDatum listOne tsrc rail NT p) wrapperAddr p).occs
        (wrapperAddr p q.1), t.1 = x.1 := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ht
    exact ⟨_, List.getElem_mem hi, rfl⟩
  split_ifs at hs
  · simp only [dualSegs, List.mem_reverse, List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact hocc t ht
  · exact hocc s hs

/-- **Every segment of a port of the decorated replay of the terminal datum is one letter.** -/
theorem len_portSegs_terminal (q : ℕ × Bool) :
    ∀ s ∈ (termDeco NT listOne tsrc rail p).portSegs p q, ((termDeco NT listOne tsrc rail p).prog p).len s.1 = 1 := by
  intro s hs
  obtain ⟨x, hx, hsx⟩ := mem_portSegs_terminal hs
  obtain ⟨-, l, hl⟩ := DecoProgram.occs_letter _ _ x hx
  rw [hsx]
  unfold DecoProgram.len
  rw [word_of_node_letter hl]
  rfl

/-- **The segments of a port of a ribbon are as many as the letters of its word.** -/
theorem length_portSegs_terminal' (hF : SegFacts listOne tsrc p) {q : ℕ × Bool} (hq : q.1 ∈ p.1.2.1.map Prod.fst) :
    ((termDeco NT listOne tsrc rail p).portSegs p q).length = portLen p q := by
  show (portSegsAt (derivedSegs NT _ p) (wrapperAddr p) q).length = _
  rw [length_portSegs_derived, ribbonLen_terminal hF _ hq]
  rfl

/-- The port of a node of the state is on a ribbon of the state. -/
theorem port_mem_ribbons (hF : SegFacts listOne tsrc p) {v k : ℕ} (hv : v < p.1.2.2.length)
    (hk : k < (vertexAt p v).2.length) : (portOf p v k).1 ∈ p.1.2.1.map Prod.fst :=
  hF.wf.ports _ (vertexAt_mem p hv) _ (portOf_mem p hk)

/-- **The reads at the two ends of a ribbon letter are one read** (`ReadSymm`): the reset reads of a port are the
letters of the representative starts whose labels no node starts, counted on the ribbon from its first letter. -/
theorem readSymm_terminal (hF : SegFacts listOne tsrc p) : ReadSymm NT (termDeco NT listOne tsrc rail p) p := by
  intro v hv k hk i hi
  set Dd := termDeco NT listOne tsrc rail p
  have hrib := port_mem_ribbons hF hv hk
  have hl1 : (Dd.portSegs p (portOf p v k)).length = portLen p (portOf p v k) := length_portSegs_terminal' hF hrib
  have hl2 : (Dd.portSegs p ((portOf p v k).1, !(portOf p v k).2)).length = portLen p (portOf p v k) :=
    length_portSegs_terminal' hF hrib
  have hseg : (Dd.segsAt p (Dd.addrOf p (portOf p v k).1)).length = portLen p (portOf p v k) := by
    rw [← Dd.length_portSegs p (portOf p v k)]
    exact hl1
  rw [readAt_of_unit NT Dd p (len_portSegs_terminal _) (by rw [hl2]; omega),
    readAt_of_unit NT Dd p (len_portSegs_terminal _) (by rw [hl1]; exact hi)]
  generalize portOf p v k = q at hl1 hl2 hseg hi ⊢
  obtain ⟨e, b⟩ := q
  dsimp only at hl1 hl2 hseg hi ⊢
  refine Bool.eq_iff_iff.mpr ?_
  rw [Dd.resetFlags_getD, Dd.resetFlags_getD, hl1, hl2]
  unfold ReplayDeco.resetRun ReplayDeco.readRun
  dsimp only
  rw [hseg]
  cases b
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    rw [show portLen p (e, false) - 1 - (portLen p (e, false) - 1 - i) = i by omega]
    exact ⟨fun h => ⟨hi, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => ⟨hi, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

/-- **The runs at the two ends of a ribbon letter have opposite directions.** -/
theorem leavesDual_terminal (hF : SegFacts listOne tsrc p) {v k : ℕ} (hv : v < p.1.2.2.length)
    (hk : k < (vertexAt p v).2.length) {i : ℕ} (hi : i < portLen p (portOf p v k)) :
    leavesAt (termDeco NT listOne tsrc rail p) p ((portOf p v k).1, !(portOf p v k).2)
        (portLen p (portOf p v k) - 1 - i) = !leavesAt (termDeco NT listOne tsrc rail p) p (portOf p v k) i := by
  set Dd := termDeco NT listOne tsrc rail p
  have hrib := port_mem_ribbons hF hv hk
  have hl1 : (Dd.portSegs p (portOf p v k)).length = portLen p (portOf p v k) := length_portSegs_terminal' hF hrib
  have hl2 : (Dd.portSegs p ((portOf p v k).1, !(portOf p v k).2)).length = portLen p (portOf p v k) :=
    length_portSegs_terminal' hF hrib
  have hseg : (Dd.segsAt p (Dd.addrOf p (portOf p v k).1)).length = portLen p (portOf p v k) := by
    rw [← Dd.length_portSegs p (portOf p v k)]
    exact hl1
  rw [leavesAt_of_unit Dd p (len_portSegs_terminal _) (by rw [hl2]; omega),
    leavesAt_of_unit Dd p (len_portSegs_terminal _) (by rw [hl1]; exact hi)]
  have hi1 : i < (Dd.portSegs p (portOf p v k)).length := by rw [hl1]; exact hi
  have hd := Dd.portSegs_dual p (portOf p v k).1 (!(portOf p v k).2) i (by rw [hseg]; exact hi)
  rw [hseg, Bool.not_not, show ((portOf p v k).1, (portOf p v k).2) = portOf p v k from rfl,
    List.getElem?_eq_getElem hi1, Option.map_some] at hd
  rw [List.getD_eq_getElem?_getD, hd, List.getD_eq_getElem _ _ hi1]
  rfl

/-- **The two ends of a ribbon letter are one letter of the ribbon.** -/
theorem runLetter_dual_terminal (hF : SegFacts listOne tsrc p) (dd : MacroState → RecipeDatum) {v k : ℕ}
    (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) {i : ℕ} (hi : i < portLen p (portOf p v k)) :
    runLetter dd p ((portOf p v k).1, !(portOf p v k).2) (portLen p (portOf p v k) - 1 - i) =
      runLetter dd p (portOf p v k) i := by
  have hrib := port_mem_ribbons hF hv hk
  have hlen : ribbonLen dd p (portOf p v k).1 = portLen p (portOf p v k) := ribbonLen_terminal hF dd hrib
  unfold runLetter
  simp only [hlen]
  cases hb : (portOf p v k).2
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    congr 1
    omega
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- **The facts of the drawing at a terminal state.** -/
theorem portFacts_terminal (hF : SegFacts listOne tsrc p) (hopp : p.1.OppositeEnds)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc) : PortFacts listOne tsrc p where
  ports := hports
  dual := fun v hv q hq => by
    have he := hF.wf.ports v hv q hq
    cases hb : q.2
    · exact (hopp q.1 he).2
    · exact (hopp q.1 he).1
  addrs := hF.nodup
  tgt := fun v hv r hr => by
    have hty := (hF.words v hv r hr).2.2
    have h1 : (Expr.tgtEnds p.1.1 r).length = (r.tgt p.1.1).length := by
      rw [Expr.tgt_eq p.1.1 r]
      simp [Expr.tgtEnds]
    rw [h1, hty, List.length_flatMap]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    unfold portWord portLen
    split_ifs <;> simp [WordNode.dualWord]
  once := hOnce

/-- The ports of the nodes of the state before a port have as many segments as letters. -/
theorem sum_portSegs_terminal (hF : SegFacts listOne tsrc p) {v : ℕ} (hv : v < p.1.2.2.length) (k : ℕ) :
    (((vertexAt p v).2.take k).map fun a => ((termDeco NT listOne tsrc rail p).portSegs p a).length).sum =
      portOffset p v k := by
  unfold portOffset
  congr 1
  refine List.map_congr_left fun a ha => ?_
  exact length_portSegs_terminal' hF (hF.wf.ports _ (vertexAt_mem p hv) a (List.mem_of_mem_take ha))

variable {X' : CompressedExpansion R.signature} {carries : Fin R.signature.coupons → Bool} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}

/-- **The direction of the strand at a target end of an owner is the direction of the run of its port position.** -/
theorem outOwner_terminal (hF : SegFacts listOne tsrc p)
    (hC : CouponFacts listOne X' NT carries transportLabel coreOf chartL p) {v : ℕ} (hv : v < p.1.2.2.length)
    {r : Recipe} (hr : (vertexAt p v).1 = .inr r) {k : ℕ} (hk : k < (vertexAt p v).2.length) {i : ℕ}
    (hi : i < portLen p (portOf p v k)) (h : portOffset p v k + i < (Expr.tgtEnds p.1.1 r).length) :
    Expr.endOut (ownerLab listOne tsrc p (vertexAt p v)) (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] =
      leavesAt (termDeco NT listOne tsrc rail p) p (portOf p v k) i := by
  set Dd := termDeco NT listOne tsrc rail p
  have hvm := vertexAt_mem p hv
  have hrib := port_mem_ribbons hF hv hk
  have hl1 : (Dd.portSegs p (portOf p v k)).length = portLen p (portOf p v k) := length_portSegs_terminal' hF hrib
  have hi1 : i < (Dd.portSegs p (portOf p v k)).length := by rw [hl1]; exact hi
  have hq : (vertexAt p v).2[k]? = some (portOf p v k) := by
    rw [portOf_eq p hk]
    exact List.getElem?_eq_getElem hk
  have hs : (Dd.portSegs p (portOf p v k))[i]? = some (Dd.portSegs p (portOf p v k))[i] :=
    List.getElem?_eq_getElem hi1
  have hPs := getElem?_flatMap_runIndex _ (vertexAt p v).2 k i _ hq hs
  rw [sum_portSegs_terminal hF hv k] at hPs
  have hK : portOffset p v k + i < (r.tgtPos p.1.1).length := by simpa [Expr.tgtEnds] using h
  obtain ⟨⟨x, b⟩, hxb⟩ : ∃ xb, (r.tgtPos p.1.1)[portOffset p v k + i]? = some xb :=
    ⟨_, List.getElem?_eq_getElem hK⟩
  obtain ⟨-, hs2⟩ := portSeg_key (rail := rail) hF X' carries hC hvm hr hxb hPs
  have hte : (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] = (x, !b) := by
    have h' := tgtEnds_getElem? (p := p) hxb
    rw [List.getElem?_eq_getElem h] at h'
    exact Option.some.inj h'
  rw [hte, leavesAt_of_unit Dd p (len_portSegs_terminal _) hi1, List.getD_eq_getElem _ _ hi1, hs2,
    letterKey_dir]
  show ((Expr.labOf (ownerLab listOne tsrc p (vertexAt p v)) x).2.2 == !b) = _
  cases b <;> cases (Expr.labOf (ownerLab listOne tsrc p (vertexAt p v)) x).2.2 <;> rfl

/-- **The member threaded to a leaving port end carries the frame of the anchor of its cut strand.** -/
theorem frames_leaving_sup (hF : SegFacts listOne tsrc p)
    (hC : CouponFacts listOne X' NT carries transportLabel coreOf chartL p)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) {k : ℕ} {q : ℕ × Bool} {i : ℕ} {s : ℕ × Bool × Bool × ℕ} (hq : v.2[k]? = some q)
    (hs : ((termDeco NT listOne tsrc rail p).portSegs p q)[i]? = some s) (hdir : s.2.2.1 = true) :
    ∀ j ∈ (anchorValue listOne tsrc rail NT p v r (Expr.anchorOf p.1.1 listOne tsrc
        (Expr.ownerCut p.1.1 listOne tsrc rail r) (ownerLab listOne tsrc p v) r ((Expr.tgtEnds p.1.1 r).getD
          (((v.2.take k).map fun a => ((termDeco NT listOne tsrc rail p).portSegs p a).length).sum + i)
          ((0, 0), false)))).frames,
      j ∈ ((termDeco NT listOne tsrc rail p).memOf p v s).frames := by
  intro j hj
  rw [memOf_leaving hF hports hv hr hq hs hdir]
  have hnd := owner_nodup hF hv hr
  have hTy : r.Typed p.1.1 := (hF.words v hv r hr).1
  obtain ⟨hLT, hSrc, -⟩ := ownerLab_spec hF hv hr
  have hsrc0 : r.srcPos p.1.1 = [] := by
    have h := congrArg List.length hSrc
    rw [Expr.lblSrc_eq p.1.1 listOne tsrc _ r hLT] at h
    simp only [List.length_map, List.length_nil] at h
    exact List.eq_nil_of_length_eq_zero h
  have hP := length_portSegs_terminal (rail := rail) hF X' carries hC hv hr
  have hK := (List.getElem?_eq_some_iff.mp (getElem?_flatMap_runIndex _ v.2 k i q hq hs)).1
  rw [hP] at hK
  refine (memOut_frames_sup NT _ _ _ _ _ _ _ p.1.1 listOne tsrc
    (fun e => (anchorValue listOne tsrc rail NT p v r (Expr.anchorOf p.1.1 listOne tsrc
      (Expr.ownerCut p.1.1 listOne tsrc rail r) (ownerLab listOne tsrc p v) r e)).frames) r 0 0 [] hnd hTy
    (fun a ha => by rw [segsAt_terminal (rail := rail) hF hv hr ha, List.length_map, Expr.length_posWord])
    (creatorsAt_self NT _ _ _ _ _ r) (kinds_terminal X' carries hC hv hr) (fun e e' h => ?_) (fun x _ hx => ?_)
    (fun x hx hxc j hj => ?_) (by simp [hsrc0]) (by simp [hsrc0])).2 _ hK j hj
  · show (anchorValue listOne tsrc rail NT p v r (Expr.anchorOf p.1.1 listOne tsrc
      (Expr.ownerCut p.1.1 listOne tsrc rail r) (ownerLab listOne tsrc p v) r e')).frames = (anchorValue listOne tsrc
        rail NT p v r (Expr.anchorOf p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r)
          (ownerLab listOne tsrc p v) r e)).frames
    rw [Expr.anchorOf_congr (Relation.EqvGen.rel _ _ ⟨false, by
      simpa only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte] using h⟩ :
        Expr.CutLinked p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r e e')]
  · show (anchorValue listOne tsrc rail NT p v r (Expr.anchorOf p.1.1 listOne tsrc
      (Expr.ownerCut p.1.1 listOne tsrc rail r) (ownerLab listOne tsrc p v) r (x, true))).frames = (anchorValue
        listOne tsrc rail NT p v r (Expr.anchorOf p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r)
          (ownerLab listOne tsrc p v) r (x, false))).frames
    have hnc : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r x := fun h => hx h.1
    rw [Expr.anchorOf_congr (Relation.EqvGen.rel _ _ ⟨true, by simp [Expr.cutPartner, hnc]⟩ :
        Expr.CutLinked p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r (x, true) (x, false))]
  · rw [memOf_getD hF hv hr hx]
    have hcl := cutLinked_piece hF hv hr (rail := rail) (fun h => hxc h.1) Expr.pieceRep_spec true false
    rw [Expr.anchorOf_congr hcl] at hj
    exact frames_ownerVal_sup _ v r _ j hj

/-- **The rank of the entering run of the anchor of a cut strand of an owner is smaller than the rank of every leaving
run of the strand** (Section 14: an entering end reads the frame of its run and the leaving end reads the group term
computed by that node; the rank counts the passages of the strand through owners): the member threaded to the leaving
run reads the frame of the entering run, a passage. -/
theorem rkStep_terminal (hF : SegFacts listOne tsrc p)
    (hC : CouponFacts listOne X' NT carries transportLabel coreOf chartL p) (hopp : p.1.OppositeEnds)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hac : PassagesAcyclic NT (fun _ => terminalDatum listOne tsrc rail NT p) p)
    {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p v).1 = .inr r) {k : ℕ}
    (hk : k < (vertexAt p v).2.length) {i : ℕ} (hi : i < portLen p (portOf p v k))
    (h : portOffset p v k + i < (Expr.tgtEnds p.1.1 r).length)
    (hout : Expr.endOut (ownerLab listOne tsrc p (vertexAt p v)) (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] = true)
    {v' k' i' : ℕ}
    (hrp : recPort p (anc listOne tsrc rail p v r (Expr.tgtEnds p.1.1 r)[portOffset p v k + i]).1
      (anc listOne tsrc rail p v r (Expr.tgtEnds p.1.1 r)[portOffset p v k + i]).2 = some (v', k', i'))
    (hout' : Expr.endOut (ownerLab listOne tsrc p (vertexAt p v))
      (anc listOne tsrc rail p v r (Expr.tgtEnds p.1.1 r)[portOffset p v k + i]) = false)
    (hread : readAt NT (termDeco NT listOne tsrc rail p) p (portOf p v' k') i' = false) :
    ribbonRank NT (fun _ => terminalDatum listOne tsrc rail NT p) p
        (runLetter (fun _ => terminalDatum listOne tsrc rail NT p) p (portOf p v' k') i') <
      ribbonRank NT (fun _ => terminalDatum listOne tsrc rail NT p) p
        (runLetter (fun _ => terminalDatum listOne tsrc rail NT p) p (portOf p v k) i) := by
  set Dd := termDeco NT listOne tsrc rail p
  set dd : MacroState → RecipeDatum := fun _ => terminalDatum listOne tsrc rail NT p
  have hPF := portFacts_terminal hF hopp hports hOnce
  have hvm := vertexAt_mem p hv
  set e := (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] with he
  set a := anc listOne tsrc rail p v r e with ha
  obtain ⟨-, hlink, -⟩ := anc_spec (rail := rail) hPF hv hr e
  have hepos : e.1 ∈ Expr.positions p.1.1 r := Expr.mem_positions_of_tgtEnds p.1.1 (List.getElem_mem h)
  have hapos : a.1 ∈ Expr.positions p.1.1 r :=
    Expr.positions_of_linked p.1.1 listOne tsrc (Expr.linked_of_cutLinked hlink) hepos
  obtain ⟨r', hown', hk', hi', hget⟩ := recPort_spec hrp
  rw [ownerOf_vertex hF.nodup hv hr (Expr.addr_of_mem_positions p.1.1 hapos)] at hown'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hown')
  have hrib := port_mem_ribbons hF hv hk
  have hrib' := port_mem_ribbons hF hv hk'
  have hl1 : (Dd.portSegs p (portOf p v k)).length = portLen p (portOf p v k) := length_portSegs_terminal' hF hrib
  have hl2 : (Dd.portSegs p (portOf p v k')).length = portLen p (portOf p v k') := length_portSegs_terminal' hF hrib'
  have hi1 : i < (Dd.portSegs p (portOf p v k)).length := by rw [hl1]; exact hi
  have hi2 : i' < (Dd.portSegs p (portOf p v k')).length := by rw [hl2]; exact hi'
  have hrl1 : ribbonLen dd p (portOf p v k).1 = portLen p (portOf p v k) := ribbonLen_terminal hF dd hrib
  have hrl2 : ribbonLen dd p (portOf p v k').1 = portLen p (portOf p v k') := ribbonLen_terminal hF dd hrib'
  have hq : (vertexAt p v).2[k]? = some (portOf p v k) := by
    rw [portOf_eq p hk]
    exact List.getElem?_eq_getElem hk
  have hq' : (vertexAt p v).2[k']? = some (portOf p v k') := by
    rw [portOf_eq p hk']
    exact List.getElem?_eq_getElem hk'
  set s := (Dd.portSegs p (portOf p v k))[i] with hsdef
  have hs : (Dd.portSegs p (portOf p v k))[i]? = some s := List.getElem?_eq_getElem hi1
  -- the run of the leaving end leaves
  have hdir : s.2.2.1 = true := by
    have h1 := outOwner_terminal (rail := rail) hF hC hv hr hk hi h
    rw [hout, leavesAt_of_unit Dd p (len_portSegs_terminal _) hi1, List.getD_eq_getElem _ _ hi1] at h1
    exact h1.symm
  obtain ⟨-, -, -, hleaves, -⟩ := portSegs_getElem? NT dd p (portOf p v k) hs
  -- the member threaded to the leaving run
  have hnd := derivedDeco_portsNodup NT dd p hports _ hvm
  have hport : s ∈ (vertexAt p v).2.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p)) :=
    List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hq, List.mem_of_getElem? hs⟩
  have hidx : ((vertexAt p v).2.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p))).idxOf s =
      runPos dd p (vertexAt p v).2 k i := by
    have h1 := getElem?_flatMap_runIndex (portSegsAt (derivedSegs NT dd p) (wrapperAddr p)) (vertexAt p v).2 k i _
      hq hs
    obtain ⟨hlt, hget'⟩ := List.getElem?_eq_some_iff.mp h1
    rw [← hget', hnd.idxOf_getElem _ hlt]
    exact runIndex_eq_runPos NT dd p (vertexAt p v).2 k i
  have hmem : Dd.memOf p (vertexAt p v) s = (threaded NT dd p (vertexAt p v)).getD (runPos dd p (vertexAt p v).2 k i)
      .one := by
    show derivedMem NT dd p (vertexAt p v) s = _
    simp only [derivedMem, hport, hdir, hr, ↓reduceIte]
    rw [hidx]
  -- the frame of the entering run of the anchor
  have hKsum := sum_portSegs_terminal (rail := rail) (NT := NT) hF hv k
  have hK'sum := sum_portSegs_terminal (rail := rail) (NT := NT) hF hv k'
  have hlt' := List.getElem?_eq_some_iff.mp hget
  have hamem : a ∈ Expr.tgtEnds p.1.1 r := List.mem_of_getElem? hget
  have hidxa : (Expr.tgtEnds p.1.1 r).idxOf a = portOffset p v k' + i' := by
    obtain ⟨hlt2, hget2⟩ := hlt'
    have hget3 : (Expr.tgtEnds p.1.1 r)[portOffset p v k' + i'] = a := hget2
    rw [← hget3]
    exact (Expr.tgtEnds_nodup p.1.1 r (owner_nodup hF hvm hr)).idxOf_getElem _ hlt2
  have hrp' : resetPlace listOne tsrc rail NT p (vertexAt p v) ((Expr.tgtEnds p.1.1 r).idxOf a) = false := by
    rw [hidxa, ← hK'sum, resetPlace_run NT hq' hi2, ← readAt_of_unit NT Dd p (len_portSegs_terminal _) hi2]
    exact hread
  have hav : anchorValue listOne tsrc rail NT p (vertexAt p v) r a = .frame (portOffset p v k' + i') := by
    rw [hidxa] at hrp'
    unfold anchorValue
    simp only [hamem, hout', and_self, ↓reduceIte, hidxa, hrp', Bool.false_eq_true]
  have hfr := frames_leaving_sup (rail := rail) hF hC hports hvm hr hq hs hdir (portOffset p v k' + i') (by
    rw [hKsum, List.getD_eq_getElem _ _ h]
    show portOffset p v k' + i' ∈ (anchorValue listOne tsrc rail NT p (vertexAt p v) r a).frames
    rw [hav]
    exact List.mem_singleton_self _)
  rw [hmem] at hfr
  have hbehind : Behind NT dd p (runLetter dd p (portOf p v k) i) (runLetter dd p (portOf p v k') i') := by
    refine ⟨vertexAt p v, hvm, k, portOf p v k, i, k', portOf p v k', i', hq, hq', by rw [hrl1]; exact hi,
      by rw [hrl2]; exact hi', hleaves.symm.trans hdir, rfl, rfl, ?_⟩
    rw [← runIndex_eq_runPos NT dd p (vertexAt p v).2 k' i']
    have hsum2 : (((vertexAt p v).2.take k').map fun a =>
        (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) a).length).sum = portOffset p v k' := hK'sum
    rw [hsum2]
    exact hfr
  exact ribbonRank_lt NT dd p hac (runLetter_mem dd p hrib' (by rw [hrl2]; exact hi')) hbehind

/-- **The facts the starts of the cut graph read hold at a terminal state** (Section 12), with the ranks of
the ribbon letters of the runs. -/
theorem cutStartFacts_terminal (hF : SegFacts listOne tsrc p)
    (hC : CouponFacts listOne X' NT carries transportLabel coreOf chartL p) (hopp : p.1.OppositeEnds)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hac : PassagesAcyclic NT (fun _ => terminalDatum listOne tsrc rail NT p) p) :
    CutStartFacts NT (termDeco NT listOne tsrc rail p) listOne tsrc rail
      (fun q i => ribbonRank NT (fun _ => terminalDatum listOne tsrc rail NT p) p
        (runLetter (fun _ => terminalDatum listOne tsrc rail NT p) p q i)) p where
  ports := portFacts_terminal hF hopp hports hOnce
  reads := readSymm_terminal hF
  typed := fun v hv r hr => by
    have hvm := vertexAt_mem p hv
    exact ⟨(ownerLab_spec hF hvm hr).1, (hF.words _ hvm r hr).1, hF.tables _ hvm r hr⟩
  outOwner := fun v hv r hr k hk i hi h => outOwner_terminal hF hC hv hr hk hi h
  leavesDual := fun v hv k hk i hi => leavesDual_terminal hF hv hk hi
  rkDual := fun v hv k hk i hi => by
    rw [runLetter_dual_terminal hF _ hv hk hi]
  rkStep := fun v hv r hr k hk i hi h hout v' k' i' hrp hout' hread =>
    rkStep_terminal hF hC hopp hports hOnce hac hv hr hk hi h hout hrp hout' hread

end Terminal

end CutGraph

end SymPlGH.Record.Direct
