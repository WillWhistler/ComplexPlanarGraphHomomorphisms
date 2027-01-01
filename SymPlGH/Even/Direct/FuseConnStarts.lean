module

public import SymPlGH.Even.Direct.FuseConnWalk

/-!
# The node starts of the fused owner continue node starts of the disk

Lemma 14.23 (a strand is a path through the nodes with one start;
the fusion of a disk replaces its nodes by one owner).

A node start of the fused owner is an old letter of a boundary port at which its strand leaves the owner and meets no
other port of the fused recipe. Walk back from it through the disk, alternating between the strands of the owners and
the internal ribbons (`walkPartner`): every step joins its slots through the disk (`walkPartner_elimJoin`), flips the
direction of the labelled segment and keeps its label (`walkPartner_flip`). The walk stops at a slot without a partner
of the next kind. A boundary slot reached by an owner step would be joined through the disk to the start, so joined to
it by the fused recipe (`fusedNode_nfConn`), which joins the start to no other port: the walk stops at a letter leaving
a node of the disk with no partner through it, a node start of the disk with the label of the start (`FuseStartEnd`).
That start is the start itself or lies on an internal ribbon, which no node of the new state reads. So the node starts
of the new state continue those of the state: a start of a node outside the disk continues itself, a start of the fused
owner the start at the end of its walk, distinct starts distinct ones (`fuseWrite_newNodeStarts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **A move without events keeps the labelled segments of the ports.** -/
theorem portLabels_afterMove_nil (st : MacroState) (d : Macro) (q : ℕ × Bool) :
    portLabels (st.afterMove d []) q = portLabels st q :=
  portLabels_congr (p := st) (p' := st.afterMove d []) rfl (List.append_nil _) q

/-- **A move without events keeps the labels of the letters.** -/
theorem positionLabel_afterMove_nil (st : MacroState) (d : Macro) (x : ℕ × ℕ) :
    positionLabel (st.afterMove d []) x = positionLabel st x := by
  show ((replayRecord (startsLabelled st.strands) (st.wiring ++ []) x.1)[x.2]?).map Prod.snd = _
  rw [List.append_nil]
  rfl

variable {O IO : List _} {Bd : List (ℕ × Bool)}

/-- **A step of the walk joins its slots through the disk.** -/
theorem walkPartner_elimJoin {st : MacroState} (wf : st.1.WellFormed) {Z : List MacroVertex}
    (hn : st.1.2.2.Perm (O ++ Z))
    (kinds' : ∀ v ∈ O, X.FuseNode (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd)
      (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd))) v) :
    ∀ u c d, walkPartner (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd))) IO O st.1.1 listOne tsrc u c =
        some d →
      ElimJoin (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc
        (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd))) (X.fuseStart st.1 O IO Bd) IO [] c d
  | true, c, d, h => by
      obtain ⟨hI, hk, rfl⟩ := ribPartner_spec h
      exact Or.inr ⟨c.1.1, hI, List.not_mem_nil, rfl, rfl, rfl, hk, rfl⟩
  | false, c, d, h => by
      obtain ⟨v, hv, r, hr, j, j', hj, hj', -, hc⟩ := nodePartner_spec h
      have inO : v ∈ st.1.2.2 := hn.symm.subset (List.mem_append_left _ hv)
      obtain ⟨i, hi, hOi⟩ := List.getElem_of_mem hv
      have hcw : r.Conn (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc (true, j) (true, j') :=
        (Expr.conn_congr r (fun w hw => (WordProgram.word_append _ _
          (Expr.addresses_lt r (wf.recipes v inO r hr) w hw)).symm) _ _).mp hc
      exact Or.inl ⟨(v.2, initPay T (X.fuseF st.1 O IO Bd) (X.fusePA st.1 O IO Bd) (X.fuseRowAddr st.1 O IO Bd) i v),
        List.mem_mapIdx.mpr ⟨i, hi, by rw [hOi]⟩, X.nfConn_initPay _ _ _ i (kinds' v hv) hr hj hj' hcw⟩

omit [Field K] [StarRing K] in
/-- **A step of the walk stays among the slots of the disk.** -/
theorem walkPartner_mem {word : ℕ → Word} {ws : WordProgram} (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) :
    ∀ u c d, walkPartner word IO O ws listOne tsrc u c = some d → c ∈ fuseRowSlots word (O.flatMap Prod.snd) →
      d ∈ fuseRowSlots word (O.flatMap Prod.snd)
  | true, c, d, h, _ => by
      obtain ⟨hI, hk, rfl⟩ := ribPartner_spec h
      refine mem_fuseRowSlots.mpr ⟨ports.symm.subset (List.mem_append_left _ (mem_bothEnds.mpr hI)), ?_⟩
      simp only
      omega
  | false, c, d, h, _ => by
      obtain ⟨v, hv, r, -, j, j', -, hj', -, -⟩ := nodePartner_spec h
      obtain ⟨hq, hk⟩ := mem_fuseRowSlots.mp (List.mem_of_getElem? hj')
      exact mem_fuseRowSlots.mpr ⟨List.mem_flatMap.mpr ⟨v, hv, hq⟩, hk⟩

/-- **A step of the walk flips the direction of the labelled segment and keeps its label** (Section 14): across a ribbon
the letter is read from its other end, and through an owner typed by the labels of its ports the strand runs the other
way. -/
theorem walkPartner_flip {st : MacroState} {word : ℕ → Word} {Z : List MacroVertex} (hn : st.1.2.2.Perm (O ++ Z))
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd))
    (hlab : ∀ q ∈ O.flatMap Prod.snd, (portLabels st q).length = (word q.1).length)
    (hown : OwnerLabels listOne tsrc st) (hO : ∀ v ∈ O, ∀ r, v.1 = .inr r → r.TablesOnce st.1.1 listOne tsrc) :
    ∀ u c d, walkPartner word IO O st.1.1 listOne tsrc u c = some d →
      slotDir st d = !slotDir st c ∧ slotLab st d = slotLab st c
  | true, c, d, h => by
      obtain ⟨hI, hk, rfl⟩ := ribPartner_spec h
      have hq : c.1 ∈ O.flatMap Prod.snd := ports.symm.subset (List.mem_append_left _ (mem_bothEnds.mpr hI))
      have hl := hlab c.1 hq
      obtain ⟨z, hz⟩ : ∃ z, (portLabels st c.1)[c.2]? = some z :=
        ⟨_, List.getElem?_eq_getElem (by rw [hl]; exact hk)⟩
      have hm := getElem?_portLabels_mate st c.1 (k := c.2) (by rw [hl]; exact hk)
      rw [hl, hz, Option.map_some] at hm
      refine ⟨?_, ?_⟩
      · simp only [slotDir, hm, hz, Option.map_some, Option.getD_some, LabelSeg.dual]
      · simp only [slotLab, hm, hz, Option.map_some, LabelSeg.dual]
  | false, c, d, h => by
      obtain ⟨v, hv, r, hr, j, j', hj, hj', hne, hc⟩ := nodePartner_spec h
      have inO : v ∈ st.1.2.2 := hn.symm.subset (List.mem_append_left _ hv)
      obtain ⟨z, z', h₁, h₂, h₃, h₄⟩ :=
        Expr.ownerTyped_conn_flow st.1.1 listOne tsrc (hown v inO r hr) (hO v hv r hr) hc hne
      have hl : ∀ q ∈ v.2, (portLabels st q).length = (word q.1).length := fun q hq =>
        hlab q (List.mem_flatMap.mpr ⟨v, hv, hq⟩)
      rw [getElem?_flatMap_portLabels hl hj] at h₁
      rw [getElem?_flatMap_portLabels hl hj'] at h₂
      refine ⟨?_, ?_⟩
      · simp only [slotDir, h₁, h₂, Option.map_some, Option.getD_some, h₄]
      · simp only [slotLab, h₁, h₂, Option.map_some, h₃]

/-- **The start at the end of the walk back from a letter `x` of a boundary port**: a node start `y` of the state with
the label of `x` in the new state, read by a slot of the disk joined through the disk to a boundary slot reading `x`. -/
def FuseStartEnd (T : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (st s' : MacroState)
    (word : ℕ → Word) (O : List MacroVertex) (Bd : List (ℕ × Bool))
    (EJ : (ℕ × Bool) × ℕ → (ℕ × Bool) × ℕ → Prop) (x y : ℕ × ℕ) : Prop :=
  y ∈ oldStarts T listOne tsrc st ∧ positionLabel st y = positionLabel s' x ∧
    ∃ c d, c ∈ fuseRowSlots word Bd ∧ fuseSlotPlace word c = x ∧ DiskSlot word O d y ∧ Relation.EqvGen EJ c d

open Classical in
/-- **The node starts of the new state continue node starts of the state** (Lemma 14.23: a strand has one
start): a start of a node outside the disk is a start of the state, and a start of the fused owner continues the start
at the end of its walk back through the disk, with its label; distinct starts continue distinct ones. -/
theorem fuseWrite_newNodeStarts (htr : T.TransportContinues listOne tsrc) (st : MacroState) (O Z : List MacroVertex)
    (IO : List ℕ) (Bd : List (ℕ × Bool)) (wf : st.1.WellFormed) (hn : st.1.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode st.1.1 (macroWord st.1) v) (recNodes : ∀ v ∈ O, T.RecordNode st.1 v)
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO)
    (bdNd : (Bd.map Prod.fst).Nodup) (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ st.1.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord st.1 e))
    (plane : PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse])) (joined : RowsJoined (O.map Prod.snd) Bd)
    (hown : OwnerLabels listOne tsrc st) (hO : ∀ v ∈ O, ∀ r, v.1 = .inr r → r.TablesOnce st.1.1 listOne tsrc)
    (lens : ∀ e ∈ IO ++ Bd.map Prod.fst,
      (replayRecord (startsLabelled st.strands) st.wiring e).length = (macroWord st.1 e).length) :
    NewNodeStarts T listOne tsrc st (st.afterMove (X.fuseWrite st.1 O IO Bd) []) := by
  obtain ⟨-, -, -, -, rowEq, -, -, -, prog, -, words', -⟩ :=
    X.fuseWrite_spec st.1 O IO Bd wf hn kinds ports nd bd_out bdNd in_names oldBased plane joined
  obtain ⟨kinds', -⟩ := X.fuseWrite_nodes st.1 O IO Bd wf hn kinds ports
  set word := macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd)) with hword
  set s' := st.afterMove (X.fuseWrite st.1 O IO Bd) [] with hs'
  set EJ := ElimJoin (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc word (X.fuseStart st.1 O IO Bd) IO [] with hEJ
  -- the ribbons of the disk
  have inO : ∀ v ∈ O, v ∈ st.1.2.2 := fun v hv => hn.symm.subset (List.mem_append_left _ hv)
  have sub : O.Subperm st.1.2.2 := (List.sublist_append_left O Z).subperm.trans hn.symm.subperm
  have count2 : ∀ e ∈ IO, (portList O).count e = 2 := by
    intro e he
    have hb : e ∉ Bd.map Prod.fst := by
      intro h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact bd_out q hq he
    rw [(portList_of_ports ports).count_eq]
    simp [List.count_append, List.count_eq_one_of_mem nd he, List.count_eq_zero_of_not_mem hb]
  have port_in : ∀ q ∈ O.flatMap Prod.snd, q.1 ∈ IO ++ Bd.map Prod.fst := by
    intro q hq
    rcases List.mem_append.mp (ports.subset hq) with h | h
    · exact List.mem_append_left _ (mem_bothEnds.mp h)
    · exact List.mem_append_right _ (List.mem_map_of_mem h)
  have wordEq : ∀ e ∈ IO ++ Bd.map Prod.fst, word e = macroWord st.1 e := fun e he =>
    macroWord_extendWords st.1 wf _ e (in_names e he)
  have hlab : ∀ q ∈ O.flatMap Prod.snd, (portLabels st q).length = (word q.1).length := by
    intro q hq
    rw [wordEq _ (port_in q hq), ← lens _ (port_in q hq)]
    unfold portLabels
    split_ifs <;> simp [dualLabels]
  have hlen : ∀ c ∈ fuseRowSlots word (O.flatMap Prod.snd),
      (replayRecord (startsLabelled st.strands) st.wiring c.1.1).length = (word c.1.1).length := fun c hc => by
    rw [wordEq _ (port_in _ (mem_fuseRowSlots.mp hc).1)]
    exact lens _ (port_in _ (mem_fuseRowSlots.mp hc).1)
  have bdNd' : Bd.Nodup := List.Nodup.of_map Prod.fst bdNd
  have ndO : (O.flatMap Prod.snd).Nodup := ports.nodup_iff.mpr (List.nodup_append.mpr ⟨nodup_bothEnds nd, bdNd',
    fun a ha b hb e => bd_out b hb (e ▸ mem_bothEnds.mp ha)⟩)
  have bdInO : ∀ q ∈ Bd, q ∈ O.flatMap Prod.snd := fun q hq => ports.symm.subset (List.mem_append_right _ hq)
  have bdSlot : ∀ {c}, c ∈ fuseRowSlots word Bd → c ∈ fuseRowSlots word (O.flatMap Prod.snd) := fun hc =>
    mem_fuseRowSlots.mpr ⟨bdInO _ (mem_fuseRowSlots.mp hc).1, (mem_fuseRowSlots.mp hc).2⟩
  have offIO : ∀ {c}, c ∈ fuseRowSlots word (O.flatMap Prod.snd) → c.1.1 ∉ IO → c ∈ fuseRowSlots word Bd := by
    intro c hc hI
    obtain ⟨hq, hk⟩ := mem_fuseRowSlots.mp hc
    rcases List.mem_append.mp (ports.subset hq) with h | h
    · exact absurd (mem_bothEnds.mp h) hI
    · exact mem_fuseRowSlots.mpr ⟨h, hk⟩
  have bdUnique : ∀ {c c'}, c ∈ fuseRowSlots word Bd → c' ∈ fuseRowSlots word Bd →
      fuseSlotPlace word c = fuseSlotPlace word c' → c = c' := by
    intro c c' hc hc' e
    rcases fuseSlotPlace_inj (mem_fuseRowSlots.mp hc).2 (mem_fuseRowSlots.mp hc').2 e with h | ⟨-, h₂, h₃, -, -⟩
    · exact h
    · exfalso
      have e' := List.inj_on_of_nodup_map bdNd (mem_fuseRowSlots.mp hc).1 (mem_fuseRowSlots.mp hc').1 h₂.symm
      rw [e'] at h₃
      cases hb : c'.1.2 <;> simp [hb] at h₃
  -- the labels and the words of the new state
  have labS' : ∀ q, portLabels s' q = portLabels st q := portLabels_afterMove_nil st _
  have posS' : ∀ x, positionLabel s' x = positionLabel st x := positionLabel_afterMove_nil st _
  have bdName : ∀ q ∈ Bd, q.1 ∈ st.1.2.1.map Prod.fst := fun q hq =>
    in_names q.1 (List.mem_append_right _ (List.mem_map_of_mem hq))
  have wordS' : ∀ q ∈ Bd, macroWord s'.1 q.1 = word q.1 := fun q hq => by
    rw [hword, macroWord_extendWords st.1 wf _ q.1 (bdName q hq)]
    exact words' q.1 (bdName q hq) (bd_out q hq)
  have slotsS' : fuseRowSlots (macroWord s'.1) Bd = fuseRowSlots word Bd :=
    fuseRowSlots_congr fun q hq => by rw [wordS' q hq]
  have hlBd : ∀ q ∈ Bd, (portLabels st q).length = (word q.1).length := fun q hq => hlab q (bdInO q hq)
  have nodesS' : s'.1.2.2 = eraseAll st.1.2.2 O ++ [X.fusedOwner st.1 O IO Bd] := rfl
  -- a start of the fused owner: its slot, leaving, with no other port on its strand
  have startData : ∀ {x}, x ∈ nodeStartsAt T listOne tsrc s' (X.fusedOwner st.1 O IO Bd) →
      ∃ c j, (fuseRowSlots word Bd)[j]? = some c ∧ fuseSlotPlace word c = x ∧ slotDir st c = true ∧
        ∀ j' < (fuseRowSlots word Bd).length, j' ≠ j →
          ¬ (X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2).Conn s'.1.1 listOne tsrc
            (true, j) (true, j') := by
    intro x hx
    simp only [nodeStartsAt, fusedOwner] at hx
    obtain ⟨j, hj, hjx⟩ := List.mem_filterMap.mp hx
    obtain ⟨-, hcond⟩ := List.mem_filter.mp hj
    obtain ⟨hdir, hnone⟩ := of_decide_eq_true hcond
    rw [rowEq] at hjx hdir hnone
    have hplen : (Bd.flatMap (portPlaces s')).length = (fuseRowSlots word Bd).length := by
      rw [show Bd.flatMap (portPlaces s') = Bd.flatMap (wordPlaces (macroWord s'.1)) from rfl, flatMap_wordPlaces,
        List.length_map, slotsS']
    rw [getElem?_flatMap_portPlaces, slotsS'] at hjx
    obtain ⟨c, hcj, hcx⟩ := Option.map_eq_some_iff.mp hjx
    have hcB : c ∈ fuseRowSlots word Bd := List.mem_of_getElem? hcj
    have hlabs : Bd.flatMap (portLabels s') = Bd.flatMap (portLabels st) := List.flatMap_congr fun q _ => labS' q
    rw [hlabs, getElem?_flatMap_portLabels hlBd hcj] at hdir
    refine ⟨c, j, hcj, ?_, ?_, fun j' hj' hne => hnone j' (by rw [hplen]; exact hj') hne⟩
    · rw [← hcx]
      exact (fuseSlotPlace_congr (by rw [wordS' _ (mem_fuseRowSlots.mp hcB).1])).symm
    · unfold slotDir
      rw [Option.map_eq_some_iff] at hdir
      obtain ⟨z, hz, hz2⟩ := hdir
      simp [hz, hz2]
  -- the boundary slots joined through the disk to the slot of a start of the fused owner
  have startUnique : ∀ {c : (ℕ × Bool) × ℕ} {j : ℕ}, (fuseRowSlots word Bd)[j]? = some c →
      (∀ j' < (fuseRowSlots word Bd).length, j' ≠ j →
        ¬ (X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2).Conn s'.1.1 listOne tsrc
          (true, j) (true, j')) →
      ∀ {c'}, c' ∈ fuseRowSlots word Bd → Relation.EqvGen EJ c c' → c' = c := by
    intro c j hcj hnone c' hc' hcc'
    have hcB : c ∈ fuseRowSlots word Bd := List.mem_of_getElem? hcj
    obtain ⟨i, i', hi, hi', hconn⟩ := X.fusedNode_nfConn st.1 O IO Bd wf hn kinds ports nd bd_out bdNd in_names
      oldBased plane joined htr hcB hc' hcc'
    rw [rowEq] at hi hi'
    have ndS := nodup_fuseRowSlots word bdNd'
    obtain rfl : i = j := (idxOf_eq_of_getElem? ndS hi).symm.trans (idxOf_eq_of_getElem? ndS hcj)
    by_cases hii : i' = i
    · subst hii
      rw [hi] at hi'
      exact (Option.some.inj hi').symm
    · exfalso
      refine hnone i' (List.getElem?_eq_some_iff.mp hi').1 hii ?_
      rw [show s'.1.1 = st.1.1 ++ X.fuseMoreOf st.1 O IO Bd from prog]
      exact Expr.conn_comp_of_second _ listOne tsrc hconn
  -- the walk back from a start of the fused owner ends at a start of the disk
  have walkStart : ∀ {x}, x ∈ nodeStartsAt T listOne tsrc s' (X.fusedOwner st.1 O IO Bd) →
      ∃ y, FuseStartEnd T listOne tsrc st s' word O Bd EJ x y := by
    intro x hx
    obtain ⟨c, j, hcj, hcx, hcdir, hnone⟩ := startData hx
    have hcB : c ∈ fuseRowSlots word Bd := List.mem_of_getElem? hcj
    have hcD := bdSlot hcB
    have hrib : walkPartner word IO O st.1.1 listOne tsrc (!(c, false).2) (c, false).1 = none := by
      have hI : c.1.1 ∉ IO := bd_out _ (mem_fuseRowSlots.mp hcB).1
      simp [walkPartner, ribPartner, hI]
    obtain ⟨L, ⟨y, u⟩, ht, hnt, hflip, htD⟩ := pairSeq_end (f := slotDir st) (walkPartner_inv ndO hO)
      (fun u c d h => (walkPartner_flip hn ports hlab hown hO u c d h).1) hrib
      (fuseRowSlots word (O.flatMap Prod.snd)) (walkPartner_mem ports) hcD
    have hjoin := pairSeq_rel (Q := EJ) (X.walkPartner_elimJoin wf hn kinds') L ht
    have hlabEq := pairSeq_keep (g := slotLab st)
      (fun u c d h => (walkPartner_flip hn ports hlab hown hO u c d h).2) L ht
    simp only at hjoin hlabEq hflip htD hnt
    rw [hcdir] at hflip
    cases u with
    | true =>
        exfalso
        have hyI : y.1.1 ∉ IO := fun hI => by
          simp [walkPartner, ribPartner, hI, (mem_fuseRowSlots.mp htD).2] at hnt
        obtain rfl := startUnique hcj hnone (offIO htD hyI) hjoin
        simp [hcdir] at hflip
    | false =>
        have hyN : nodePartner word O st.1.1 listOne tsrc y = none := by simpa [walkPartner] using hnt
        have hydir : slotDir st y = true := by simpa using hflip
        obtain ⟨hyq, hyk⟩ := mem_fuseRowSlots.mp htD
        obtain ⟨v, hv, hyv⟩ := List.mem_flatMap.mp hyq
        have hyw : word y.1.1 = macroWord st.1 y.1.1 := wordEq _ (port_in _ hyq)
        obtain ⟨z, hz, hz2⟩ : ∃ z, (portLabels st y.1)[y.2]? = some z ∧ z.2.2 = true := by
          obtain ⟨z, hz⟩ : ∃ z, (portLabels st y.1)[y.2]? = some z :=
            ⟨_, List.getElem?_eq_getElem (by rw [hlab _ hyq]; exact hyk)⟩
          refine ⟨z, hz, ?_⟩
          simpa [slotDir, hz] using hydir
        -- the place of the slot as a place of the state
        have hpl : ∀ {row : List (ℕ × Bool)}, (∀ q ∈ row, q.1 ∈ IO ++ Bd.map Prod.fst) → ∀ {jj : ℕ},
            (fuseRowSlots word row)[jj]? = some y →
              (row.flatMap (portPlaces st))[jj]? = some (fuseSlotPlace word y) := by
          intro row hrow jj hjj
          have hcong : ∀ q ∈ row, (macroWord st.1 q.1).length = (word q.1).length := fun q hq => by
            rw [wordEq _ (hrow q hq)]
          rw [getElem?_flatMap_portPlaces, fuseRowSlots_congr hcong, hjj, Option.map_some]
          exact congrArg some (fuseSlotPlace_congr (by rw [hyw]))
        have hyOld : OldPlace T st (fuseSlotPlace word y) := by
          have hlt := fuseSlotPlace_snd_lt (word := word) hyk
          rw [hyw] at hlt
          refine ⟨(macroWord st.1 y.1.1)[(fuseSlotPlace word y).2], ?_, (oldBased _ (port_in _ hyq)).1 _
            (List.getElem_mem _)⟩
          rw [fuseSlotPlace_fst]
          exact List.getElem?_eq_getElem hlt
        have hyStart : fuseSlotPlace word y ∈ nodeStartsAt T listOne tsrc st v := by
          rcases recNodes v hv with ⟨l, hl, e⟩ | ⟨r, e, -⟩
          · have hnot : ¬ (l = T.hostPass ∨ l = T.strip false ∨ l = T.strip true) := by
              rintro (h | h | h)
              · exact T.hostPassApart.1 (h ▸ hl)
              · exact (T.stripDistinct.2 false).2.2.2 (h ▸ hl)
              · exact (T.stripDistinct.2 true).2.2.2 (h ▸ hl)
            simp only [nodeStartsAt, e, hnot, ↓reduceIte]
            have hy0 : (fuseRowSlots word [y.1])[y.2]? = some y := by
              rw [fuseRowSlots_cons, fuseRowSlots, List.flatMap_nil, List.append_nil,
                getElem?_fuseSlots hyk]
            have hpp : (portPlaces st y.1)[y.2]? = some (fuseSlotPlace word y) := by
              have h := hpl (row := [y.1]) (fun q hq => by rw [List.mem_singleton.mp hq]; exact port_in _ hyq) hy0
              simpa using h
            refine List.mem_flatMap.mpr ⟨y.1, hyv, List.mem_filterMap.mpr ⟨(fuseSlotPlace word y, z),
              List.mem_iff_getElem?.mpr ⟨y.2, List.getElem?_zip_eq_some.mpr ⟨hpp, hz⟩⟩, by simp [hz2]⟩⟩
          · have hyvS : y ∈ fuseRowSlots word v.2 := mem_fuseRowSlots.mpr ⟨hyv, hyk⟩
            obtain ⟨jy, hjy⟩ := List.mem_iff_getElem?.mp hyvS
            have hvIn : ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst := fun q hq =>
              port_in q (List.mem_flatMap.mpr ⟨v, hv, hq⟩)
            have hplace := hpl hvIn hjy
            have hl : ∀ q ∈ v.2, (portLabels st q).length = (word q.1).length := fun q hq =>
              hlab q (List.mem_flatMap.mpr ⟨v, hv, hq⟩)
            have hjlt : jy < (v.2.flatMap (portPlaces st)).length := (List.getElem?_eq_some_iff.mp hplace).1
            simp only [nodeStartsAt, e]
            refine List.mem_filterMap.mpr ⟨jy, List.mem_filter.mpr ⟨List.mem_range.mpr hjlt, decide_eq_true ⟨?_, ?_⟩⟩,
              hplace⟩
            · rw [getElem?_flatMap_portLabels hl hjy, hz, Option.map_some, hz2]
            · intro j' hj' hne hc
              have hslen : (v.2.flatMap (portPlaces st)).length = (fuseRowSlots word v.2).length := by
                rw [show v.2.flatMap (portPlaces st) = v.2.flatMap (wordPlaces (macroWord st.1)) from rfl,
                  flatMap_wordPlaces, List.length_map,
                  fuseRowSlots_congr (word' := word) fun q hq => by rw [wordEq _ (hvIn q hq)]]
              obtain ⟨d', hd'⟩ : ∃ d', (fuseRowSlots word v.2)[j']? = some d' :=
                ⟨_, List.getElem?_eq_getElem (by rw [← hslen]; exact hj')⟩
              have hpart := nodePartner_eq ndO hO ⟨v, hv, r, e, jy, j', hjy, hd', hne.symm, hc⟩
              rw [hyN] at hpart
              cases hpart
        refine ⟨fuseSlotPlace word y, List.mem_filter.mpr ⟨?_, decide_eq_true hyOld⟩, ?_, c, y, hcB, hcx, ⟨htD, rfl⟩,
          hjoin⟩
        · rw [nodeStartPlaces_eq]
          exact List.mem_flatMap.mpr ⟨v, inO v hv, hyStart⟩
        · have e₁ := map_fst_portLabels (hlen y htD) hyk
          have e₂ := map_fst_portLabels (hlen c hcD) (mem_fuseRowSlots.mp hcD).2
          have e₃ : (positionLabel st (fuseSlotPlace word y)).map some = (positionLabel st x).map some := by
            rw [← e₁, ← hcx, ← e₂]
            exact hlabEq
          rw [posS']
          exact Option.map_injective (Option.some_injective _) e₃
  -- a start at the end of a walk off the internal ribbons is the start of the walk
  have endBd : ∀ {x y}, x ∈ nodeStartsAt T listOne tsrc s' (X.fusedOwner st.1 O IO Bd) →
      FuseStartEnd T listOne tsrc st s' word O Bd EJ x y → y.1 ∉ IO → y = x := by
    intro x y hx hW hyI
    obtain ⟨-, -, c, d, hcB, hcx, ⟨hdD, hdy⟩, hcd⟩ := hW
    obtain ⟨c₀, j, hc₀j, hc₀x, -, hnone⟩ := startData hx
    have hc₀B : c₀ ∈ fuseRowSlots word Bd := List.mem_of_getElem? hc₀j
    obtain rfl : c = c₀ := bdUnique hcB hc₀B (hcx.trans hc₀x.symm)
    have hdB : d ∈ fuseRowSlots word Bd := offIO hdD (by rw [← fuseSlotPlace_fst word d, hdy]; exact hyI)
    rw [← hdy, startUnique hc₀j hnone hdB hcd, hcx]
  -- the starts of the new state
  have caseStart : ∀ x ∈ oldStarts T listOne tsrc s', x ∈ oldStarts T listOne tsrc st ∨
      x ∈ nodeStartsAt T listOne tsrc s' (X.fusedOwner st.1 O IO Bd) := by
    intro x hx
    obtain ⟨hxs, hold⟩ := List.mem_filter.mp hx
    rw [nodeStartPlaces_eq, nodesS'] at hxs
    obtain ⟨u, hu, hxu⟩ := List.mem_flatMap.mp hxs
    rcases List.mem_append.mp hu with hu | hu
    · left
      have huS : u ∈ st.1.2.2 := (eraseAll_sublist' _ _).subset hu
      have portsU : ∀ q ∈ u.2, macroWord s'.1 q.1 = macroWord st.1 q.1 := fun q hq =>
        words' q.1 (wf.ports u huS q hq)
          (fun hI => eraseAll_away st.1 wf O sub q.1 (count2 q.1 hI) u hu (List.mem_map_of_mem hq))
      have hkeep := nodeStartsAt_congr T listOne tsrc (p := st) (p' := s') portsU (fun q _ => labS' q)
        (fun r hr w hw => by
          rw [show s'.1.1 = st.1.1 ++ X.fuseMoreOf st.1 O IO Bd from prog]
          exact WordProgram.word_append _ _ (Expr.addresses_lt r (wf.recipes u huS r hr) w hw))
      rw [hkeep] at hxu
      obtain ⟨q, hq, hxq⟩ := mem_nodeStartsAt T listOne tsrc hxu
      obtain ⟨hx1, -⟩ := mem_portPlaces hxq
      have hold' : OldPlace T st x := by
        have h0 : OldPlace T s' x := of_decide_eq_true hold
        unfold OldPlace at h0 ⊢
        rw [hx1, ← portsU q hq, ← hx1]
        exact h0
      exact List.mem_filter.mpr ⟨by rw [nodeStartPlaces_eq]; exact List.mem_flatMap.mpr ⟨u, huS, hxu⟩,
        decide_eq_true hold'⟩
    · right
      obtain rfl := List.mem_singleton.mp hu
      exact hxu
  -- a start of the new state reads no internal ribbon
  have notIO : ∀ x ∈ oldStarts T listOne tsrc s', x.1 ∉ IO := by
    intro x hx hI
    obtain ⟨hxs, -⟩ := List.mem_filter.mp hx
    rw [nodeStartPlaces_eq, nodesS'] at hxs
    obtain ⟨u, hu, hxu⟩ := List.mem_flatMap.mp hxs
    obtain ⟨q, hq, hxq⟩ := mem_nodeStartsAt T listOne tsrc hxu
    obtain ⟨hx1, -⟩ := mem_portPlaces hxq
    rcases List.mem_append.mp hu with hu | hu
    · exact eraseAll_away st.1 wf O sub q.1 (count2 q.1 (hx1 ▸ hI)) u hu (List.mem_map_of_mem hq)
    · obtain rfl := List.mem_singleton.mp hu
      have hqB : q ∈ Bd := by rw [← rowEq]; exact hq
      exact bd_out q hqB (hx1 ▸ hI)
  -- the continuation of the starts
  let fmap : ℕ × ℕ → Option (ℕ × ℕ) := fun x =>
    if x ∈ oldStarts T listOne tsrc st then some x else
      if h : ∃ y, FuseStartEnd T listOne tsrc st s' word O Bd EJ x y then some (Classical.choose h) else none
  have fused_of : ∀ {x}, x ∈ oldStarts T listOne tsrc s' → x ∉ oldStarts T listOne tsrc st →
      x ∈ nodeStartsAt T listOne tsrc s' (X.fusedOwner st.1 O IO Bd) := fun hx hxs =>
    (caseStart _ hx).resolve_left hxs
  have fmap_end : ∀ {x y}, x ∉ oldStarts T listOne tsrc st → fmap x = some y →
      FuseStartEnd T listOne tsrc st s' word O Bd EJ x y := by
    intro x y hxs hy
    simp only [fmap, hxs, ↓reduceIte] at hy
    split_ifs at hy with hW
    obtain rfl := Option.some.inj hy
    exact Classical.choose_spec hW
  refine ⟨fmap, fun x hx y hy => ?_, fun x hx x' hx' y hy hy' => ?_, fun x hx hnone => ?_⟩
  · by_cases hxs : x ∈ oldStarts T listOne tsrc st
    · simp only [fmap, hxs, ↓reduceIte, Option.some.injEq] at hy
      subst hy
      exact ⟨hxs, posS' x⟩
    · obtain ⟨h₁, h₂, -⟩ := fmap_end hxs hy
      exact ⟨h₁, h₂.symm⟩
  · by_cases hxs : x ∈ oldStarts T listOne tsrc st <;> by_cases hxs' : x' ∈ oldStarts T listOne tsrc st
    · simp only [fmap, hxs, hxs', ↓reduceIte, Option.some.injEq] at hy hy'
      rw [hy, hy']
    · simp only [fmap, hxs, ↓reduceIte, Option.some.injEq] at hy
      subst hy
      exact endBd (fused_of hx' hxs') (fmap_end hxs' hy') (notIO x hx)
    · simp only [fmap, hxs', ↓reduceIte, Option.some.injEq] at hy'
      subst hy'
      exact (endBd (fused_of hx hxs) (fmap_end hxs hy) (notIO x' hx')).symm
    · obtain ⟨-, -, c, d, hcB, hcx, hd, hcd⟩ := fmap_end hxs hy
      obtain ⟨-, -, c', d', hcB', hcx', hd', hcd'⟩ := fmap_end hxs' hy'
      obtain ⟨c₀, j, hc₀j, hc₀x, -, hnone⟩ := startData (fused_of hx hxs)
      obtain rfl : c = c₀ := bdUnique hcB (List.mem_of_getElem? hc₀j) (hcx.trans hc₀x.symm)
      have hdd := diskSlot_same (listOne := listOne) (tsrc := tsrc) (ws := st.1.1 ++ X.fuseMoreOf st.1 O IO Bd)
        (nodes₀ := X.fuseStart st.1 O IO Bd) ports bdNd hd hd'
      have hcc' : Relation.EqvGen EJ c c' := Relation.EqvGen.trans _ _ _ hcd
        (Relation.EqvGen.trans _ _ _ hdd (Relation.EqvGen.symm _ _ hcd'))
      rw [← hcx, ← hcx', startUnique hc₀j hnone hcB' hcc']
  · exfalso
    rcases caseStart x hx with hxs | hxf
    · simp [fmap, hxs] at hnone
    · by_cases hxs : x ∈ oldStarts T listOne tsrc st
      · simp [fmap, hxs] at hnone
      · obtain ⟨y, hy⟩ := walkStart hxf
        simp only [fmap, hxs, ↓reduceIte] at hnone
        split_ifs at hnone with hW
        exact hW ⟨y, hy⟩

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
