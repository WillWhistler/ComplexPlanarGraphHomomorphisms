module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubTracks
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalFirstCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubKeys
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubLateNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubRec
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalReading
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedWUnrot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedPortBlocks
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedBoxFace
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafExpBox
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafExpSteps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverBareRot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedCupBlocks
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverReroot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivNewPorts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeAbsentPrefix
public import SymPlGH.Paper.Section14RecordMoveShadedLeafHubBox
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedBoxEmpty

/-!
# The final digon: the faces before the last retirement are covered (Lemma
14.39(d))

The record before the last retirement (`Record.slHubDone`) has two faces.

* `W` reads the far sides of the fresh crossings of the hub. After the first retirement the record keeps the cover of
  its faces (`SLBoxedFacts.cover_fin₁`), and so does the record with the closed tree `th₀` of the hub as one tree, a
  re-rooting that renames nothing (`faceCover_reroot`). There `W` reads the items of `th₀` (`sl_final_reading`), each
  taken in by its entry of the contour (`slotsTo_tree`), and the fresh crossing of the entry reads at its far side what
  the entry reads (`Record.slHubDone_far_sideOcc`). The nodes written with or after the box of the hub occur neither in
  the content left by the leaf, a node of a prefix of the record (`Record.absent_of_prefix`), nor in the nodes of the
  items, which lie below the strings of the trees. So `W` is covered (`faceCoverAt_blocks`).
* The box face holds the box of the hub. When the hub has removed crossings the box ends on the cup of the last one,
  whose occurrences in the ports of its target stand at its target (`slCupChain_portBlocks`); otherwise it ends on the
  regrouping along the contour of `th₀`, the identity on the nodes of the entries, or it is the bare box of a tree with
  no target items (`slHubBox_ports_cover`). The box face being tracked, it is covered.

So the record before the last retirement keeps the cover of its faces (`slHubDone_cover_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

theorem flatten_singletons_hub {α : Type} : ∀ l : List α, (l.map fun a => [a]).flatten = l
  | [] => rfl
  | a :: l => by simp [flatten_singletons_hub l]

theorem fresh_keys_sl (ps : List (ℕ × ℕ)) :
    (ps.map (fun x => RTree.crossing x.1 x.2 true (.equality .nil))).flatMap RTree.keys = ps.map Prod.fst := by
  induction ps with
  | nil => rfl
  | cons x ps ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]
    simp [RTree.keys, RForest.keys]

/-! ## The cups of the removed crossings -/

section Cups

/-- **A nonempty chain of cups ends with the occurrences in the ports of its target at its target**: the last cup is a
step of the content. -/
theorem slCupChain_portBlocks (ws : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) {rf : Record × BVForm},
    cs ≠ [] → rf.2.node < rf.1.exprs.length → ∀ R : Record, (slCupChain ws cs rf).1.Extends R → R.WellTyped K →
    ∀ x t, Record.ExpAt Cat K R rf.2.node x t →
      ∃ x' t', Record.ExpAt Cat K R (slCupChain ws cs rf).2.node x' t' ∧
        ∀ Q, PortBlocks Cat R.program x' (Cat.ports R.program t') Q
  | [], _, h, _ => absurd rfl h
  | (_, k, p, inv) :: rest, rf, _, hc => by
    intro R hR hT y t hy
    simp only [slCupChain] at hR ⊢
    set rf₁ : Record × BVForm := ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2) with hrf₁
    have he : (cupAtStep k (slNearNode rf.1.program p inv).1 rf₁).1.exprs[rf₁.1.exprs.length + 1]? =
        some (.placeCup (slNearNode rf.1.program p inv).1 rf₁.2.node k) :=
      pushExprs_getElem? rf₁.1 (cupNodes rf₁.2 k (slNearNode rf.1.program p inv).1) 1 _ rfl
    have hR₂ := slExt_trans (slCupChain_ext ws rest _) hR
    obtain ⟨c₁, c₂, hs, hl, hpl⟩ := plusAt_placeCup (Cat := Cat) (K := K) hT (hR₂.getElem?_mg he)
      (Nat.lt_succ_of_lt hc) hy.1 hy.2
    have hy₂ : Record.ExpAt Cat K R (cupAtStep k (slNearNode rf.1.program p inv).1 rf₁).2.node _ _ := ⟨hpl, hl⟩
    by_cases hrest : rest = []
    · subst hrest
      exact ⟨_, _, hy₂, fun Q => portBlocks_of_sbStep (SbStep.cup _ k hs) Q⟩
    · have hlt := (SLStepE.cup (Cat := Cat) (K := K) k (p := (slNearNode rf.1.program p inv).1) (rf := rf₁) hc).lt
      exact slCupChain_portBlocks ws rest hrest hlt R hR hT _ _ hy₂

end Cups

/-! ## The box of the hub -/

section Box

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The box of the hub ends on its cups, on its regrouping or is bare** (see the head of the file): its node has an
expansion whose target carries the occurrences in its ports, by identity leaves or at the target. -/
theorem slHubBox_ports_cover {r : Record} {d N N' : ℕ} {R : Record} (hl : Cat.WordsListed R.program)
    (hold : Cat.OldWords R.program) (hT : R.WellTyped K) (hcov : R.Covered Cat K)
    (hext : (r.slBoxH ops scale d N N').1.Extends R)
    (hbare : (r.slTh₀ d).clearStubs.contour = [] → ∀ l, (r.slHubTree d).items = some l → dualItems l = []) :
    ∃ x t, Record.ExpAt Cat K R (r.slBoxH ops scale d N N').2.node x t ∧
      (PortsOut Cat R.program x (Cat.ports R.program t) ∨ ∀ Q, PortBlocks Cat R.program x (Cat.ports R.program t) Q) := by
  set rf := r.slRf₃ ops scale d N with hrf
  set rb := slBoxOf ops scale (!r.graph.slSide d) (r.slHubTree d) N' rf.1 with hrb
  set cs := (r.slTh₀ d).clearStubs.contour.reverse with hcs
  set rg := slRegroup cs rb with hrg
  set cups := slStubCups rf.1.program (r.slTh₀ d) (r.slStubs d) with hcups
  have hbox : r.slBoxH ops scale d N N' = slCupChain rf.1.program cups rg := rfl
  rw [hbox] at hext ⊢
  have hextg : rg.1.Extends R := slExt_trans (slCupChain_ext _ _ _) hext
  have hextb : rb.1.Extends R := slExt_trans (slRegroup_ext _ _) hextg
  obtain ⟨hlt, xb, tb, hxb⟩ := Record.slBoxOf_expAt (Cat := Cat) (K := K) ops scale _ _ N' rf.1 hl hold hT hcov hextb
  by_cases hcu : cups = []
  · have e : slCupChain rf.1.program cups rg = rg := by rw [hcu]; rfl
    rw [e]
    by_cases hc0 : cs = []
    · have e2 : rg = rb := by rw [hrg, hc0]; unfold slRegroup; simp
      rw [e2]
      have hcs0 : (r.slTh₀ d).clearStubs.contour = [] := List.reverse_eq_nil_iff.mp hc0
      have htb := slBoxOf_tgt_nil (K := K) ops scale _ _ N' _ (hbare hcs0) hextb hxb.2
      subst htb
      refine ⟨xb, [], hxb, .inl ?_⟩
      have hpo := portsOut_nil_of_legs (Cat := Cat) hl hold hT hcov hxb.2
      rw [nodeTagged_of_plusAt Cat K hxb.1] at hpo
      exact hpo
    · obtain ⟨-, -, h₃⟩ := slRegroup_expAt (Cat := Cat) (K := K) hc0 hlt
      have hx' := h₃ R hextg hT xb tb hxb
      refine ⟨_, _, hx', .inl ?_⟩
      set qs := (slRegroupNodes rb.1.program cs).1 with hqs
      have hqne : qs ≠ [] := by
        intro h
        have := slRegroupNodes_fst_length rb.1.program cs
        rw [← hqs, h] at this
        exact hc0 (List.length_eq_zero_iff.mp this.symm)
      obtain ⟨q₀, qs₀, hq₀⟩ := List.exists_cons_of_ne_nil hqne
      rw [ports_nodes_sl, hq₀, identChainE_eq_idPorts]
      exact (portsOut_idPorts _).comp xb
  · obtain ⟨-, hltg, h₃⟩ := Record.slRegroup_expAt' (Cat := Cat) (K := K) cs hlt
    obtain ⟨xg, tg, hxg⟩ := h₃ R hextg hT xb tb hxb
    obtain ⟨x', t', hx', hpb⟩ := slCupChain_portBlocks (Cat := Cat) (K := K) rf.1.program cups hcu hltg R hext hT xg tg
      hxg
    exact ⟨x', t', hx', .inr hpb⟩

end Box

/-! ## The far sides of the fresh crossings of the hub -/

namespace Record

section Far

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N N' : ℕ)

/-- **An occurrence of an old node in the port of an entry of the contour of `th₀` is one at the far side of its
fresh crossing** in the record before the last retirement: the fresh crossing has the inverse passage on the node of
the dual string of the entry. -/
theorem slHubDone_far_sideOcc (hF : Cat.FlatCat) (hBR : Backward R.program)
    (hnd : ((r.slHubDone ops scale R d N N').rtrees.flatMap RTree.keys).Nodup)
    (hNV : ∃ more, R.program = (r.slNVH ops scale d N N').2 ++ more) {j : ℕ}
    (hj : j < (r.slPsH ops scale R d N N').length) (hjV : j < (r.slTh₀ d).contour.length) {q : ℕ}
    (hq : q < (r.slBoxH ops scale d N N').1.program.length) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q)
      (Cat.flatAddr R.program ((r.slTh₀ d).contour[j]).1, ((r.slTh₀ d).contour[j]).2)) :
    Record.SideOcc Cat (r.slHubDone ops scale R d N N') q ((r.slPsH ops scale R d N N')[j]).1 1 kd := by
  set PS := r.slPsH ops scale R d N N' with hPS
  set x := PS[j] with hx
  have hxm : x ∈ PS := List.getElem_mem hj
  have hx2 : x.2 = (r.slNVH ops scale d N N').1.getD j 0 := by
    have e := slPsH_snd ops scale r R d N N'
    rw [← hPS] at e
    have := congrArg (fun l => l.getD j 0) e
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      Option.getD_some] at this
    rw [List.getD_eq_getElem?_getD]; exact this
  set U := RTree.crossing x.1 x.2 true (.equality .nil) with hU
  have hUm : U ∈ (r.slHubDone ops scale R d N N').rtrees := by
    show U ∈ (r.slHubV d ++ PS.map fun y : ℕ × ℕ => (0, RTree.crossing y.1 y.2 true (.equality .nil))).map Prod.snd ++ _
    exact List.mem_append_left _ (List.mem_map.mpr ⟨(0, U), List.mem_append_right _ (List.mem_map.mpr ⟨x, hxm, rfl⟩),
      rfl⟩)
  have hzf : ((⟨x.1, some true, x.2⟩ : RItem), (x.2, true)) ∈ U.zitems := by
    simp [U, RTree.zitems, RForest.zitems]
  have hsd := Record.sideDual_zitems hnd hUm hzf
  simp only [RItem.sideCode, farSide] at hsd
  have hcr : (x.1, x.2) ∈ Record.crossingItems (r.slHubDone ops scale R d N N') :=
    List.mem_flatMap.mpr ⟨U, hUm, by simp [U, RTree.crossingsKN, RForest.crossingsKN]⟩
  refine ⟨.inl ⟨x.2, hcr, by omega⟩, x.2, .inl hcr, ?_⟩
  rw [hsd]
  obtain ⟨more, hmore'⟩ := hNV
  have hmore : R.program = (slRegroupNodes (r.slBoxH ops scale d N N').1.program (r.slTh₀ d).contour).2 ++ more :=
    hmore'
  have hx2' : x.2 = (slRegroupNodes (r.slBoxH ops scale d N N').1.program (r.slTh₀ d).contour).1.getD j 0 := hx2
  show kd ∈ portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q) (Cat.flatAddr R.program x.2, true)
  rcases slRegroupNodes_entry (r.slBoxH ops scale d N N').1.program (r.slTh₀ d).contour j hjV with
    ⟨hb, he⟩ | ⟨hb, hge, hlt, hd⟩
  · rw [List.getD_eq_getElem _ _ hjV] at hb he
    rw [hx2', he]
    rw [hb] at hk; exact hk
  · rw [List.getD_eq_getElem _ _ hjV] at hb hd
    have hxlt : x.2 < R.program.length := by rw [hmore, hx2', List.length_append]; omega
    have hdR : R.program[x.2]? = some (.dual ((r.slTh₀ d).contour[j]).1) := by
      rw [hmore, hx2', List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, ← hd,
        List.getD_eq_getElem _ _ hlt]
    have hqR : q < R.program.length := by
      rw [hmore, List.length_append]
      obtain ⟨m, hm⟩ := slRegroupNodes_grow (r.slBoxH ops scale d N N').1.program (r.slTh₀ d).contour
      rw [hm, List.length_append]
      omega
    have hne : x.2 ≠ q := by rw [hx2']; omega
    rw [portOccs_dual_node (Cat := Cat) hF hBR hxlt hqR hne hdR kd]
    rw [hb] at hk; exact hk

end Far

end Record

/-! ## The cover of the faces before the last retirement -/

section Run

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp}
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
  {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}

set_option maxHeartbeats 4000000 in
/-- **The record before the last retirement of the final digon keeps the cover of its faces**, from the facts of the
record after the box (see the head of the file). -/
theorem slHubDone_cover_of (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (laws : KitLaws Kt letters decs)
    (PL : PassLaws Kt letters) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) (hBF : DetachedBoxForm K Kt letters decs test scale)
    {x : Input D} {r r' : Record} {d N N' : ℕ} (hH : Holds D K Kt letters decs PM x r)
    (ha : Applies r .shadedLeaf d) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hH' : Holds D K Kt letters decs PM x r') (hcov' : Record.Covered Cat K r') (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N')
    (HB : SLBoxedFacts Cat K ops scale r r' d N) :
    FaceCover Cat K (r.slHubDone ops scale r' d N N') := by
  set s := r.slHubDone ops scale r' d N N' with hs
  set S := r.slHubRec ops scale r' d N with hSd
  set ps := r.slPsH ops scale r' d N N' with hps
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hSh := slShape_of_denotes hde hu hI ha
  obtain ⟨hflen, hW0⟩ := sl_final_shape ops test scale hH ha hop hH' hfin
  have h4 : r.graph.count = 4 := by
    obtain ⟨-, hg, -, -, hcase'⟩ := shadedLeafOp_some ops test scale hop
    have hvt : r'.vertexTrees = [] := by
      rcases hcase' with ⟨-, -, hv, -, -⟩ | ⟨hf', -⟩
      · exact hv
      · rw [hfin] at hf'; cases hf'
    obtain ⟨-, -, -, -, -, -, -, -, -, nm', Dt', _, _, st', hden', hu', -, -, -, -⟩ := hH'
    have h0 := count_zero_of_denotes hden' hu' hvt
    have := slCode_count hde ha
    rw [← hg, h0] at this; omega
  obtain ⟨h2, hst⟩ := sl_final_layout hde hu hI ha hfin h4
  -- the pipeline of the hub
  obtain ⟨nm₁, Dt₁, _, _, e₁, st₁, ds₁, c₁, y₁, k₁, hAt, -⟩ := slAt_of_holds D hH ha (.inr hside)
  obtain ⟨hok, -, hbe, hcB⟩ := hAt.hub_pipe laws hK PL ops M hbl hBF hfin hside hN hN'
  obtain ⟨-, -, -, -, -, hit, -, hne, hdw, -⟩ := hAt.hub_box laws hBF hfin hside hN'
  have htrk := slHubFacts_tracks laws hK PL hrot M hbl hBF hH ha hop hH' hfin hside hN hN'
  obtain ⟨N₁, N₁', h₁, h₁', hp', he', -, -⟩ := shadedLeafOpAt_final_pipeline ops test scale hop hfin
  rw [hN] at h₁; cases h₁
  rw [hN'] at h₁'; cases h₁'
  obtain ⟨⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩, ⟨more, hmore⟩⟩ := slRetBox_ext_retire ops scale (!r.graph.slSide d) (r.slHubTree d)
    (r.slTh₀ d) N' (r.slStubs d) (r.slTh₀ d).contour 0 none (r.slRf₃ ops scale d N)
  have hXB : (r.slBoxH ops scale d N N').1.Extends r' :=
    ⟨⟨m₁, by rw [hp']; exact hm₁⟩, ⟨n₁, by rw [he']; exact hn₁⟩⟩
  have hsp : r'.program = (r.slNVH ops scale d N N').2 ++ more := by rw [hp']; exact hmore
  refine (faceCover_iff_at _).mpr fun f hf => ?_
  have hf2 : f < 2 := hf
  rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl
  · -- the face `W`
    obtain ⟨-, hkS, hk₁⟩ := sl_hub_keys_facts ops scale x r r' d N hH ha hside
    have hE := sl_sbE_ne hde hu ha
    have hcov₁ : FaceCover Cat K (r.slFin₁ ops scale r' d N) := HB.cover_fin₁ hflen hW0 hF
    have hRI := Record.slHubRec_rerootItems ops scale r r' d N hside hSh.ix_lt hSh.ix_ne hI.stretchesKeyed.1 hE hk₁
    have hcovS : FaceCover Cat K S := faceCover_reroot hRI hcov₁
    have hthS : r.slTh₀ d ∈ S.rtrees := by
      show _ ∈ (((r.sbRrTrees d).set (r.sbParts d).iy ((r.sbParts d).vy.1.1, .equality .nil)).set
        (r.sbParts d).ix ((r.sbParts d).vx.1.1, r.slTh₀ d)).map Prod.snd ++ _
      refine List.mem_append_left _ (List.mem_map.mpr ⟨((r.sbParts d).vx.1.1, r.slTh₀ d), ?_, rfl⟩)
      exact List.mem_iff_getElem?.mpr ⟨_, List.getElem?_set_self (by simp [Record.sbRrTrees, hSh.ix_lt])⟩
    set n₀ := (r.slBoxH ops scale d N N').1.program.length with hn₀
    have hF2 := List.forall₂_iff_get.mp (slotsTo_tree (Cat := Cat) hkS hthS n₀)
    have hlc : (r.slTh₀ d).ritems.length = (r.slTh₀ d).contour.length := by
      have := hF2.1; rw [List.length_map] at this; exact this
    have hNVl : (r.slNVH ops scale d N N').1.length = (r.slTh₀ d).contour.length := slRegroupNodes_len_rn _ _
    have hpsl : ps.length = (r.slTh₀ d).contour.length := by
      have := congrArg List.length (Record.slPsH_snd ops scale r r' d N N')
      rw [List.length_map] at this
      rw [this, hNVl]
    have hwl := slRegroupNodes_word_list (R := r') (r.slBoxH ops scale d N N').1.program (r.slTh₀ d).contour hcB
      ⟨more, hsp⟩
    -- the keys of the record before the last retirement
    have hkD : (s.rtrees.flatMap RTree.keys).Nodup := by
      have hT := slHubDone_trees ops scale r r' d N N' hst
      have hV := slHubV_nil r d h2 hSh.ix_lt hSh.iy_lt hSh.ix_ne
      rw [Record.rtrees_eq_trees, hT, List.flatMap_append, flatMap_nil_trees _ rfl _ hV, fresh_keys_sl,
        List.nil_append]
      exact Record.slPsH_keys ops scale r r' d N N'
    -- the bounds of the nodes
    have hLLn : (r.sbParts d).sLL.2.length ≤ n₀ := by
      have h1 := Record.sl_sLL_le hI d
      obtain ⟨m₂, hm₂⟩ := Record.slRf₂_prog_ex ops r d
      obtain ⟨⟨a, ha'⟩, -⟩ := slExt_trans (slRetBox_ext ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N
        (r.slStubs d) (r.slV d) (some (r.slCfine d)) (r.slRf₂ ops d))
        (slRetBox_ext_retire ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d)
          (r.slNX d) (some (r.slCfine d)) (r.slRf₂ ops d)).1
      obtain ⟨⟨b, hb⟩, -⟩ := hbe
      have e3 : (r.slRf₃ ops scale d N).1.program = (r.slRf₂ ops d).1.program ++ a := ha'
      have l1 := congrArg List.length hb
      have l2 := congrArg List.length e3
      have l3 := congrArg List.length hm₂
      simp only [List.length_append] at l1 l2 l3
      omega
    have h3n : (r.slRf₃ ops scale d N).1.program.length ≤ n₀ := by
      obtain ⟨⟨b, hb⟩, -⟩ := hbe
      have l1 := congrArg List.length hb
      simp only [List.length_append] at l1
      omega
    have hbel := Record.slHubRec_belowLL ops scale hI hfin hside r' N
    have hlow : ∀ κ p', ((κ, p') ∈ Record.crossingItems S ∨ ∃ d', (κ, p', d') ∈ Record.readoutItems S) →
        p' < (r.sbParts d).sLL.2.length := by
      rintro κ p' (h | ⟨d', h⟩)
      · unfold Record.crossingItems at h
        obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp h
        exact RTree.crossKN_below u (hbel u hu) _ hm
      · unfold Record.readoutItems at h
        obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp h
        exact RTree.readKND_below u (hbel u hu) _ hm
    have hext₃ : (r.slRf₃ ops scale d N).1.Extends S :=
      slExt_trans hbe (⟨hXB.1, hXB.2⟩ : (r.slBoxH ops scale d N N').1.Extends S)
    -- the reading of `W` with the closed tree of the hub as one tree
    have hZ := sl_final_reading hH ha hfin hside
    have hrr : Record.faceReading (S.faces.getD 0 ([], [], 0)) =
        ((r.slTh₀ d).ritems.map fun it => [it]).flatten ++ [] := by
      show Record.faceReading (_, [r.slBoxSg d ++ r.slBoxM d ++ r.slBoxCr d], _) = _
      rw [faceReading_single, hZ, List.append_nil, flatten_singletons_hub]
    have hrr' : Record.faceReading (s.faces.getD 0 ([], [], 0)) = slFarIts ps ++ [] := by
      show Record.faceReading (_, [slFarIts ps], _) = _
      rw [faceReading_single, List.append_nil]
    -- the keys and sides of the reading
    have hnd : ((((r.slTh₀ d).ritems.map fun it => [it]).flatten ++ []).map fun (it : RItem) => (it.key, it.sideCode)).Nodup := by
      have h0 := HB.nd
      have hsub : ((r.slBoxSg d ++ r.slBoxM d ++ r.slBoxCr d).map RItem.vacPair).Sublist
          ((((slFarIts (r.slBoxPs ops scale r' d N) ++ (r.slBoxSg d ++ r.slBoxM d)) ++
            (r.slBoxCr d ++ (slNearIts (r.slBoxPs ops scale r' d N)).reverse))).map RItem.vacPair) :=
        ((List.sublist_append_right _ _).append (List.sublist_append_left _ _)).map _
      have h1 := h0.sublist hsub
      rw [hZ] at h1
      rw [List.append_nil, flatten_singletons_hub]
      set g : ℕ × Option Bool → ℕ × ℕ := fun x => (x.1, match x.2 with
        | some false => nearSide
        | some true => farSide
        | none => readSide) with hg
      have hginj : Function.Injective g := by
        rintro ⟨a, sa⟩ ⟨b, sb⟩ hab
        simp only [hg, Prod.mk.injEq] at hab
        obtain ⟨rfl, h2⟩ := hab
        rcases sa with _ | _ | _ <;> rcases sb with _ | _ | _ <;>
          first | rfl | (simp [nearSide, farSide, readSide] at h2)
      have e : (r.slTh₀ d).ritems.map (fun it => (it.key, it.sideCode)) =
          ((r.slTh₀ d).ritems.map RItem.vacPair).map g := by
        rw [List.map_map]
        refine List.map_congr_left fun it _ => ?_
        rcases it with ⟨k', _ | _ | _, p'⟩ <;> rfl
      rw [e]; exact h1.map hginj
    refine faceCoverAt_blocks (r := S) (r' := s) rfl (f := 0) (ι := 0) (show 0 < 2 by decide) (show 0 < 1 by decide)
      rfl rfl (Bl := (r.slTh₀ d).ritems.map fun it => [it]) (A := slFarIts ps) (C := []) hrr hrr'
      (by rw [List.length_map, slFarIts, List.length_map, hpsl, hlc]) ?_ hnd (n₀ := n₀) ?_ ?_
      (fun it hit => by cases hit) ((faceCover_iff_at _).mp hcovS 0 (show 0 < 1 by decide))
    · -- the letters of the blocks
      intro j hj hj'
      have hjc : j < (r.slTh₀ d).contour.length := by rw [← hF2.1]; exact hj
      have hS2 := (hF2.2 j hj (by rw [← hF2.1]; exact hj)).2
      simp only [List.get_eq_getElem] at hS2
      rw [hS2]
      have hjP : j < ps.length := by rw [hpsl]; exact hjc
      have hjN : j < (r.slNVH ops scale d N N').1.length := by rw [hNVl]; exact hjc
      have hnode : (slFarIts ps)[j].node = (r.slNVH ops scale d N N').1[j] := by
        simp only [slFarIts, List.getElem_map]
        have h1 := List.getElem_of_eq (Record.slPsH_snd ops scale r r' d N N') (i := j) (by simpa using hjP)
        simp only [List.getElem_map] at h1
        exact h1
      have hwj' := List.getElem_of_eq hwl (i := j) (by rw [List.length_map]; exact hjN)
      simp only [List.getElem_map] at hwj'
      show (Cat.flatW (r'.program.word _)).length = (Cat.flatW (crossWord r'.program _ _)).length
      rw [hnode]
      have e1 : r'.program.word (r.slNVH ops scale d N N').1[j] =
          WordNode.dualWord (crossWord r'.program ((r.slTh₀ d).contour[j]).1 ((r.slTh₀ d).contour[j]).2) := hwj'
      rw [e1, flatW_dual_length_sl]
    · -- the nodes written with or after the box of the hub
      intro q hq hq' _ B hB
      cases B with
      | content f' B =>
        obtain ⟨hf', hO⟩ := hB
        have hf0 : f' = 0 := by have : S.faces.length = 1 := rfl; omega
        subst hf0
        exact (Record.absent_of_prefix hCat hNew hK ⟨hok.backward, hok.below⟩ hext₃ hI'.exprBackward hcov'
          hok.sound.1 (le_trans h3n hq) hq').1 B hO
      | side κ c off rev =>
        obtain ⟨-, p', hp', hk⟩ := hB
        have hplt := hlow κ p' hp'
        have e0 := portOccs_node_later (Cat := Cat) (ws := S.program) hF hI'.backward hq' (lt_of_lt_of_le hplt (le_trans hLLn hq))
          (S.sideDual κ c)
        rw [e0] at hk
        simp at hk
    · -- the blocks
      intro j hj hj' i hi q sd hq hso
      have hjc : j < (r.slTh₀ d).contour.length := by rw [← hF2.1]; exact hj
      have hk := (hF2.2 j hj hjc).1 i (by simpa using hi) q sd hq (by simpa using hso)
      simp only [List.get_eq_getElem] at hk
      have hjP : j < ps.length := by rw [hpsl]; exact hjc
      have := Record.slHubDone_far_sideOcc (Cat := Cat) ops scale r r' d N N' hF hI'.backward hkD ⟨more, hsp⟩ hjP
        hjc hq hk
      simpa [slFarIts, RItem.sideCode, farSide] using this
  · -- the box face
    obtain ⟨tD, htD⟩ := htrk.2
    have hbare : (r.slTh₀ d).clearStubs.contour = [] → ∀ l, (r.slHubTree d).items = some l → dualItems l = [] := by
      intro hcs l hl
      rw [hit] at hl
      cases hl
      rw [hcs] at hdw
      exact itemsWord_nil_of_ne (by rw [hdw]; rfl) fun z hz => (hne z hz).2
    obtain ⟨xb, tb, hxb, hpb⟩ := slHubBox_ports_cover (Cat := Cat) (K := K) ops scale (r := r) (d := d) (N := N) (N' := N') (R := s) (hWL _) (hOW _)
      hI'.typed hcov' (⟨hXB.1, hXB.2⟩ : (r.slBoxH ops scale d N N').1.Extends s) hbare
    have hc1 : Record.faceContent s 1 = (r.slBoxH ops scale d N N').2.node := rfl
    have htb : tb = tD := by
      have h1 := htD.legs
      rw [hc1, hxb.2] at h1
      simpa using h1
    subst htb
    have hnt : Record.nodeTagged Cat K s (Record.faceContent s 1) = xb := by
      rw [hc1]; exact nodeTagged_of_plusAt Cat K hxb.1
    rcases hpb with hpo | hpb
    · exact htD.faceCoverAt hI'.typed (by rw [hnt]; exact hpo)
    · exact htD.faceCoverAt_portBlocks (hWL _) (hOW _) hI'.typed hcov' fun q _ => by rw [hnt]; exact hpb _

end Run

end SymPlGH.Paper.Section14Record
