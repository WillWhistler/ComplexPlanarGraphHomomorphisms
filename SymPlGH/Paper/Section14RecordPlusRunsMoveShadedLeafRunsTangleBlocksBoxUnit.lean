module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxNames

/-!
# The facts of a box with no legs put into a box (Lemma 14.40, (R3); Lemma 14.22)

The facts that a tree put into a box (`Record.treeBoxed`) asks of the box follow from the facts of the expansion of
the box alone (`treeBoxed_inputs_of_facts`). The box of a closed tree whose normal form has no legs (`slUnitBox`), with
the cups of the crossings removed from the tree before its normal form, has these facts (`unitCoarse_facts`), and so
does the box of the hub or of the leaf when its tree in normal form is the empty equality tensor
(`slCoarse_eq_unit`, `slBoxH_eq_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The facts of a box put into a box, from the facts of its expansion** (see the head of the file). -/
theorem treeBoxed_inputs_of_facts {R : Record} {c : ℕ} {t₀ : RTree} {n₀ : ℕ} (hn₀ : n₀ ≤ R.program.length)
    {x : CExpr P.R.signature} {ta : List Item} (hx : Record.ExpAt Cat K R c x ta)
    (hs : SSpec (Cat.plusProgram R.program) x 0 (mapTreeLen Cat R.program t₀) (mapTreePart Cat R.program t₀))
    (hw : itemsWord R.program ta = mapTreeWord R.program t₀)
    (hF : ∀ q, q < n₀ → 0 < Record.itemLen Cat R q →
      FreshRepX Cat R.program x (Cat.ports R.program ta) (Cat.flatAddr R.program q))
    (hRr : TgtRunsAt Cat R.program x (Cat.ports R.program ta))
    (hG : ∀ q, q < n₀ → GoodOn Cat R.program x 0 (Cat.flatAddr R.program q) (NoEnd Cat R.program x 0)) :
    ∃ (π : TPt → TPt) (ta : List Item),
      Tangle (Cat.plusProgram R.program)
        (Record.nodeTagged Cat K R c) 0 π ∧
      (runSrc (Cat.plusProgram R.program)
        (Record.nodeTagged Cat K R c) 0).length = 0 ∧
      (runTgt (Cat.plusProgram R.program)
        (Record.nodeTagged Cat K R c) 0).length =
        mapTreeLen Cat R.program t₀ ∧
      (∀ j, j < mapTreeLen Cat R.program t₀ → (match mapTreePart Cat R.program t₀ j with
        | some j' => π (.t j) = .t j'
        | none => ∃ x, π (.t j) = .e x)) ∧
      R.exprLegs K c = some ([], ta) ∧
      itemsWord R.program ta = mapTreeWord R.program t₀ ∧
      ∀ (R' : Record) (i : ℕ) (kf : ℕ → ℕ), R'.program = R.program → R'.exprs = R.exprs →
        ∀ (wp : ℕ → ℕ × Bool), Record.BoxPorts Cat R' t₀ wp n₀ →
        (∀ j, j < t₀.ritems.length → (Record.crossingInvs (R'.treeBoxed i t₀ kf
          c)).lookup (kf j) =
          some (!Record.sideDual R' (tItem t₀ j).key (tItem t₀ j).sideCode)) →
        (∀ j, j < t₀.ritems.length → (tItem t₀ j).node < R'.program.length) →
        boxPortList t₀ wp = Cat.ports R'.program ta →
        (∀ q, n₀ ≤ q → q < R'.program.length → ∀ B B',
          Record.WBlockAt Cat K (R'.treeBoxed i t₀ kf c) q B →
          Record.WBlockAt Cat K (R'.treeBoxed i t₀ kf c) q B' →
          Record.WChainLinked Cat K (R'.treeBoxed i t₀ kf c) q B B') →
        Record.TreeBox Cat K R' (R'.treeBoxed i t₀ kf c) t₀ kf π →
        Record.TreeBoxBlocks Cat K R' (R'.treeBoxed i t₀ kf c) t₀ kf n₀ := by
  have hbox := nodeTagged_of_expAt hx
  obtain ⟨π, h1, h2, h3, h4⟩ := id hs
  have h1' := h1
  have h3' := h3
  refine ⟨π, ta, by rw [hbox]; exact h1, by rw [hbox]; exact h2, by rw [hbox]; exact h3, h4, hx.2, hw,
    fun R' i kf hp he wp hP hsdF hnd hW hN H => ?_⟩
  have hc : Record.faceContent (R'.treeBoxed i t₀ kf c) R'.faces.length = c := by
    unfold Record.faceContent; rw [Record.treeBoxed_getD_box]
  have hx' : Record.ExpAt Cat K (R'.treeBoxed i t₀ kf c) (Record.faceContent (R'.treeBoxed i t₀ kf c) R'.faces.length)
      x ta := by
    rw [hc]; exact expAt_congr_pe (by rw [Record.treeBoxed_program, hp]) (by rw [Record.treeBoxed_exprs, he]) hx
  have hlen : ∀ q, 0 < Record.itemLen Cat R' q → 0 < Record.itemLen Cat R q := fun q h => by
    unfold Record.itemLen at h ⊢; rw [hp] at h; exact h
  refine H.treeBoxBlocks_of_box hP (by rw [hp]; exact hn₀) hsdF hnd hx' hW (fun q hq hn => ?_) ?_
    (fun q hq hn => ?_) hN
  · rw [hp]; exact hF q hq (hlen q hn)
  · rw [hp]; exact hRr
  · rw [hp]
    intro TB TB' hB hB' j j' hj hpart hxj hxj'
    have hqr : q < R.program.length := by omega
    have hQ : 0 < Cat.qLen R.program (Cat.flatAddr R.program q) := by
      have := hlen q hn; rw [itemLen_eq_qLen hqr] at this; exact this
    have hπ := h4 j hj
    rw [hpart] at hπ
    obtain ⟨B'', hB'', hx'', hc⟩ := pair_of_tangleS h1' (hG q hq) (by rw [h3']; exact hj) hπ hB hQ hxj
    have e' : B'' = TB' := tgt_block_unique hRr hQ hB'' hB' hx'' hxj'
    subst e'
    exact hc

section Unit

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The box with no legs regrouped along an empty contour, with its cups.** -/
abbrev unitCoarse (ops : KitFormOps K Kt letters bank Gen) (t₀ : RTree) (stubs : List (ℕ × ℕ × Bool)) (r : Record) :
    Record × BVForm :=
  slCupChain r.program (slStubCups r.program t₀ stubs) (slRegroup t₀.clearStubs.contour.reverse (slUnitBox ops r))

/-- **The facts of the box with no legs, with its cups**: a state paired as the map of the tree before its normal form,
every occurrence chained to its target, its target read by runs of leaves, its joins carrying the occurrences. -/
theorem unitCoarse_facts (ops : KitFormOps K Kt letters bank Gen) (t₀ : RTree) (stubs : List (ℕ × ℕ × Bool))
    (r : Record) (hcs : t₀.clearStubs.contour = []) (hnodes : ∀ x ∈ t₀.contour, x.1 < r.program.length)
    (hk : t₀.keys.Nodup) (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross)
    {R : Record} (hR : (unitCoarse ops t₀ stubs r).1.Extends R)
    (hT : R.WellTyped K) (hsome : ∀ j, j < R.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R j = some x)
    (hw₀ : WidthOK Cat R.program t₀) {n₀ : ℕ} (hn₀ : n₀ ≤ R.program.length) :
    ∃ x ta, Record.ExpAt Cat K R (unitCoarse ops t₀ stubs r).2.node x ta ∧
      SSpec (Cat.plusProgram R.program) x 0 (mapTreeLen Cat R.program t₀) (mapTreePart Cat R.program t₀) ∧
      itemsWord R.program ta = mapTreeWord R.program t₀ ∧
      (∀ q, q < n₀ → 0 < Record.itemLen Cat R q →
        FreshRepX Cat R.program x (Cat.ports R.program ta) (Cat.flatAddr R.program q)) ∧
      TgtRunsAt Cat R.program x (Cat.ports R.program ta) ∧
      (∀ q, q < n₀ → GoodOn Cat R.program x 0 (Cat.flatAddr R.program q) (NoEnd Cat R.program x 0)) := by
  set n := r.exprs.length with hn
  set rb := slUnitBox ops r with hrb
  have hreg : slRegroup t₀.clearStubs.contour.reverse rb = rb := by
    unfold slRegroup; rw [hcs]; simp
  have hR' : (slCupChain r.program (slStubCups r.program t₀ stubs) rb).1.Extends R := by
    have := hR; simp only [unitCoarse] at this; rw [hreg] at this; exact this
  have hnode : (unitCoarse ops t₀ stubs r).2.node = (slCupChain r.program (slStubCups r.program t₀ stubs) rb).2.node := by
    simp only [unitCoarse]; rw [hreg]
  rw [hnode]
  set es : List ENode := [.fixed ops.unitTag [] [], .scalar ops.qConst n, .fixed ops.unitTag [] [],
    .scalar ops.qConst (n + 2)] with hes
  have hrb1 : rb.1 = r.pushExprs es := rfl
  have hrb2 : rb.2.node = n + 3 := rfl
  have hge : ∀ i (e : ENode), es[i]? = some e → rb.1.exprs[n + i]? = some e := fun i e h => by
    rw [hrb1]; exact pushExprs_getElem? r es i e h
  have hrb_lt : rb.2.node < rb.1.exprs.length := by
    have := (List.getElem?_eq_some_iff.mp (hge 3 _ rfl)).1; rw [hrb2]; exact this
  have hpg : r.program.length ≤ rb.1.program.length := by rw [hrb1, Record.pushExprs_program]
  have hcupn : ∀ c ∈ slStubCups r.program t₀ stubs, c.2.2.1 < rb.1.program.length := by
    intro c hc
    obtain ⟨b, hb⟩ := slStubCups_nodes r.program t₀ stubs hk hmine c hc
    exact lt_of_lt_of_le (hnodes (c.2.2.1, b) hb) hpg
  obtain ⟨eC, -, expC⟩ := slCupChain_chainE (Cat := Cat) (K := K) r.program (slStubCups r.program t₀ stubs) hrb_lt hcupn
  have hRb : rb.1.Extends R := slExt_trans eC hR'
  have hR2 := hRb.getElem?_mg (hge 2 _ rfl)
  have hR3 := hRb.getElem?_mg (hge 3 _ rfl)
  obtain ⟨x0, hx0⟩ := hsome (n + 2) (List.getElem?_eq_some_iff.mp hR2).1
  obtain ⟨k, hkf, rfl⟩ := plusAt_fixed_shape (Cat := Cat) (K := K) hR2 hx0
  obtain ⟨hl3, hp3⟩ := plusAt_scalar_sl Cat K hR3 (by omega)
  have hl2 : R.exprLegs K (n + 2) = some ([], []) := by
    obtain ⟨hj, hej⟩ := exprs_get_of_getElem? hR2
    rw [exprLegs_eq K R (n + 2) hj, hej]; rfl
  have hfw := Cat.fixed_words _ _ _ k hkf
  have hu : ∀ a ∈ Cat.flatW (legWord R.program []), a ∈ Cat.letters := by simp [legWord, PlusCatalogue.flatW]
  obtain ⟨π0, h01, h02, h03, -, -⟩ := wrapOcc_ends (Cat := Cat) R.program (n + 2) 0 k _ _ hu hu
    (by rw [hfw.1]; simp [PlusCatalogue.flatW]) (by rw [hfw.2]; simp [PlusCatalogue.flatW]) 0
  set base := Cat.wrapOcc R.program (Cat.legTag R.program (n + 2) 0) k (Cat.flatW (legWord R.program []))
    (Cat.flatW (legWord R.program []))
  have htl : (runTgt (Cat.plusProgram R.program) base 0).length = 0 := by
    rw [h03]; simp [legWord, PlusCatalogue.flatW]
  have hs0 : SSpec (Cat.plusProgram R.program) base 0 (lamW Cat (mapTreeWord R.program t₀.clearStubs))
      (mapTreePart Cat R.program t₀.clearStubs) := by
    have hz : lamW Cat (mapTreeWord R.program t₀.clearStubs) = 0 := by
      rw [mapTreeWord_eq, hcs]; rfl
    rw [hz]
    refine ⟨π0, h01, by rw [h02]; simp [legWord, PlusCatalogue.flatW], htl, fun k hk => absurd hk (by omega)⟩
  have hx0' : Record.ExpAt Cat K R rb.2.node base [] := ⟨by rw [hrb2, hp3]; exact hx0, by rw [hrb2, hl3, hl2]⟩
  obtain ⟨l2, x2, t2, hch, hf, hx2⟩ := expC R hR' hT _ _ hx0'
  have hB := slStubCups_build Cat R.program (fun _ _ _ => 0) t₀ stubs hk hmine hw₀
  have hst : slStubCups R.program t₀ stubs = slStubCups r.program t₀ stubs := by
    obtain ⟨more, hm⟩ := hRb.program
    rw [hrb1, Record.pushExprs_program] at hm
    rw [hm, slStubCups_extend _ _ _ _ hnodes]
  rw [hst] at hB
  obtain ⟨hs2, hw2, -⟩ := sspec_cupChain hB 0 hch hf
    (by rw [mapTreeWord_eq, hcs]; rfl) (fun it h => by simp at h) hs0
  have hdead : ∀ q, q < n₀ → ∀ o' B, ¬ OccAtO Cat R.program base o' (Cat.flatAddr R.program q) B :=
    fun q hq o' => wrapOcc_dead (Cat.flatAddr_lt R.program q (by omega)) (n + 2) 0 k _ _ hu hu o'
  refine ⟨x2, t2, hx2, hs2.congr (lamW_mapTreeWord _ hw₀) fun _ _ => rfl, hw2, fun q hq hn => ?_, ?_, fun q hq => ?_⟩
  · have hqr : q < R.program.length := by omega
    have hQl' : 0 < Cat.qLen R.program (Cat.flatAddr R.program q) := by
      rw [itemLen_eq_qLen hqr] at hn; exact hn
    exact FreshRepX.cupChainE hQl' hch (FreshRepX.dead (hdead q hq 0))
  · refine tgtRunsAt_cupChainE hch ⟨[], ?_, rfl, by simp⟩
    simp only [tgtL]
    exact List.map_eq_nil_iff.mpr (List.length_eq_zero_iff.mp htl)
  · refine goodOn_cupChainE hch (GoodOn.of_goodE (goodE_dead (hdead q hq 0))) ⟨[], ?_, rfl, by simp⟩
    simp only [tgtL]
    exact List.map_eq_nil_iff.mpr (List.length_eq_zero_iff.mp htl)

end Unit

section Names

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r : Record) (d N N' : ℕ)

theorem slCoarse_eq_unit (h : (r.slLeafTree d).isEmptyEquality = true) :
    r.slCoarse ops scale d N = unitCoarse ops (r.slTu₀ d) (r.slStubs d) (r.slRf₂ ops d).1 := by
  unfold Record.slCoarse unitCoarse slBoxOf
  rw [if_pos (by simp [h])]

theorem slBoxH_eq_unit (h : (r.slHubTree d).isEmptyEquality = true) :
    r.slBoxH ops scale d N N' = unitCoarse ops (r.slTh₀ d) (r.slStubs d) (r.slRf₃ ops scale d N).1 := by
  unfold Record.slBoxH slRetBox unitCoarse slBoxOf
  rw [if_pos (by simp [h])]
  rfl

end Names

end SymPlGH.Paper.Section14Record
