module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksPairsApply
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksPairsCups

/-!
# Occurrences at paired places of the box regrouped along the contour are chained (Lemma 14.40, (R3); Lemma 14.22)

In the box of a closed tree regrouped along the contour of the tree before its normal form, with its cups
(`coarseBox`), two occurrences of a node `q` standing with their first letters at places of the target paired by the
map of the tree before its normal form are chained (`coarseBox_pairs`): so they are in the box applied to the base
vector (`pair_detachedAt_in`), the regrouping moves the occurrences of its target to the ports of the regrouping at the
same places, and the cups keep the property along their script (`PairOnT.cupChain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **An occurrence with its first letter at a place of a target read by runs of leaves stands at a port there.** -/
theorem tgtBlockAt_of_first {ws : WordProgram} {e : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ}
    (hR : TgtRunsAt Cat ws e W) (hQ : 0 < Cat.qLen ws Q) {TB : OccBlock} (hB : OccAtO Cat ws e 0 Q TB) {j : ℕ}
    (hx : (tgtL (Cat.plusProgram ws) e 0)[j]? = some (blockLetter (Cat.plusProgram ws) Q TB 0)) :
    ∃ L w R kd, TgtBlockAt (Cat := Cat) (ws := ws) e W Q TB L w R kd ∧ Cat.pLen ws L + Cat.occPos ws Q kd 0 = j := by
  obtain ⟨Rs, ht, hp, hl⟩ := hR
  have h := sideTied_runLeafs (Cat := Cat) (ws := ws) (c := e) (o := 0) (Q := Q) Rs hl
  rw [← ht, hp] at h
  obtain ⟨L, w, R, kd, hW, hkd, hj, hlet⟩ := h.1 TB 0 j hB hQ hx
  exact ⟨L, w, R, kd, ⟨hW, hkd, hB, hlet⟩, hj.symm⟩

section Coarse

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **Two occurrences at paired places of the target of the box regrouped along the contour, with its cups, are
chained** (see the head of the file). -/
theorem coarseBox_pairs (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree)
    (N : ℕ) (stubs : List (ℕ × ℕ × Bool)) (r : Record)
    (hne : t₀.clearStubs.contour ≠ []) (hnodes : ∀ x ∈ t₀.contour, x.1 < r.program.length)
    (hcl : ∀ x ∈ t₀.clearStubs.contour, x.1 < r.program.length)
    (hk : t₀.keys.Nodup) (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross)
    {R : Record} (hR : (coarseBox ops scale s t t₀ N stubs r).1.Extends R)
    (hT : R.WellTyped K) (hsome : ∀ j, j < R.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R j = some x)
    (hcol : ∀ c, Cat.colourLetter (Cat.side (K.wire N)) c ∈ Cat.letters)
    (hok : TreeOK Cat R.program (Cat.side (K.wire N)) t) (hw : WidthOK Cat R.program t)
    (hw₀ : WidthOK Cat R.program t₀)
    (hnorm : mapTreeLen Cat R.program t = mapTreeLen Cat R.program t₀.clearStubs ∧
      ∀ k, k < mapTreeLen Cat R.program t₀.clearStubs →
        mapTreePart Cat R.program t k = mapTreePart Cat R.program t₀.clearStubs k)
    (hFC : Cat.FlatCat) (hBk : Backward R.program) (hns : t.ReadoutsNodeShape R.program) {q : ℕ}
    (hq : q < R.program.length) (hQl : 0 < Record.itemLen Cat R q)
    (hM' : ∀ l, t.items = some l →
      PortMap Cat R.program (Cat.flatAddr R.program q)
        ((slRegroupNodes (slBoxStep ops scale s t N r).1.program t₀.clearStubs.contour.reverse).1.map
          fun q' => (Cat.flatAddr R.program q', false)) (Cat.ports R.program (dualItems l)))
    {x : CExpr P.R.signature} {ta : List Item}
    (hx : Record.ExpAt Cat K R (coarseBox ops scale s t t₀ N stubs r).2.node x ta)
    {TB TB' : OccBlock} (hB : OccAtO Cat R.program x 0 (Cat.flatAddr R.program q) TB)
    (hB' : OccAtO Cat R.program x 0 (Cat.flatAddr R.program q) TB') {j j' : ℕ}
    (hj : j < mapTreeLen Cat R.program t₀) (hp : mapTreePart Cat R.program t₀ j = some j')
    (hxj : (tgtL (Cat.plusProgram R.program) x 0)[j]? =
      some (blockLetter (Cat.plusProgram R.program) (Cat.flatAddr R.program q) TB 0))
    (hxj' : (tgtL (Cat.plusProgram R.program) x 0)[j']? =
      some (blockLetter (Cat.plusProgram R.program) (Cat.flatAddr R.program q) TB' 0)) :
    ChainX Cat R.program x 0 (Cat.flatAddr R.program q) TB TB' := by
  have hsh : TreeCatShape R.program t := treeCatShape_of_nodeShape t hns
  set n := r.exprs.length with hn
  set rb := slBoxStep ops scale s t N r with hrb
  set cs := t₀.clearStubs.contour.reverse with hcs
  set rbg := slRegroup cs rb with hrbg
  have hcsne : cs ≠ [] := by rw [hcs]; simpa using hne
  set r₁ : Record := { r with program := r.program ++ [.letter (K.wire N).1 (K.wire N).2] } with hr₁
  set es : List ENode := [.fixed (ops.baseTag N) [] [r.program.length], .detached t N, .scalar (scale N) (n + 1),
    .apply (n + 2) n] with hes
  have hrb1 : rb.1 = r₁.pushExprs es := rfl
  have hrb2 : rb.2.node = n + 3 := rfl
  have hr₁n : r₁.exprs.length = n := rfl
  have hge : ∀ i (e : ENode), es[i]? = some e → rb.1.exprs[n + i]? = some e := fun i e h => by
    rw [hrb1, ← hr₁n]; exact pushExprs_getElem? r₁ es i e h
  have hrb_lt : rb.2.node < rb.1.exprs.length := by
    have := (List.getElem?_eq_some_iff.mp (hge 3 _ rfl)).1; rw [hrb2]; exact this
  obtain ⟨eG, ltG, expG⟩ := slRegroup_expAt Cat K hcsne hrb_lt
  have hpg : r.program.length ≤ rbg.1.program.length := by
    have h1 : r.program.length ≤ rb.1.program.length := by
      rw [hrb1, Record.pushExprs_program]; simp [hr₁]
    exact le_trans h1 eG.programLength_le
  have hcupn : ∀ c ∈ slStubCups r.program t₀ stubs, c.2.2.1 < rbg.1.program.length := by
    intro c hc
    obtain ⟨b, hb⟩ := slStubCups_nodes r.program t₀ stubs hk hmine c hc
    exact lt_of_lt_of_le (hnodes (c.2.2.1, b) hb) hpg
  obtain ⟨eC, ltC, expC⟩ := slCupChain_chainE (Cat := Cat) (K := K) r.program (slStubCups r.program t₀ stubs) ltG hcupn
  have hRg : rbg.1.Extends R := slExt_trans eC hR
  have hRb : rb.1.Extends R := slExt_trans eG hRg
  have hpw : R.program.word r.program.length = [K.wire N] := by
    obtain ⟨more, hm⟩ := hRb.program
    rw [hrb1, Record.pushExprs_program] at hm
    have hw' : R.program.word r.program.length = r₁.program.word r.program.length := by
      rw [hm]; exact WordProgram.word_append _ _ (by simp [hr₁])
    rw [hw', word_eq_readBefore]
    simp [hr₁]; rfl
  have hR0 := hRb.getElem?_mg (hge 0 _ rfl)
  have hR1 := hRb.getElem?_mg (hge 1 _ rfl)
  have hR2 := hRb.getElem?_mg (hge 2 _ rfl)
  have hR3 := hRb.getElem?_mg (hge 3 _ rfl)
  have hx0' := hsome n (List.getElem?_eq_some_iff.mp hR0).1
  have hx1' := hsome (n + 1) (List.getElem?_eq_some_iff.mp hR1).1
  obtain ⟨x0, l, hl, hx0, hs0⟩ := sspec_boxApply (Cat := Cat) (K := K) hT (n := n) hR0 hR1 hR2 hR3 hpw
    hx0' hx1' hcol hok hw 0
  have hQl' : 0 < Cat.qLen R.program (Cat.flatAddr R.program q) := by
    rw [itemLen_eq_qLen hq] at hQl; exact hQl
  have hQ : Cat.flatAddr R.program q < Cat.n0 R.program := Cat.flatAddr_lt R.program q hq
  have hinD : ∀ it ∈ dualItems l, it.InProgram R.program := by
    obtain ⟨hn1, he1⟩ := exprs_get_of_getElem? hR1
    obtain ⟨src1, tgt1, hlg1, -, -, hin1⟩ := hT (n + 1) hn1
    have hlg1' := hlg1
    rw [exprLegs_eq K R (n + 1) hn1, he1] at hlg1'
    simp only [ENode.legs, Option.map_eq_some_iff, Prod.mk.injEq] at hlg1'
    obtain ⟨l1, hl1, -, htgt1⟩ := hlg1'
    rw [hl] at hl1; cases hl1
    exact fun it h => hin1 it (List.mem_append_right _ (by rw [← htgt1]; exact h))
  have hports : ∀ l', t.items = some l' → ∀ q ∈ Cat.ports R.program (dualItems l'), q.1 < Cat.n1 R.program :=
    fun l' hl' => by rw [hl] at hl'; cases hl'; exact ports_lt_n1 hinD
  have hlenY : ∀ l', t.items = some l' →
      mapTreeLen Cat R.program t = Cat.pLen R.program (Cat.ports R.program (dualItems l')) := fun l' hl' => by
    rw [hl] at hl'; cases hl'
    exact portsLenT_dualItems hl hw hinD
  -- the box applied to the base vector
  obtain ⟨base, X, hx0e, hX, hsrc, hbase⟩ := boxApply_eq hT hR0 hR1 hR2 hR3 hpw hx0' hx1' hx0.1
  obtain ⟨π0, hT0, -, hlen0, hpart0⟩ := id hs0
  obtain ⟨l', hl0', hR0'⟩ := tgtRunsAt_boxApply hT hR0 hR1 hR2 hR3 hpw hx0' hx1' hcol hx0.1
  rw [hl] at hl0'; cases hl0'
  have hP0 : PairOnT Cat R.program x0 (Cat.ports R.program (dualItems l)) (Cat.flatAddr R.program q)
      (mapTreePart Cat R.program t) := by
    intro TB₁ TB₁' L w R' kd L' w' R'' kd' ht ht' hpart
    have hx1 := ht.2.2.2 0 hQl'
    have hx1' := ht'.2.2.2 0 hQl'
    have hjl : Cat.pLen R.program L + Cat.occPos R.program (Cat.flatAddr R.program q) kd 0 <
        mapTreeLen Cat R.program t := by
      rw [← hlen0, ← length_tgtL]; exact (List.getElem?_eq_some_iff.mp hx1).1
    exact pair_detachedAt_in hFC hBk hq hQl' hR1 hX hsrc hcol hok hports hlenY hsh
      (.inl ⟨base, hx0e, hbase _ hQ⟩) hT0 hlen0 hpart0 ht.2.2.1 ht'.2.2.1 hjl hpart hx1 hx1'
  -- the regrouping along the contour
  have hwc := widthOK_clearStubs t₀ hw₀
  have hs0' : SSpec (Cat.plusProgram R.program) x0 0 (lamW Cat (mapTreeWord R.program t₀.clearStubs))
      (mapTreePart Cat R.program t₀.clearStubs) :=
    hs0.congr (by rw [hnorm.1, lamW_mapTreeWord _ hwc]) fun k hk' => hnorm.2 k (by rw [← hnorm.1]; exact hk')
  have hx1 := expG R hRg hT _ _ hx0
  obtain ⟨t1, hx1', hs1, hw1, hin1⟩ := sspec_slRegroup (Cat := Cat) (K := K) hcsne hrb_lt
    (fun x hx => lt_of_lt_of_le (hcl x (List.mem_reverse.mp hx)) (by rw [hrb1, Record.pushExprs_program]; simp [hr₁]))
    hRg hT hx0 0 hs0'
    (by rw [hcs, flatMap_reverse_dual, mapTreeWord_eq])
  have ht1 : t1 = (slRegroupNodes rb.1.program cs).1.map (Item.node · false) := by
    have e := hx1'.2; rw [hx1.2] at e; exact (Prod.mk.inj (Option.some.inj e)).2.symm
  subst ht1
  have hqne : (slRegroupNodes rb.1.program cs).1 ≠ [] := by
    intro h; have := slRegroupNodes_fst_length rb.1.program cs; rw [h] at this
    exact hcsne (List.length_eq_zero_iff.mp this.symm)
  set qs := (slRegroupNodes rb.1.program cs).1
  set Wq := qs.map fun q' => (Cat.flatAddr R.program q', false)
  have hWq : Cat.ports R.program (qs.map (Item.node · false)) = Wq := ports_nodes_false Cat R.program qs
  rw [identChainE_eq_idPorts_ne qs hqne] at hx1'
  have hR1' : TgtRunsAt Cat R.program (.comp x0 (Cat.idPorts R.program Wq)) Wq := tgtRunsAt_idPorts_comp x0 _
  have hP1 : PairOnT Cat R.program (.comp x0 (Cat.idPorts R.program Wq)) Wq (Cat.flatAddr R.program q)
      (mapTreePart Cat R.program t) := by
    have down : ∀ TB₁ L w R' kd, TgtBlockAt (Cat := Cat) (ws := R.program) (.comp x0 (Cat.idPorts R.program Wq)) Wq
        (Cat.flatAddr R.program q) TB₁ L w R' kd →
        ∃ TB₀ L₀ w₀ R₀ kd₀, TgtBlockAt (Cat := Cat) (ws := R.program) x0 (Cat.ports R.program (dualItems l))
          (Cat.flatAddr R.program q) TB₀ L₀ w₀ R₀ kd₀ ∧
          Cat.pLen R.program L₀ + Cat.occPos R.program (Cat.flatAddr R.program q) kd₀ 0 =
            Cat.pLen R.program L + Cat.occPos R.program (Cat.flatAddr R.program q) kd 0 ∧
          ChainX Cat R.program (.comp x0 (Cat.idPorts R.program Wq)) 0 (Cat.flatAddr R.program q) TB₀ TB₁ := by
      intro TB₁ L w R' kd ht
      obtain ⟨L₀, w₀, R₀, kd₀, hC, hk₀, hpos⟩ := hM' l hl L w R' kd ht.1 ht.2.1
      have hj0 : L₀.length < (Cat.ports R.program (dualItems l)).length := by rw [hC]; simp
      have hk₀' : kd₀ ∈ portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q)
          ((Cat.ports R.program (dualItems l))[L₀.length]'hj0) := by
        have : (Cat.ports R.program (dualItems l))[L₀.length]'hj0 = w₀ := by simp only [hC]; simp
        rw [this]; exact hk₀
      obtain ⟨TB₀, hTB₀⟩ := tgtBlock_of_tgtRuns hR0' L₀.length hj0 hk₀'
      have e1 : (Cat.ports R.program (dualItems l)).take L₀.length = L₀ := by rw [hC]; simp
      have e2 : (Cat.ports R.program (dualItems l))[L₀.length]'hj0 = w₀ := by simp only [hC]; simp
      have e3 : (Cat.ports R.program (dualItems l)).drop (L₀.length + 1) = R₀ := by rw [hC]; simp
      rw [e1, e2, e3] at hTB₀
      refine ⟨TB₀, L₀, w₀, R₀, kd₀, hTB₀, hpos 0 hQl', Relation.EqvGen.rel _ _ ⟨hTB₀.2.2.1.comp_left, ht.2.2.1,
        .inl (stepO_tied (compPairs_head x0 (Cat.idPorts R.program Wq) 0) rfl hTB₀.2.2.2 (fun p hp' => ?_)
          (fun p hp' => (hpos p hp').symm))⟩⟩
      have := ht.2.2.2 p hp'
      rw [tgtL_comp, ← srcLs_idPorts] at this
      exact this
    intro TB₁ TB₁' L w R' kd L' w' R'' kd' ht ht' hpart
    obtain ⟨TB₀, L₀, w₀, R₀, kd₀, ht₀, hJ, hc⟩ := down TB₁ L w R' kd ht
    obtain ⟨TB₀', L₀', w₀', R₀', kd₀', ht₀', hJ', hc'⟩ := down TB₁' L' w' R'' kd' ht'
    rw [← hJ, ← hJ'] at hpart
    exact (Relation.EqvGen.symm _ _ hc).trans _ _ _
      ((ChainX.comp_left (hP0 _ _ _ _ _ _ _ _ _ _ ht₀ ht₀' hpart)).trans _ _ _ hc')
  have hP1' : PairOnT Cat R.program (.comp x0 (Cat.idPorts R.program Wq))
      (Cat.ports R.program (qs.map (Item.node · false)))
      (Cat.flatAddr R.program q) (mapTreePart Cat R.program t₀.clearStubs) := by
    rw [hWq]
    refine hP1.congr hQl' fun k hk' => hnorm.2 k ?_
    have e := portsLenT_items (Cat := Cat) (ws := R.program) _ hin1
    rw [hw1, lamW_mapTreeWord _ hwc] at e
    have e2 : Cat.pLen R.program Wq = portsLenT (Cat.plusProgram R.program)
        (Cat.ports R.program (qs.map (Item.node · false))) := by rw [hWq]; rfl
    omega
  -- the cups
  obtain ⟨l2, x2, t2, hch, hf, hx2⟩ := expC R hR hT _ _ hx1
  have : x = x2 := by have := hx.1; rw [hx2.1] at this; exact (Option.some.inj this).symm
  subst this
  have : ta = t2 := by have := hx.2; rw [hx2.2] at this; exact (Prod.mk.inj (Option.some.inj this)).2.symm
  subst this
  have hB0 := slStubCups_build Cat R.program (fun _ _ _ => 0) t₀ stubs hk hmine hw₀
  have hst : slStubCups R.program t₀ stubs = slStubCups r.program t₀ stubs := by
    obtain ⟨more, hm⟩ := hRb.program
    rw [hrb1, Record.pushExprs_program] at hm
    rw [hm, hr₁, List.append_assoc, slStubCups_extend _ _ _ _ hnodes]
  rw [hst] at hB0
  rw [identChainE_eq_idPorts_ne qs hqne] at hch
  have hPf := PairOnT.cupChain hQl' hB0 hch hf hw1 hin1 (by rw [hWq]; exact hR1') hP1'
  have hRf : TgtRunsAt Cat R.program x (Cat.ports R.program ta) := by
    have := tgtRunsAt_boxCups (Cat := Cat) (ws := R.program) (x0 := x0) hqne (by
      rw [identChainE_eq_idPorts_ne qs hqne]; exact hch)
    exact this
  obtain ⟨L, w, R', kd, ht, hJ⟩ := tgtBlockAt_of_first hRf hQl' hB hxj
  obtain ⟨L', w', R'', kd', ht', hJ'⟩ := tgtBlockAt_of_first hRf hQl' hB' hxj'
  exact hPf _ _ _ _ _ _ _ _ _ _ ht ht' (by rw [hJ, hJ']; exact hp)

end Coarse

end SymPlGH.Paper.Section14Record
