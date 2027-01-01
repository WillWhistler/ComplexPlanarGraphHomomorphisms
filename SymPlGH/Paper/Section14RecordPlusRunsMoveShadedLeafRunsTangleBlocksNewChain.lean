module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksNewTargets
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksCoarse

/-!
# The occurrences of a regrouping or cup node in the box, all chained (Lemma 14.40, (R3); Lemma 14.22)

In the box of a closed tree regrouped along the contour, with its cups (`coarseBox`), any two occurrences of a node
are chained when the node occurs in no port of the items of the tree, at one place at most of the regrouping, in one
cup at most and then not in the regrouping, once in each cup (`coarseBox_newNode_chain`): a regrouping node or a cup
node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Coarse

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **Any two occurrences of a regrouping or cup node in the box are chained** (see the head of the file). -/
theorem coarseBox_newNode_chain (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree)
    (N : ℕ) (stubs : List (ℕ × ℕ × Bool)) (r : Record)
    (hne : t₀.clearStubs.contour ≠ []) (hnodes : ∀ x ∈ t₀.contour, x.1 < r.program.length)
    (hk : t₀.keys.Nodup) (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross)
    {R : Record} (hR : (coarseBox ops scale s t t₀ N stubs r).1.Extends R)
    (hT : R.WellTyped K) (hsome : ∀ j, j < R.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R j = some x)
    (hcol : ∀ c, Cat.colourLetter (Cat.side (K.wire N)) c ∈ Cat.letters)
    (hok : TreeOK Cat R.program (Cat.side (K.wire N)) t) (hw : WidthOK Cat R.program t)
    (hw₀ : WidthOK Cat R.program t₀)
    (hnorm : mapTreeLen Cat R.program t = mapTreeLen Cat R.program t₀.clearStubs ∧
      ∀ k, k < mapTreeLen Cat R.program t₀.clearStubs →
        mapTreePart Cat R.program t k = mapTreePart Cat R.program t₀.clearStubs k)
    (hFC : Cat.FlatCat) (hBk : Backward R.program) (hcov : Cat.TreeCovered R.program (Cat.side (K.wire N)) t)
    (hns : t.ReadoutsNodeShape R.program)

    {q : ℕ} (hq : q < R.program.length) (hQl : 0 < Record.itemLen Cat R q)
    (hY0 : ∀ l, t.items = some l → ∀ w ∈ Cat.ports R.program (dualItems l),
      portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q) w = [])
    (h1a : ∀ L w R' kd L' w' R'' kd',
      (slRegroupNodes (slBoxStep ops scale s t N r).1.program t₀.clearStubs.contour.reverse).1.map
        (fun q' => (Cat.flatAddr R.program q', false)) = L ++ w :: R' →
      kd ∈ portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q) w →
      (slRegroupNodes (slBoxStep ops scale s t N r).1.program t₀.clearStubs.contour.reverse).1.map
        (fun q' => (Cat.flatAddr R.program q', false)) = L' ++ w' :: R'' →
      kd' ∈ portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q) w' → L = L' ∧ kd = kd')
    (hcup : ∀ l : List (ℕ × ℕ), List.Forall₂ (fun (a : ℕ × ℕ) (b : ℕ × ℕ × Bool) =>
        a.1 = b.1 ∧ a.2 < R.program.length ∧ R.program.word a.2 = WordNode.dualWord (crossWord R.program b.2.1 b.2.2))
        l ((slStubCups r.program t₀ stubs).map Prod.snd) →
      (∀ p ∈ l, ∀ kd ∈ cupOccs (Cat := Cat) (ws := R.program) (Cat.flatAddr R.program q) p.2,
        ∀ kd' ∈ cupOccs (Cat := Cat) (ws := R.program) (Cat.flatAddr R.program q) p.2, kd = kd') ∧
      ((∀ p ∈ l, cupOccs (Cat := Cat) (ws := R.program) (Cat.flatAddr R.program q) p.2 = []) ∨
        ((∀ w ∈ (slRegroupNodes (slBoxStep ops scale s t N r).1.program t₀.clearStubs.contour.reverse).1.map
            (fun q' => (Cat.flatAddr R.program q', false)),
            portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q) w = []) ∧
          (l.filter fun p => !(cupOccs (Cat := Cat) (ws := R.program) (Cat.flatAddr R.program q) p.2).isEmpty).length
            ≤ 1)))
    {x : CExpr P.R.signature} {ta : List Item}
    (hx : Record.ExpAt Cat K R (coarseBox ops scale s t t₀ N stubs r).2.node x ta) {B B' : OccBlock}
    (hB : OccAtO Cat R.program x 0 (Cat.flatAddr R.program q) B)
    (hB' : OccAtO Cat R.program x 0 (Cat.flatAddr R.program q) B') :
    ChainX Cat R.program x 0 (Cat.flatAddr R.program q) B B' := by
  have hsh : TreeCatShape R.program t := treeCatShape_of_nodeShape t hns
  set n := r.exprs.length with hn
  set rb := slBoxStep ops scale s t N r with hrb
  set cs := t₀.clearStubs.contour.reverse with hcs
  set rbg := slRegroup cs rb with hrbg
  set rbc := slCupChain r.program (slStubCups r.program t₀ stubs) rbg with hrbc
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
  have hwc := widthOK_clearStubs t₀ hw₀
  have hs0' : SSpec (Cat.plusProgram R.program) x0 0 (lamW Cat (mapTreeWord R.program t₀.clearStubs))
      (mapTreePart Cat R.program t₀.clearStubs) :=
    hs0.congr (by rw [hnorm.1, lamW_mapTreeWord _ hwc]) fun k hk' => hnorm.2 k (by rw [← hnorm.1]; exact hk')
  -- the occurrences of the applied box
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
  have hQl' : 0 < Cat.qLen R.program (Cat.flatAddr R.program q) := by
    rw [itemLen_eq_qLen hq] at hQl; exact hQl
  obtain ⟨x', l', hl', hx', hF0⟩ := freshRepX_boxApply (Cat := Cat) (K := K) (Cat.flatAddr_lt R.program q hq) hQl' hT
    hR0 hR1 hR2 hR3 hpw hx0' hx1' hcol hok hcov hports hlenY
    (fun l'' hl'' => (portMap_mapTree hFC hBk hq _ t l'' hl'' hok hsh).1)
  rw [hl] at hl'; cases hl'
  have : x0 = x' := by have := hx'.1; rw [hx0.1] at this; exact Option.some.inj this
  subst this
  have hx1 := expG R hRg hT _ _ hx0
  obtain ⟨l2, x2, t2, hch, hf, hx2⟩ := expC R hR hT _ _ hx1
  have : x = x2 := by have := hx.1; rw [hx2.1] at this; exact (Option.some.inj this).symm
  subst this
  have : ta = t2 := by have := hx.2; rw [hx2.2] at this; exact (Prod.mk.inj (Option.some.inj this)).2.symm
  subst this
  have hqne : (slRegroupNodes rb.1.program cs).1 ≠ [] := by
    intro h; have := slRegroupNodes_fst_length rb.1.program cs; rw [h] at this
    exact hcsne (List.length_eq_zero_iff.mp this.symm)
  have hF := freshRepX_boxCups hQl' hqne hF0 (PortMap.dead (hY0 l hl)) hch
  obtain ⟨hc1, hc2⟩ := hcup l2 hf
  rw [identChainE_eq_idPorts_ne _ hqne] at hch
  have hP1 : PairTgt Cat R.program (.comp x0 (Cat.idPorts R.program ((slRegroupNodes rb.1.program cs).1.map
      fun q' => (Cat.flatAddr R.program q', false)))) (Cat.ports R.program ((slRegroupNodes rb.1.program cs).1.map
      (Item.node · false))) (Cat.flatAddr R.program q) := by
    rw [ports_nodes_false]; exact pairTgt_idPorts_comp hQl' h1a
  have hR1' : TgtRunsAt Cat R.program (.comp x0 (Cat.idPorts R.program ((slRegroupNodes rb.1.program cs).1.map
      fun q' => (Cat.flatAddr R.program q', false)))) (Cat.ports R.program ((slRegroupNodes rb.1.program cs).1.map
      (Item.node · false))) := by
    rw [ports_nodes_false]; exact tgtRunsAt_idPorts_comp x0 _
  have hP := PairTgt.cupChainE hQl' hch hR1' hP1 hc1 (by
    rcases hc2 with h | ⟨h, h'⟩
    · exact .inl h
    · refine .inr ⟨?_, h'⟩
      simp only
      rw [ports_nodes_false]; exact h)
  exact chained_of_pairTgt hF hP hB hB'

end Coarse

end SymPlGH.Paper.Section14Record
