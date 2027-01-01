module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksLateChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxUnit

/-!
# The occurrences of a node in the box with no legs, all chained (Lemma 14.40, (R3); Lemma 14.22)

The box with no legs (`unitCoarse`) reads no node at its fixed tensor; with its cups, placed by the nodes written for
the removed crossings one after the other, a node `q` later than these crossings occurs once at most in the port of each
cup and in one cup at most (`regroupCup_occs`). So any two occurrences of `q` in the box are chained
(`unitCoarse_node_chain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Unit

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **Any two occurrences in the box with no legs, with its cups, of a node later than the removed crossings are
chained** (see the head of the file). -/
theorem unitCoarse_node_chain (ops : KitFormOps K Kt letters bank Gen) (t₀ : RTree) (stubs : List (ℕ × ℕ × Bool))
    (r : Record) (hcs : t₀.clearStubs.contour = []) (hnodes : ∀ x ∈ t₀.contour, x.1 < r.program.length)
    (hk : t₀.keys.Nodup) (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross)
    {R : Record} (hR : (unitCoarse ops t₀ stubs r).1.Extends R)
    (hT : R.WellTyped K) (hsome : ∀ j, j < R.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R j = some x)
    (hFC : Cat.FlatCat) (hBk : Backward R.program)
    {q : ℕ} (hq : q < R.program.length) (hQl : 0 < Record.itemLen Cat R q) (hqs : ∀ x ∈ t₀.contour, x.1 < q)
    {x : CExpr P.R.signature} {ta : List Item}
    (hx : Record.ExpAt Cat K R (unitCoarse ops t₀ stubs r).2.node x ta) {B B' : OccBlock}
    (hB : OccAtO Cat R.program x 0 (Cat.flatAddr R.program q) B)
    (hB' : OccAtO Cat R.program x 0 (Cat.flatAddr R.program q) B') :
    ChainX Cat R.program x 0 (Cat.flatAddr R.program q) B B' := by
  set n := r.exprs.length with hn
  set rb := slUnitBox ops r with hrb
  set cups := slStubCups r.program t₀ stubs with hcups
  have hreg : slRegroup t₀.clearStubs.contour.reverse rb = rb := by
    unfold slRegroup; rw [hcs]; simp
  have hR' : (slCupChain r.program cups rb).1.Extends R := by
    have := hR; simp only [unitCoarse] at this; rw [hreg] at this; exact this
  have hnode : (unitCoarse ops t₀ stubs r).2.node = (slCupChain r.program cups rb).2.node := by
    simp only [unitCoarse]; rw [hreg]
  rw [hnode] at hx
  set es : List ENode := [.fixed ops.unitTag [] [], .scalar ops.qConst n, .fixed ops.unitTag [] [],
    .scalar ops.qConst (n + 2)] with hes
  have hrb1 : rb.1 = r.pushExprs es := rfl
  have hrb2 : rb.2.node = n + 3 := rfl
  have hge : ∀ i (e : ENode), es[i]? = some e → rb.1.exprs[n + i]? = some e := fun i e h => by
    rw [hrb1]; exact pushExprs_getElem? r es i e h
  have hrb_lt : rb.2.node < rb.1.exprs.length := by
    have := (List.getElem?_eq_some_iff.mp (hge 3 _ rfl)).1; rw [hrb2]; exact this
  have hpg : r.program.length ≤ rb.1.program.length := by rw [hrb1, Record.pushExprs_program]
  have hcupn : ∀ c ∈ cups, c.2.2.1 < rb.1.program.length := by
    intro c hc
    obtain ⟨b, hb⟩ := slStubCups_nodes r.program t₀ stubs hk hmine c hc
    exact lt_of_lt_of_le (hnodes (c.2.2.1, b) hb) hpg
  obtain ⟨eC, -, -⟩ := slCupChain_chainE (Cat := Cat) (K := K) r.program cups hrb_lt hcupn
  obtain ⟨hpC, expN⟩ := slCupChain_chainE_nodes (Cat := Cat) (K := K) r.program cups hrb_lt hcupn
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
  obtain ⟨π0, -, -, h03, -, -⟩ := wrapOcc_ends (Cat := Cat) R.program (n + 2) 0 k _ _ hu hu
    (by rw [hfw.1]; simp [PlusCatalogue.flatW]) (by rw [hfw.2]; simp [PlusCatalogue.flatW]) 0
  set base := Cat.wrapOcc R.program (Cat.legTag R.program (n + 2) 0) k (Cat.flatW (legWord R.program []))
    (Cat.flatW (legWord R.program []))
  have htl : (runTgt (Cat.plusProgram R.program) base 0).length = 0 := by
    rw [h03]; simp [legWord, PlusCatalogue.flatW]
  have hx0' : Record.ExpAt Cat K R rb.2.node base [] := ⟨by rw [hrb2, hp3]; exact hx0, by rw [hrb2, hl3, hl2]⟩
  obtain ⟨l2, x2, t2, hch, -, hln, hx2⟩ := expN R hR' hT _ _ hx0'
  have : x = x2 := by have := hx.1; rw [hx2.1] at this; exact (Option.some.inj this).symm
  subst this
  have hQl' : 0 < Cat.qLen R.program (Cat.flatAddr R.program q) := by
    rw [itemLen_eq_qLen hq] at hQl; exact hQl
  have hdead : ∀ o' B, ¬ OccAtO Cat R.program base o' (Cat.flatAddr R.program q) B :=
    fun o' => wrapOcc_dead (Cat.flatAddr_lt R.program q hq) (n + 2) 0 k _ _ hu hu o'
  have hF := FreshRepX.cupChainE hQl' hch (FreshRepX.dead (hdead 0))
  have hR0 : TgtRunsAt Cat R.program base (Cat.ports R.program []) := by
    refine ⟨[], ?_, rfl, by simp⟩
    simp only [tgtL]
    exact List.map_eq_nil_iff.mpr (List.length_eq_zero_iff.mp htl)
  have hP0 : PairTgt Cat R.program base (Cat.ports R.program []) (Cat.flatAddr R.program q) := by
    intro TB TB' L w R₀ kd L' w' R₀' kd' ht _
    have h := ht.1
    simp [PlusCatalogue.ports] at h
  -- the cups
  have hws : ∃ more, R.program = (slRegroupNodes (slRegroupNodes rb.1.program []).2 (stubCupEntries cups)).2 ++ more := by
    obtain ⟨more, hm⟩ := hR'.program
    exact ⟨more, by rw [hm]; exact congrArg (· ++ more) hpC⟩
  have hE₀ : ∀ y ∈ stubCupEntries cups, y.1 < (slRegroupNodes rb.1.program []).2.length := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    exact hcupn c hc
  have hE : ∀ y ∈ stubCupEntries cups, y.1 < q := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    obtain ⟨b, hb⟩ := slStubCups_nodes r.program t₀ stubs hk hmine c hc
    exact hqs (c.2.2.1, b) hb
  obtain ⟨-, hc1, hc2⟩ := regroupCup_occs hFC hBk rb.1.program [] (stubCupEntries cups) hws (by simp) hE₀ hln hq
    (by simp) hE
  have hP := PairTgt.cupChainE hQl' hch hR0 hP0 hc1 (by
    rcases hc2 with h | ⟨-, h'⟩
    · exact .inl h
    · exact .inr ⟨fun w hw => by simp [PlusCatalogue.ports] at hw, h'⟩)
  exact chained_of_pairTgt hF hP hB hB'

end Unit

end SymPlGH.Paper.Section14Record
