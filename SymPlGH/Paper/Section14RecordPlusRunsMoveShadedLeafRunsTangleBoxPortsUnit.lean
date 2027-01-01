module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxPortsOfSim
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxUnit

/-!
# The ports of the target of the box with no legs, with its cups (Lemma 14.40, (R3); Lemma 14.22)

The box with no legs has no target item; the cups of the removed crossings of a closed tree whose contour with these
crossings taken away is empty build on it target items alike, item by item, to the items of the target of the map of
the tree (`unitCoarse_items_sim`), by the script of cups that builds those items (`stubItBuild_tree`).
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

/-- **The target items of the box with no legs, with the cups of the removed crossings, are alike to the items of the
map of the tree before its normal form** (see the head of the file). -/
theorem unitCoarse_items_sim (ops : KitFormOps K Kt letters bank Gen) (t₀ : RTree) (stubs : List (ℕ × ℕ × Bool))
    (r : Record) (hcs : t₀.clearStubs.contour = []) (hnodes : ∀ x ∈ t₀.contour, x.1 < r.program.length)
    (hk : t₀.keys.Nodup) (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross)
    {R : Record} (hR : (unitCoarse ops t₀ stubs r).1.Extends R)
    (hT : R.WellTyped K) (hsome : ∀ j, j < R.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R j = some x)
    (hFC : Cat.FlatCat) (hBk : Backward R.program) {n₀ : ℕ} (hn₀ : n₀ ≤ r.program.length)
    (hwne : ∀ x ∈ t₀.contour, R.program.word x.1 ≠ []) :
    (∃ ta, R.exprLegs K (unitCoarse ops t₀ stubs r).2.node = some ([], ta)) ∧ ∀ ta, R.exprLegs K (unitCoarse ops t₀ stubs r).2.node = some ([], ta) →
      List.Forall₂ (ItemSim Cat R.program n₀) ta (contourItems t₀) := by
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
  obtain ⟨eC, -, -⟩ := slCupChain_chainE (Cat := Cat) (K := K) r.program (slStubCups r.program t₀ stubs) hrb_lt hcupn
  have hRb : rb.1.Extends R := slExt_trans eC hR'
  have hR2 := hRb.getElem?_mg (hge 2 _ rfl)
  have hR3 := hRb.getElem?_mg (hge 3 _ rfl)
  obtain ⟨x0, hx0⟩ := hsome (n + 2) (List.getElem?_eq_some_iff.mp hR2).1
  obtain ⟨k, hkf, rfl⟩ := plusAt_fixed_shape (Cat := Cat) (K := K) hR2 hx0
  obtain ⟨hl3, hp3⟩ := plusAt_scalar_sl Cat K hR3 (by omega)
  have hl2 : R.exprLegs K (n + 2) = some ([], []) := by
    obtain ⟨hj, hej⟩ := exprs_get_of_getElem? hR2
    rw [exprLegs_eq K R (n + 2) hj, hej]; rfl
  have hx0' : Record.ExpAt Cat K R rb.2.node _ [] := ⟨by rw [hrb2, hp3]; exact hx0, by rw [hrb2, hl3, hl2]⟩
  obtain ⟨hprogC, hnodesC⟩ := slCupChain_chainE_nodes (Cat := Cat) (K := K) r.program (slStubCups r.program t₀ stubs)
    hrb_lt hcupn
  obtain ⟨l2, x2, t2, hch, hf, hln, hx2⟩ := hnodesC R hR' hT _ _ hx0'
  refine ⟨⟨t2, hx2.2⟩, fun ta hta => ?_⟩
  rw [hx2.2] at hta
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hta
  subst hta
  obtain ⟨mR, hmR⟩ := hR'.program
  have hRprog₂ : ∃ more, R.program =
      (slRegroupNodes rb.1.program (stubCupEntries (slStubCups r.program t₀ stubs))).2 ++ more :=
    ⟨mR, by rw [hmR, hprogC]⟩
  have hS1 : List.Forall₂ (ItemSim Cat R.program n₀) ([] : List Item) (contourItems t₀.clearStubs) := by
    simp [contourItems, hcs]
  have hSC := slRegroupNodes_sim (n₀ := n₀) hFC hBk (stubCupEntries (slStubCups r.program t₀ stubs)) rb.1.program
    (fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact hcupn c hc) hRprog₂ (le_trans hn₀ hpg)
  rw [← hln] at hSC
  have hSC' : List.Forall₂ (fun g x => ItemSim Cat R.program n₀ (Item.node g false) (Item.node x.1 (!x.2)) ∧
      ItemSim Cat R.program n₀ (Item.node g true) (Item.node x.1 x.2))
      (l2.map Prod.snd) (((slStubCups r.program t₀ stubs).map Prod.snd).map fun b => (b.2.1, b.2.2)) := by
    have e : stubCupEntries (slStubCups r.program t₀ stubs) =
        ((slStubCups r.program t₀ stubs).map Prod.snd).map fun b => (b.2.1, b.2.2) := by
      simp [stubCupEntries, List.map_map, Function.comp_def]
    rw [← e]; exact hSC
  have hfC := forall₂_and_map_bx (hf.imp fun _ _ h => h.1) hSC'
  have hst : slStubCups R.program t₀ stubs = slStubCups r.program t₀ stubs := by
    obtain ⟨more, hm⟩ := hRb.program
    rw [hrb1, Record.pushExprs_program] at hm
    rw [hm, slStubCups_extend _ _ _ _ hnodes]
  have hscript : (slStubCups r.program t₀ stubs).map Prod.snd = stubScript R.program t₀ := by
    rw [← hst, slStubCups_snd R.program (fun _ _ _ => 0) t₀ stubs hk hmine,
      peelCups_deadPeel_tree (fun _ _ _ => 0) t₀ []]
    simp only [List.map_nil, readingLegs, List.flatMap_nil, List.length_nil, shiftS_zero]
  rw [hscript] at hfC
  have hbuild := stubItBuild_tree (ws := R.program) t₀ hwne
  exact cupChain_sim (ws := R.program) (Sim := ItemSim Cat R.program n₀) (fun a b h => h.1) hch hfC hS1 hbuild


/-- **The box reads its target port by port as the tree reads its items**, when the passages of the crossings of
the tree are those of the record and the nodes of its contour lie on the program. -/
theorem unitCoarse_boxPorts (ops : KitFormOps K Kt letters bank Gen) (t₀ : RTree) (stubs : List (ℕ × ℕ × Bool))
    (r : Record) (hcs : t₀.clearStubs.contour = []) (hnodes : ∀ x ∈ t₀.contour, x.1 < r.program.length)
    (hk : t₀.keys.Nodup) (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross)
    {R : Record} (hR : (unitCoarse ops t₀ stubs r).1.Extends R)
    (hT : R.WellTyped K) (hsome : ∀ j, j < R.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R j = some x)
    (hFC : Cat.FlatCat) (hBk : Backward R.program) {n₀ : ℕ} (hn₀ : n₀ ≤ r.program.length)
    (hwne : ∀ x ∈ t₀.contour, R.program.word x.1 ≠ [])
    (hlook : ∀ x ∈ t₀.crossingsKI, (Record.crossingInvs R).lookup x.1 = some x.2)
    (hlt : ∀ x ∈ t₀.contour, x.1 < R.program.length) :
    ∃ wp : ℕ → ℕ × Bool, Record.BoxPorts Cat R t₀ wp n₀ ∧
      ∀ ta, R.exprLegs K (unitCoarse ops t₀ stubs r).2.node = some ([], ta) → boxPortList t₀ wp = Cat.ports R.program ta := by
  obtain ⟨⟨ta₀, hta₀⟩, hsim⟩ := unitCoarse_items_sim ops t₀ stubs r hcs hnodes hk hmine hR hT hsome hFC hBk hn₀ hwne
  obtain ⟨hP, hW⟩ := boxPorts_of_sim (hsim ta₀ hta₀) hlook hlt
  refine ⟨_, hP, fun ta hta => ?_⟩
  rw [hta₀] at hta
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hta
  subst hta
  exact hW

end Unit

end SymPlGH.Paper.Section14Record
