module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxItemSim
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksCoarse
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxPortsOfSim
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRenode

/-!
# The ports of the target of the box of a closed tree (Lemma 14.40, (R3); Lemma 14.22)

The target items of the box of a closed tree regrouped along the contour of the tree `t₀` before its normal form,
with its cups (`coarseBox`), are alike below the cutoff, item by item, to the items of the target of the map of `t₀`
(`coarseBox_items_sim`): the regrouping writes for each entry of the contour of `t₀` with its removed crossings taken
away a node alike to the dual of the entry, and the cups give back the removed crossings, by a script of cups that
builds the items of the map of `t₀` (`stubItBuild_tree`). So the box reads its target port by port as the tree reads
its items (`coarseBox_boxPorts`): the ports of its target, backwards, are the ports of the items of `t₀`.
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

/-- **The target items of the box regrouped along the contour, with its cups, are alike to the items of the map of
the tree before its normal form** (see the head of the file). -/
theorem coarseBox_items_sim (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree)
    (N : ℕ) (stubs : List (ℕ × ℕ × Bool)) (r : Record)
    (hne : t₀.clearStubs.contour ≠ []) (hnodes : ∀ x ∈ t₀.contour, x.1 < r.program.length)
    (hcl : ∀ x ∈ t₀.clearStubs.contour, x.1 < r.program.length)
    (hk : t₀.keys.Nodup) (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross)
    {R : Record} (hR : (coarseBox ops scale s t t₀ N stubs r).1.Extends R)
    (hT : R.WellTyped K) (hsome : ∀ j, j < R.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R j = some x)
    (hcol : ∀ c, Cat.colourLetter (Cat.side (K.wire N)) c ∈ Cat.letters)
    (hok : TreeOK Cat R.program (Cat.side (K.wire N)) t) (hw : WidthOK Cat R.program t)
    (hFC : Cat.FlatCat) (hBk : Backward R.program) {n₀ : ℕ} (hn₀ : n₀ ≤ r.program.length)
    (hwne : ∀ x ∈ t₀.contour, R.program.word x.1 ≠ []) :
    (∃ ta, R.exprLegs K (coarseBox ops scale s t t₀ N stubs r).2.node = some ([], ta)) ∧ ∀ ta, R.exprLegs K (coarseBox ops scale s t t₀ N stubs r).2.node = some ([], ta) →
      List.Forall₂ (ItemSim Cat R.program n₀) ta (contourItems t₀) := by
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
  have hrbl : r.program.length ≤ rb.1.program.length := by
    rw [hrb1, Record.pushExprs_program]; simp [hr₁]
  have hpg : r.program.length ≤ rbg.1.program.length := le_trans hrbl eG.programLength_le
  have hcupn : ∀ c ∈ slStubCups r.program t₀ stubs, c.2.2.1 < rbg.1.program.length := by
    intro c hc
    obtain ⟨b, hb⟩ := slStubCups_nodes r.program t₀ stubs hk hmine c hc
    exact lt_of_lt_of_le (hnodes (c.2.2.1, b) hb) hpg
  obtain ⟨eC, ltC, -⟩ := slCupChain_chainE (Cat := Cat) (K := K) r.program (slStubCups r.program t₀ stubs) ltG hcupn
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
  obtain ⟨x0, l, -, hx0, -⟩ := sspec_boxApply (Cat := Cat) (K := K) hT (n := n) hR0 hR1 hR2 hR3 hpw
    hx0' hx1' hcol hok hw 0
  have hx1 := expG R hRg hT _ _ hx0
  obtain ⟨hprogC, hnodesC⟩ := slCupChain_chainE_nodes (Cat := Cat) (K := K) r.program (slStubCups r.program t₀ stubs)
    ltG hcupn
  obtain ⟨l2, x2, t2, hch, hf, hln, hx2⟩ := hnodesC R hR hT _ _ hx1
  refine ⟨⟨t2, hx2.2⟩, fun ta hta => ?_⟩
  rw [hx2.2] at hta
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hta
  subst hta
  -- the program of `R` extends those of the regrouping and of the cups
  obtain ⟨mR, hmR⟩ := hR.program
  have hRprog₁ : ∃ more, R.program = (slRegroupNodes rb.1.program cs).2 ++ more := by
    obtain ⟨m, hm⟩ := hRg.program
    exact ⟨m, by rw [hm]; simp [hrbg, slRegroup, hcsne, Record.pushExprs_program]⟩
  have hRprog₂ : ∃ more, R.program =
      (slRegroupNodes rbg.1.program (stubCupEntries (slStubCups r.program t₀ stubs))).2 ++ more :=
    ⟨mR, by rw [hmR, hprogC]⟩
  -- the regrouped items
  have hS1 : List.Forall₂ (ItemSim Cat R.program n₀) ((slRegroupNodes rb.1.program cs).1.map (Item.node · false))
      (contourItems t₀.clearStubs) := by
    have h := slRegroupNodes_sim (n₀ := n₀) hFC hBk cs rb.1.program
      (fun x hx => lt_of_lt_of_le (hcl x (List.mem_reverse.mp hx)) hrbl) hRprog₁ (le_trans hn₀ hrbl)
    unfold contourItems
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact h.imp fun _ _ hh => hh.1
  -- the cups
  have hSC := slRegroupNodes_sim (n₀ := n₀) hFC hBk (stubCupEntries (slStubCups r.program t₀ stubs)) rbg.1.program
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
  -- the script of cups
  have hst : slStubCups R.program t₀ stubs = slStubCups r.program t₀ stubs := by
    obtain ⟨more, hm⟩ := hRb.program
    rw [hrb1, Record.pushExprs_program] at hm
    rw [hm, hr₁, List.append_assoc, slStubCups_extend _ _ _ _ hnodes]
  have hscript : (slStubCups r.program t₀ stubs).map Prod.snd = stubScript R.program t₀ := by
    rw [← hst, slStubCups_snd R.program (fun _ _ _ => 0) t₀ stubs hk hmine,
      peelCups_deadPeel_tree (fun _ _ _ => 0) t₀ []]
    simp only [List.map_nil, readingLegs, List.flatMap_nil, List.length_nil, shiftS_zero]
  rw [hscript] at hfC
  have hbuild := stubItBuild_tree (ws := R.program) t₀ hwne
  exact cupChain_sim (ws := R.program) (Sim := ItemSim Cat R.program n₀) (fun a b h => h.1) hch hfC hS1 hbuild


/-- **The box reads its target port by port as the tree reads its items**, when the passages of the crossings of
the tree are those of the record and the nodes of its contour lie on the program. -/
theorem coarseBox_boxPorts (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree)
    (N : ℕ) (stubs : List (ℕ × ℕ × Bool)) (r : Record)
    (hne : t₀.clearStubs.contour ≠ []) (hnodes : ∀ x ∈ t₀.contour, x.1 < r.program.length)
    (hcl : ∀ x ∈ t₀.clearStubs.contour, x.1 < r.program.length)
    (hk : t₀.keys.Nodup) (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross)
    {R : Record} (hR : (coarseBox ops scale s t t₀ N stubs r).1.Extends R)
    (hT : R.WellTyped K) (hsome : ∀ j, j < R.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R j = some x)
    (hcol : ∀ c, Cat.colourLetter (Cat.side (K.wire N)) c ∈ Cat.letters)
    (hok : TreeOK Cat R.program (Cat.side (K.wire N)) t) (hw : WidthOK Cat R.program t)
    (hFC : Cat.FlatCat) (hBk : Backward R.program) {n₀ : ℕ} (hn₀ : n₀ ≤ r.program.length)
    (hwne : ∀ x ∈ t₀.contour, R.program.word x.1 ≠ [])
    (hlook : ∀ x ∈ t₀.crossingsKI, (Record.crossingInvs R).lookup x.1 = some x.2)
    (hlt : ∀ x ∈ t₀.contour, x.1 < R.program.length) :
    ∃ wp : ℕ → ℕ × Bool, Record.BoxPorts Cat R t₀ wp n₀ ∧
      ∀ ta, R.exprLegs K (coarseBox ops scale s t t₀ N stubs r).2.node = some ([], ta) → boxPortList t₀ wp = Cat.ports R.program ta := by
  obtain ⟨⟨ta₀, hta₀⟩, hsim⟩ := coarseBox_items_sim ops scale s t t₀ N stubs r hne hnodes hcl hk hmine hR hT hsome hcol hok hw hFC hBk hn₀ hwne
  obtain ⟨hP, hW⟩ := boxPorts_of_sim (hsim ta₀ hta₀) hlook hlt
  refine ⟨_, hP, fun ta hta => ?_⟩
  rw [hta₀] at hta
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hta
  subst hta
  exact hW

end Coarse

end SymPlGH.Paper.Section14Record
