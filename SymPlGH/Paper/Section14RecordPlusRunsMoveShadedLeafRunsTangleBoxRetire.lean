module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxState

/-!
# The box of a closed tree with its cups and regroupings is a state (Lemma 14.40, Lemma 14.22)

The box of a closed tree `t` in normal form, regrouped along the contour of the tree `t₀` before its normal form with
the crossings on legs that end nowhere removed, with the cups of these crossings given back, and regrouped again
along an output list (`slRetire`), is a state whose places are paired as the map of `t₀` pairs them
(`sspec_boxRetire`): the regroupings compose with identities, the normal form keeps the pairing of
`t₀` with those crossings removed (`mapTree_norm`), and the cups build the pairing of `t₀` (`slStubCups_build`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem itemsString_extend (ws more : WordProgram) (l : List (ℕ × Bool)) (hl : ∀ x ∈ l, x.1 < ws.length) :
    itemsString (ws ++ more) l = itemsString ws l := by
  unfold itemsString
  refine List.flatMap_congr fun x hx => ?_
  unfold crossWord
  rw [WordProgram.word_append _ _ (hl x hx)]

theorem slStubCups_extend (ws more : WordProgram) (t₀ : RTree) (stubs : List (ℕ × ℕ × Bool))
    (hl : ∀ x ∈ t₀.contour, x.1 < ws.length) : slStubCups (ws ++ more) t₀ stubs = slStubCups ws t₀ stubs := by
  unfold slStubCups slLetters
  refine List.map_congr_left fun x _ => ?_
  rw [itemsString_extend ws more _ fun y hy => hl y (List.mem_of_mem_drop hy)]

theorem flatMap_reverse_dual (ws : WordProgram) (l : List (ℕ × Bool)) :
    (l.reverse.flatMap fun x => WordNode.dualWord (crossWord ws x.1 x.2)) =
      WordNode.dualWord (itemsString ws l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.reverse_cons, List.flatMap_append, ih, itemsString, List.flatMap_cons, dualWord_append_sl,
      List.flatMap_nil, List.append_nil]

/-- **The nodes written for a regrouping read the duals of the strings of the entries.** -/
theorem slRegroupNodes_words {R : Record} : ∀ (ws : WordProgram) (cs : List (ℕ × Bool)),
    (∀ x ∈ cs, x.1 < ws.length) → (∃ more, R.program = (slRegroupNodes ws cs).2 ++ more) →
    itemsWord R.program ((slRegroupNodes ws cs).1.map (Item.node · false)) =
        cs.flatMap (fun x => WordNode.dualWord (crossWord R.program x.1 x.2)) ∧
      ∀ q ∈ (slRegroupNodes ws cs).1, q < R.program.length
  | _, [], _, _ => ⟨rfl, by simp [slRegroupNodes]⟩
  | ws, x :: xs, hl, hR => by
    simp only [slRegroupNodes] at hR ⊢
    have hp : x.1 < ws.length := hl x List.mem_cons_self
    have hle := slNearNode_length_le ws x.1 x.2
    obtain ⟨ih₁, ih₂⟩ := slRegroupNodes_words (slNearNode ws x.1 x.2).2 xs
      (fun y hy => lt_of_lt_of_le (hl y (List.mem_cons_of_mem _ hy)) hle) hR
    obtain ⟨more, hm⟩ := hR
    obtain ⟨more', hm'⟩ := slRegroupNodes_grow (slNearNode ws x.1 x.2).2 xs
    obtain ⟨hq, hw⟩ := word_slNearNode (R := R) ws hp x.2 ⟨more' ++ more, by rw [hm, hm', List.append_assoc]⟩
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, itemsWord, List.flatMap_cons, Item.word] at ih₁ ⊢
      rw [ih₁, hw]
    · intro q hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact hq
      · exact ih₂ q hq'

theorem ports_nodes_false {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (qs : List ℕ) :
    Cat.ports ws (qs.map (Item.node · false)) = qs.map fun q => (Cat.flatAddr ws q, false) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, PlusCatalogue.ports, List.flatMap_cons, PlusCatalogue.itemPorts] at ih ⊢
    rw [ih]; rfl

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **A regrouping of a state along entries whose nodes read the word of its places.** -/
theorem sspec_slRegroup {cs : List (ℕ × Bool)} (hcs : cs ≠ []) {rf : Record × BVForm}
    (hc : rf.2.node < rf.1.exprs.length) (hl : ∀ x ∈ cs, x.1 < rf.1.program.length) {R : Record}
    (hR : (slRegroup cs rf).1.Extends R) (hT : R.WellTyped K) {x : CExpr P.R.signature} {t : List Item}
    (hx : Record.ExpAt Cat K R rf.2.node x t) (o : ℕ) {w : Word} {part : ℕ → Option ℕ}
    (hs : SSpec (Cat.plusProgram R.program) x o (lamW Cat w) part)
    (hw : cs.flatMap (fun x => WordNode.dualWord (crossWord R.program x.1 x.2)) = w) :
    ∃ t', Record.ExpAt Cat K R (slRegroup cs rf).2.node
        (.comp x (Cat.identChainE R.program (slRegroupNodes rf.1.program cs).1)) t' ∧
      SSpec (Cat.plusProgram R.program) (.comp x (Cat.identChainE R.program (slRegroupNodes rf.1.program cs).1)) o
        (lamW Cat w) part ∧ itemsWord R.program t' = w ∧ ∀ it ∈ t', it.InProgram R.program := by
  obtain ⟨-, -, hexp⟩ := slRegroup_expAt Cat K hcs hc
  have hx' := hexp R hR hT x t hx
  set qs := (slRegroupNodes rf.1.program cs).1
  have hRq : ∃ more, R.program = (slRegroupNodes rf.1.program cs).2 ++ more := by
    obtain ⟨more, hm⟩ := hR.program
    refine ⟨more, ?_⟩
    rw [hm]; unfold slRegroup; rw [if_neg hcs]; simp only [Record.pushExprs_program]
  obtain ⟨hw₁, hq⟩ := slRegroupNodes_words (R := R) rf.1.program cs hl hRq
  have hin : ∀ it ∈ qs.map (Item.node · false), it.InProgram R.program := by
    intro it hit
    obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hit
    exact hq q hq'
  have hqne : qs ≠ [] := by
    intro h
    have := slRegroupNodes_fst_length rf.1.program cs
    rw [show (slRegroupNodes rf.1.program cs).1 = qs from rfl, h] at this
    exact hcs (List.length_eq_zero_iff.mp this.symm)
  refine ⟨_, hx', sspec_regroup (Cat := Cat) (ws := R.program) x qs hqne o _ part hs ?_, by rw [hw₁, hw], hin⟩
  rw [← ports_nodes_false Cat R.program qs, portsLenT_items _ hin, hw₁, hw]

mutual
theorem RTree.deadCross_contour : ∀ (t : RTree) {x : ℕ × ℕ × Bool}, x ∈ t.deadCross → ∃ b, (x.2.1, b) ∈ t.contour
  | .equality cs, _, h => RForest.deadCross_contour cs h
  | .crossing key p inv c, x, h => by
    simp only [RTree.deadCross, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨b, hb⟩ := RTree.deadCross_contour c h
      exact ⟨b, by simp [RTree.contour, hb]⟩
    · split at h
      · simp only [List.mem_singleton] at h; subst h; exact ⟨inv, by simp [RTree.contour]⟩
      · simp at h
  | .readout _ _ _ _, _, h => by simp [RTree.deadCross] at h
  | .corner _, _, h => by simp [RTree.deadCross] at h

theorem RForest.deadCross_contour : ∀ (cs : RForest) {x : ℕ × ℕ × Bool}, x ∈ cs.deadCross → ∃ b, (x.2.1, b) ∈ cs.contour
  | .nil, _, h => by simp [RForest.deadCross] at h
  | .cons t rest, x, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨b, hb⟩ := RTree.deadCross_contour t h
      exact ⟨b, List.mem_append_left _ hb⟩
    · obtain ⟨b, hb⟩ := RForest.deadCross_contour rest h
      exact ⟨b, List.mem_append_right _ hb⟩
end

theorem slStubCups_nodes (ws : WordProgram) (t₀ : RTree) (stubs : List (ℕ × ℕ × Bool)) (hk : t₀.keys.Nodup)
    (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross) :
    ∀ c ∈ slStubCups ws t₀ stubs, ∃ b, (c.2.2.1, b) ∈ t₀.contour := by
  intro c hc
  have h1 : c.2 ∈ (slStubCups ws t₀ stubs).map Prod.snd := List.mem_map_of_mem hc
  rw [slStubCups_snd ws (fun _ _ _ => 0) t₀ stubs hk hmine, peelCups, List.map_map, List.mem_map] at h1
  obtain ⟨y, hy, hyc⟩ := h1
  have hy' : y.1 ∈ t₀.deadCross := by
    rw [← RTree.deadPeel_fst ws (fun _ _ _ => 0) t₀ []]
    exact List.mem_map_of_mem (List.mem_reverse.mp hy)
  obtain ⟨b, hb⟩ := RTree.deadCross_contour t₀ hy'
  refine ⟨b, ?_⟩
  simp only [Function.comp_apply] at hyc
  rw [← hyc]; exact hb

section Retire

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The box of a closed tree with its cups and regroupings is a state** whose places are paired as the map of the
tree before its normal form pairs them (see the head of the file). -/
theorem sspec_boxRetire (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree)
    (N : ℕ) (stubs : List (ℕ × ℕ × Bool)) (V C : List (ℕ × Bool)) (r : Record)
    (hne : t₀.clearStubs.contour ≠ []) (hout : C.map (fun x => (x.1, !x.2)) ++ V.reverse ≠ [])
    (hnodes : ∀ x ∈ t₀.contour, x.1 < r.program.length) (hVC : ∀ x ∈ C ++ V, x.1 < r.program.length)
    (hcl : ∀ x ∈ t₀.clearStubs.contour, x.1 < r.program.length)
    (hk : t₀.keys.Nodup) (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross)
    {R : Record}
    (hR : (slRegroupOut V (some C) (slCupChain r.program (slStubCups r.program t₀ stubs)
      (slRegroup t₀.clearStubs.contour.reverse (slBoxStep ops scale s t N r)))).1.Extends R)
    (hT : R.WellTyped K) (hsome : ∀ j, j < R.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R j = some x)
    (hcol : ∀ c, Cat.colourLetter (Cat.side (K.wire N)) c ∈ Cat.letters)
    (hok : TreeOK Cat R.program (Cat.side (K.wire N)) t) (hw : WidthOK Cat R.program t)
    (hw₀ : WidthOK Cat R.program t₀)
    (hnorm : mapTreeLen Cat R.program t = mapTreeLen Cat R.program t₀.clearStubs ∧
      ∀ k, k < mapTreeLen Cat R.program t₀.clearStubs →
        mapTreePart Cat R.program t k = mapTreePart Cat R.program t₀.clearStubs k)
    (hword : (C.map (fun x => (x.1, !x.2)) ++ V.reverse).flatMap
      (fun x => WordNode.dualWord (crossWord R.program x.1 x.2)) = mapTreeWord R.program t₀) (o : ℕ) :
    ∃ x t', Record.ExpAt Cat K R (slRegroupOut V (some C) (slCupChain r.program (slStubCups r.program t₀ stubs)
        (slRegroup t₀.clearStubs.contour.reverse (slBoxStep ops scale s t N r)))).2.node x t' ∧
      SSpec (Cat.plusProgram R.program) x o (lamW Cat (mapTreeWord R.program t₀)) (mapTreePart Cat R.program t₀) ∧
      itemsWord R.program t' = mapTreeWord R.program t₀ ∧ ∀ it ∈ t', it.InProgram R.program := by
  set n := r.exprs.length with hn
  set rb := slBoxStep ops scale s t N r with hrb
  set cs := t₀.clearStubs.contour.reverse with hcs
  set rbg := slRegroup cs rb with hrbg
  set rbc := slCupChain r.program (slStubCups r.program t₀ stubs) rbg with hrbc
  set cs' := C.map (fun x => (x.1, !x.2)) ++ V.reverse with hcs'
  have hrbo : slRegroupOut V (some C) rbc = slRegroup cs' rbc := rfl
  rw [hrbo] at hR ⊢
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
  have hpc : r.program.length ≤ rbc.1.program.length := le_trans hpg eC.programLength_le
  obtain ⟨eO, -, -⟩ := slRegroup_expAt Cat K (cs := cs') hout ltC
  have hRc : rbc.1.Extends R := slExt_trans eO hR
  have hRg : rbg.1.Extends R := slExt_trans eC hRc
  have hRb : rb.1.Extends R := slExt_trans eG hRg
  -- the box applied to the base vector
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
  obtain ⟨x0, l, hl, hx0, hs0⟩ := sspec_boxApply (Cat := Cat) (K := K) hT (n := n) hR0 hR1 hR2 hR3 hpw
    (hsome n (List.getElem?_eq_some_iff.mp hR0).1) (hsome (n + 1) (List.getElem?_eq_some_iff.mp hR1).1)
    hcol hok hw o
  have hwc := widthOK_clearStubs t₀ hw₀
  have hs0' : SSpec (Cat.plusProgram R.program) x0 o (lamW Cat (mapTreeWord R.program t₀.clearStubs))
      (mapTreePart Cat R.program t₀.clearStubs) :=
    hs0.congr (by rw [hnorm.1, lamW_mapTreeWord _ hwc]) fun k hk' => hnorm.2 k (by rw [← hnorm.1]; exact hk')
  -- the regrouping along the contour
  obtain ⟨t1, hx1, hs1, hw1, hin1⟩ := sspec_slRegroup (Cat := Cat) (K := K) hcsne hrb_lt
    (fun x hx => lt_of_lt_of_le (hcl x (List.mem_reverse.mp hx)) (by rw [hrb1, Record.pushExprs_program]; simp [hr₁]))
    hRg hT (by rw [hrb2]; exact hx0) o hs0'
    (by rw [hcs, flatMap_reverse_dual, mapTreeWord_eq])
  -- the cups
  obtain ⟨l2, x2, t2, hch, hf, hx2⟩ := expC R hRc hT _ _ hx1
  have hB := slStubCups_build Cat R.program (fun _ _ _ => 0) t₀ stubs hk hmine hw₀
  have hst : slStubCups R.program t₀ stubs = slStubCups r.program t₀ stubs := by
    obtain ⟨more, hm⟩ := hRb.program
    rw [hrb1, Record.pushExprs_program] at hm
    rw [hm, hr₁, List.append_assoc, slStubCups_extend _ _ _ _ hnodes]
  rw [hst] at hB
  obtain ⟨hs2, hw2, hin2⟩ := sspec_cupChain hB o hch hf hw1 hin1 hs1
  -- the regrouping along the output list
  obtain ⟨t3, hx3, hs3, hw3, hin3⟩ := sspec_slRegroup (Cat := Cat) (K := K) hout ltC
    (fun x hx => by
      simp only [hcs', List.mem_append, List.mem_map, List.mem_reverse] at hx
      rcases hx with ⟨y, hy, rfl⟩ | hx
      · exact lt_of_lt_of_le (hVC y (List.mem_append_left _ hy)) hpc
      · exact lt_of_lt_of_le (hVC x (List.mem_append_right _ hx)) hpc)
    hR hT hx2 o hs2 hword
  exact ⟨_, t3, hx3, hs3, hw3, hin3⟩

end Retire

end SymPlGH.Paper.Section14Record
