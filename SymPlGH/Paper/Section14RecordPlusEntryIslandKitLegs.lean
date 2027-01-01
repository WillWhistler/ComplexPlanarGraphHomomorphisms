module

public import SymPlGH.Paper.Section14RecordPlusEntryDetachedLegs
public import SymPlGH.Paper.Section14RecordPlusRunsFlow
public import SymPlGH.Paper.Section14RecordPlusEntryIslandRails
public import SymPlGH.Paper.Section14RecordPlusEntryPropagationTransfer

/-!
# The legs of the local tensors of a detached tree (Section 14.10)

The local tensors of the tree of a detached tree are numbered increasingly (`localWords_spec`), so the words of the
local tensor at a number are those of the unique local tensor with that number (`legWords_of_mem_localWords`). The
listed readouts are among them (`mem_localWords_of_readoutLegs`). When no readout wire has the string of the two legs
of an equality tensor of three legs, such an equality tensor carries no wire across and its colour legs start no run:
it is the equality tensor with its legs without readers (`occAt_eqDup_detached`). The equality tensors of one and of
two legs have their colour legs without readers too (`occAt_eqOne_detached`, `occAt_eqTwo_detached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Increasing numbers -/

theorem find?_fst_of_pairwise {β : Type} : ∀ (L : List (ℕ × β)), (L.map Prod.fst).Pairwise (· < ·) →
    ∀ e ∈ L, L.find? (fun x => decide (x.1 = e.1)) = some e
  | [], _, e, he => by simp at he
  | x :: L, hp, e, he => by
      simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hp
      rcases List.mem_cons.mp he with rfl | he
      · simp
      · have hne : ¬ x.1 = e.1 := fun h => by
          have := hp.1 e.1 ⟨e, he, rfl⟩
          omega
        rw [List.find?_cons_of_neg (by simpa using hne)]
        exact find?_fst_of_pairwise L hp.2 e he

theorem eq_of_fst_eq_of_pairwise {β : Type} : ∀ (L : List (ℕ × β)), (L.map Prod.fst).Pairwise (· < ·) →
    ∀ e ∈ L, ∀ e' ∈ L, e.1 = e'.1 → e = e' := by
  intro L hp e he e' he' h
  have h1 := find?_fst_of_pairwise L hp e he
  have h2 := find?_fst_of_pairwise L hp e' he'
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

variable {P : PlusData} (Cat : PlusCatalogue P)

/-! ## The listed readouts among the local tensors -/

mutual
theorem readoutLegs_snd_eq_localWords (ws : WordProgram) (s : Bool) : ∀ (t : RTree) (j : ℕ),
    (RTree.readoutLegs ws t j).2 = (RTree.localWords Cat s t j).2
  | .equality cs, j => by
      rw [RTree.readoutLegs, RTree.localWords]
      exact forestReadoutLegs_snd_eq_localWords ws s cs j
  | .crossing _ _ _ c, j => by
      rw [RTree.readoutLegs, RTree.localWords]
      exact readoutLegs_snd_eq_localWords ws s c j
  | .readout _ _ _ _, j => by rw [RTree.readoutLegs, RTree.localWords]
  | .corner _, j => by rw [RTree.readoutLegs, RTree.localWords]

theorem forestReadoutLegs_snd_eq_localWords (ws : WordProgram) (s : Bool) : ∀ (cs : RForest) (j : ℕ),
    (RForest.readoutLegs ws cs j).2 = (RForest.localWords Cat s cs j).2
  | .nil, j => by rw [RForest.readoutLegs, RForest.localWords]
  | .cons t .nil, j => by
      rw [RForest.readoutLegs, RForest.localWords]
      exact readoutLegs_snd_eq_localWords ws s t j
  | .cons t (.cons t' rest), j => by
      rw [RForest.readoutLegs, RForest.localWords]
      simp only
      rw [readoutLegs_snd_eq_localWords ws s t (j + 1)]
      exact forestReadoutLegs_snd_eq_localWords ws s (.cons t' rest) _
end

mutual
/-- **Every listed readout of a tree is a local tensor of it**, with the words of a listed readout. -/
theorem mem_localWords_of_readoutLegs (ws : WordProgram) (s : Bool) : ∀ (t : RTree) (j : ℕ),
    ∀ jp ∈ (RTree.readoutLegs ws t j).1, ∃ k,
      (jp.1, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ (RTree.localWords Cat s t j).1
  | .equality cs, j => by
      rw [RTree.readoutLegs, RTree.localWords]
      exact mem_forestLocalWords_of_readoutLegs ws s cs j
  | .crossing _ _ _ c, j => by
      rw [RTree.readoutLegs, RTree.localWords]
      exact mem_localWords_of_readoutLegs ws s c j
  | .readout _ k _ _, j => by
      rw [RTree.readoutLegs, RTree.localWords]
      intro jp hjp
      rw [List.mem_singleton.mp hjp]
      exact ⟨k, List.mem_singleton_self _⟩
  | .corner _, j => by
      rw [RTree.readoutLegs]
      intro jp hjp
      simp at hjp

theorem mem_forestLocalWords_of_readoutLegs (ws : WordProgram) (s : Bool) : ∀ (cs : RForest) (j : ℕ),
    ∀ jp ∈ (RForest.readoutLegs ws cs j).1, ∃ k,
      (jp.1, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ (RForest.localWords Cat s cs j).1
  | .nil, j => by
      rw [RForest.readoutLegs]
      intro jp hjp
      simp at hjp
  | .cons t .nil, j => by
      rw [RForest.readoutLegs, RForest.localWords]
      exact mem_localWords_of_readoutLegs ws s t j
  | .cons t (.cons t' rest), j => by
      rw [RForest.readoutLegs, RForest.localWords]
      intro jp hjp
      simp only [List.mem_append] at hjp
      rcases hjp with h | h
      · obtain ⟨k, hk⟩ := mem_localWords_of_readoutLegs ws s t (j + 1) jp h
        exact ⟨k, List.mem_cons_of_mem _ (List.mem_append_left _ hk)⟩
      · rw [readoutLegs_snd_eq_localWords Cat ws s t (j + 1)] at h
        obtain ⟨k, hk⟩ := mem_forestLocalWords_of_readoutLegs ws s (.cons t' rest) _ jp h
        exact ⟨k, List.mem_cons_of_mem _ (List.mem_append_right _ hk)⟩
end

/-! ## The words of the local tensors of a detached node -/

variable (K : RecordKit) (r : Record)

/-- **The words of a local tensor of the tree of a detached node** are its words in the numbering of the tree. -/
theorem legWords_of_mem_localWords {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w)
    {m : Letter} (hm : (K.detached t r.program w).src = [m]) {e : ℕ × Word × Word}
    (he : e ∈ (RTree.localWords Cat (Cat.side m) t 2).1) : Record.legWords Cat K r i e.1 = some e.2 := by
  obtain ⟨-, hb, hp⟩ := localWords_spec (Cat := Cat) (Cat.side m) t 2
  have hbe := hb e he
  unfold Record.legWords
  rw [hi]
  simp only [hm]
  have h0 : e.1 ≠ 0 := by omega
  have h1 : e.1 ≠ 1 := by omega
  have h2 : e.1 ≠ (RTree.localWords Cat (Cat.side m) t 2).2 := by omega
  simp only [h0, h1, h2, ite_false, find?_fst_of_pairwise _ hp e he]
  rfl

/-- **Starts at auxiliary legs or at targets read backwards**: a list of starts with no start at a leg whose letter is
a colour, unless that leg is a target read backwards of a local tensor that carries no wire across. -/
def StartsAux (starts : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ i j o, Record.legAux Cat K r i j o = false → Record.bwdOut Cat K r i j o = false → starts i j o = false

/-- **The starts of the runs start only at auxiliary legs.** -/
theorem startsAux_runStarts : StartsAux Cat K r (Record.runStarts Cat K r) := fun i j o h _ => by
  unfold Record.runStarts
  rw [h, Bool.and_false]

/-- **Adding the targets read backwards keeps the starts at auxiliary legs.** -/
theorem startsAux_addStarts {starts : ℕ → ℕ → ℕ → Bool} (h : StartsAux Cat K r starts) :
    StartsAux Cat K r (Record.addStarts Cat K r starts) := fun i j o ha hb => by
  unfold Record.addStarts
  rw [h i j o ha hb, hb, Bool.or_false]

/-- **A colour leg of a local tensor that carries no wire across and is not read backwards starts no run**: it is the
identity at the legs of `D⁺`. -/
theorem stdLegS_colour_of_legWords {starts : ℕ → ℕ → ℕ → Bool} (hS : StartsAux Cat K r starts) {i j o : ℕ}
    {u v : Word} (hw : Record.legWords Cat K r i j = some (u, v))
    {s c : Bool} (ho : (u ++ v)[o]? = some (Cat.colourLetter s c)) (hsel : Record.fwdOut Cat K r i j o = false)
    (hbwd : Record.bwdOut Cat K r i j o = false) :
    Cat.stdLegS r.program (Record.fwdOut Cat K r) starts i j o (Cat.colourLetter s c) =
      .identity (Cat.leafAddr r.program (Cat.colourLetter s c), false) := by
  have haux : Record.legAux Cat K r i j o = false := by
    unfold Record.legAux Record.legLetter
    rw [hw]
    simp only [Option.bind_some, ho]
    unfold PlusCatalogue.isColour PlusCatalogue.colourLetter
    cases c <;> cases s <;> simp
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  rw [hsel, hS i j o haux hbwd]
  rfl

/-- **No listed readout has the number of an equality tensor of three legs**, when no readout wire has the string of
its two legs. -/
theorem fwdNode_eqDup_detached {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w)
    {m : Letter} (hwire : ∀ k, Cat.wl (Cat.readoutWire (Cat.side m) k) ≠
      [Cat.colourLetter (Cat.side m) false, Cat.colourLetter (Cat.side m) false]) {j : ℕ}
    (hj : (j, [Cat.colourLetter (Cat.side m) false], [Cat.colourLetter (Cat.side m) false,
      Cat.colourLetter (Cat.side m) false]) ∈ (RTree.localWords Cat (Cat.side m) t 2).1) :
    Record.fwdNode r i j = false := by
  unfold Record.fwdNode
  rw [hi]
  simp only [List.any_eq_false, beq_iff_eq]
  intro jp hjp hjj
  obtain ⟨k, hk⟩ := mem_localWords_of_readoutLegs Cat [] (Cat.side m) t 2 jp hjp
  obtain ⟨-, -, hp⟩ := localWords_spec (Cat := Cat) (Cat.side m) t 2
  have := eq_of_fst_eq_of_pairwise _ hp _ hk _ hj hjj
  simp only [Prod.mk.injEq] at this
  exact hwire k this.2.2

/-- **An equality tensor of three legs of a detached tree has its legs without readers**, when no readout wire has
the string of its two legs. -/
theorem occAt_eqDup_detached {starts : ℕ → ℕ → ℕ → Bool} (hS : StartsAux Cat K r starts) {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w)
    {m : Letter} (hm : (K.detached t r.program w).src = [m])
    (hwire : ∀ k, Cat.wl (Cat.readoutWire (Cat.side m) k) ≠
      [Cat.colourLetter (Cat.side m) false, Cat.colourLetter (Cat.side m) false]) {j : ℕ}
    (hj : (j, [Cat.colourLetter (Cat.side m) false], [Cat.colourLetter (Cat.side m) false,
      Cat.colourLetter (Cat.side m) false]) ∈ (RTree.localWords Cat (Cat.side m) t 2).1)
    (c : CExpr P.R.signature)
    (hc : Cat.occAt r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) i j
      (Cat.eqDup (Cat.side m)) [Cat.colourLetter (Cat.side m) false]
      [Cat.colourLetter (Cat.side m) false, Cat.colourLetter (Cat.side m) false] = some c) :
    c = ((Cat.eqDup (Cat.side m)).map fun k => Cat.wrapOcc r.program (Cat.idLegs r.program) k
      [Cat.colourLetter (Cat.side m) false] [Cat.colourLetter (Cat.side m) false, Cat.colourLetter (Cat.side m) false]
      ).getD (.cup (0, false)) := by
  have hw := legWords_of_mem_localWords Cat K r hi hm hj
  have hnode := fwdNode_eqDup_detached Cat r hi hwire hj
  have hsel : ∀ o, Record.fwdOut Cat K r i j o = false := fun o => by
    unfold Record.fwdOut
    rw [hnode, Bool.false_and]
  have hbwd : ∀ o, Record.bwdOut Cat K r i j o = false := fun o => by
    unfold Record.bwdOut
    rw [hnode, Bool.false_and]
  have hleg : ∀ o, o < 3 → Cat.stdLegS r.program (Record.fwdOut Cat K r) starts i j o
      (Cat.colourLetter (Cat.side m) false) = .identity (Cat.leafAddr r.program (Cat.colourLetter (Cat.side m) false),
        false) := by
    intro o ho
    refine stdLegS_colour_of_legWords Cat K r hS hw ?_ (hsel o) (hbwd o)
    interval_cases o <;> rfl
  unfold PlusCatalogue.occAt at hc
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
  rw [hk]
  simp only [Option.map_some, Option.getD_some, PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, List.length_cons,
    List.length_nil]
  rw [hleg 0 (by omega), hleg 1 (by omega), hleg 2 (by omega)]
  rfl

/-- **The equality tensor of one leg of a detached tree has its leg without reader.** -/
theorem occAt_eqOne_detached {starts : ℕ → ℕ → ℕ → Bool} (hS : StartsAux Cat K r starts) {i : ℕ} {t : RTree}
    {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w) {m : Letter} (hm : (K.detached t r.program w).src = [m])
    (c : CExpr P.R.signature)
    (hc : Cat.occAt r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) i 1
      (Cat.eqOne (Cat.side m)) [] [Cat.colourLetter (Cat.side m) false] = some c) :
    c = ((Cat.eqOne (Cat.side m)).map fun k => Cat.wrapOcc r.program (Cat.idLegs r.program) k []
      [Cat.colourLetter (Cat.side m) false]).getD (.cup (0, false)) := by
  have hw : Record.legWords Cat K r i 1 = some ([], [Cat.colourLetter (Cat.side m) false]) := by
    unfold Record.legWords
    rw [hi]
    simp only [hm]
    rfl
  have hnode : Record.fwdNode r i 1 = false := by
    unfold Record.fwdNode
    rw [hi]
    simp only [List.any_eq_false, beq_iff_eq]
    intro jp hjp h1
    have := (le_of_mem_readoutLegs [] t 2).1 jp hjp
    omega
  have hsel : Record.fwdOut Cat K r i 1 0 = false := by
    unfold Record.fwdOut; rw [hnode, Bool.false_and]
  have hbwd : Record.bwdOut Cat K r i 1 0 = false := by
    unfold Record.bwdOut; rw [hnode, Bool.false_and]
  have hleg := stdLegS_colour_of_legWords Cat K r hS hw (s := Cat.side m) (c := false) (o := 0) rfl hsel hbwd
  unfold PlusCatalogue.occAt at hc
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
  rw [hk]
  simp only [Option.map_some, Option.getD_some, PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, List.length_nil]
  rw [hleg]
  rfl

/-- **The equality tensor of two legs of a detached tree has its legs without readers**, at the end of the numbering
of the local tensors of the tree. -/
theorem occAt_eqTwo_detached {starts : ℕ → ℕ → ℕ → Bool} (hS : StartsAux Cat K r starts) {i : ℕ} {t : RTree}
    {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w) {m : Letter} (hm : (K.detached t r.program w).src = [m])
    (c : CExpr P.R.signature)
    (hc : Cat.occAt r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) i
      (RTree.localWords Cat (Cat.side m) t 2).2 (Cat.eqTwo (Cat.side m))
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] = some c) :
    c = ((Cat.eqTwo (Cat.side m)).map fun k => Cat.wrapOcc r.program (Cat.idLegs r.program) k
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] []).getD (.cup (0, false)) := by
  obtain ⟨hle, hb, -⟩ := localWords_spec (Cat := Cat) (Cat.side m) t 2
  set e := (RTree.localWords Cat (Cat.side m) t 2).2 with he
  have hw : Record.legWords Cat K r i e =
      some ([Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false], []) := by
    unfold Record.legWords
    rw [hi]
    simp only [hm]
    have h0 : e ≠ 0 := by omega
    have h1 : e ≠ 1 := by omega
    simp only [h0, h1, ite_false, ← he, ite_true]
  have hnode : Record.fwdNode r i e = false := by
    unfold Record.fwdNode
    rw [hi]
    simp only [List.any_eq_false, beq_iff_eq]
    intro jp hjp hje
    obtain ⟨k, hk⟩ := mem_localWords_of_readoutLegs Cat [] (Cat.side m) t 2 jp hjp
    have := (hb _ hk).2
    simp only at this
    omega
  have hsel : ∀ o, Record.fwdOut Cat K r i e o = false := fun o => by
    unfold Record.fwdOut; rw [hnode, Bool.false_and]
  have hbwd : ∀ o, Record.bwdOut Cat K r i e o = false := fun o => by
    unfold Record.bwdOut; rw [hnode, Bool.false_and]
  have hl0 := stdLegS_colour_of_legWords Cat K r hS hw (s := Cat.side m) (c := true) (o := 0) rfl (hsel 0) (hbwd 0)
  have hl1 := stdLegS_colour_of_legWords Cat K r hS hw (s := Cat.side m) (c := false) (o := 1) rfl (hsel 1) (hbwd 1)
  unfold PlusCatalogue.occAt at hc
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
  rw [hk]
  simp only [Option.map_some, Option.getD_some, PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, List.length_cons,
    List.length_nil]
  rw [hl0, hl1]
  rfl

end SymPlGH.Paper.Section14Record
