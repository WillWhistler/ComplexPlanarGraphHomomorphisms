module

public import SymPlGH.Paper.Section14RecordPlusDecoRunStarts
public import SymPlGH.Paper.Section14RecordPlusDecoProgramTreeProg

/-!
# The readout leaves of a detached tree, as a program (Section 14.10)

The readout leaves of a tree with the numbers of their local tensors (`RTree.readoutLegs`) are read off the events of
the tree (`treeEvs`): every event takes its number of local tensors (`evCost`), and a listed readout `k` on the node
`p` with `d` absorbed crossings is the readout leaf at the number reached, on the node left after the `d` absorbed
crossings are peeled off (`readoutsEv`, `readoutLegs_eq`). The peeling is a fold of one step over copies of the
program (`peelP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record

/-! ## The readout leaves from the events -/

/-- The readout leaf of one event at the number `j`. -/
def rdOut (ws : WordProgram) (j : ℕ) : Ev → List (ℕ × ℕ)
  | .rd _ p d => [(j, peelNode ws p d)]
  | _ => []

/-- **The readout leaves of a list of events**, from the number `j` of local tensors, with the number reached. -/
def readoutsEv (ws : WordProgram) : List Ev → ℕ → List (ℕ × ℕ) × ℕ
  | [], j => ([], j)
  | e :: es, j =>
      (rdOut ws j e ++ (readoutsEv ws es (j + evCost e)).1, (readoutsEv ws es (j + evCost e)).2)

theorem readoutsEv_append (ws : WordProgram) : ∀ (a b : List Ev) (j : ℕ),
    readoutsEv ws (a ++ b) j = ((readoutsEv ws a j).1 ++ (readoutsEv ws b (readoutsEv ws a j).2).1,
      (readoutsEv ws b (readoutsEv ws a j).2).2)
  | [], b, j => by simp [readoutsEv]
  | e :: a, b, j => by
      rw [List.cons_append, readoutsEv, readoutsEv_append ws a b, readoutsEv]
      simp [List.append_assoc]

mutual
theorem readoutLegs_eq (ws : WordProgram) : ∀ (t : RTree) (j : ℕ),
    RTree.readoutLegs ws t j = readoutsEv ws (treeEvs t) j
  | .equality cs, j => by rw [RTree.readoutLegs, treeEvs, readoutLegs_forest_eq ws cs j]
  | .crossing _ p inv c, j => by
      rw [RTree.readoutLegs, treeEvs, List.cons_append, readoutsEv, readoutsEv_append, readoutLegs_eq ws c]
      simp [readoutsEv, evCost, rdOut]
  | .readout _ k p d, j => by simp [RTree.readoutLegs, treeEvs, readoutsEv, evCost, rdOut, Nat.add_assoc]
  | .corner _, j => by simp [RTree.readoutLegs, treeEvs, readoutsEv, evCost, rdOut]

theorem readoutLegs_forest_eq (ws : WordProgram) : ∀ (cs : RForest) (j : ℕ),
    RForest.readoutLegs ws cs j = readoutsEv ws (forestEvs cs) j
  | .nil, j => by simp [RForest.readoutLegs, forestEvs, readoutsEv, evCost, rdOut]
  | .cons t .nil, j => by rw [RForest.readoutLegs, forestEvs, readoutLegs_eq ws t]
  | .cons t (.cons u rest), j => by
      rw [RForest.readoutLegs, forestEvs, readoutsEv_append, readoutsEv_append, readoutsEv,
        ← readoutLegs_eq ws t, ← readoutLegs_forest_eq ws (.cons u rest)]
      simp [readoutsEv, evCost, rdOut]
end

/-! ## The peeling of absorbed crossings -/

/-- **One step of the peeling**: the node inside the next absorbed crossing, or the node itself. -/
def peelStep (ws : WordProgram) (p : ℕ) : ℕ :=
  match readoutSplit ws p with
  | some xz => xz.2
  | none => p

theorem peelNode_iterate (ws : WordProgram) : ∀ (d p : ℕ), peelNode ws p d = (peelStep ws)^[d] p
  | 0, p => rfl
  | d + 1, p => by
      rw [peelNode, Function.iterate_succ_apply]
      cases h : readoutSplit ws p with
      | some xz => simp only [peelStep, h]; exact peelNode_iterate ws d xz.2
      | none =>
          have hfix : ∀ n, (peelStep ws)^[n] p = p := by
            intro n
            induction n with
            | zero => rfl
            | succ n ih => rw [Function.iterate_succ_apply, show peelStep ws p = p by simp [peelStep, h], ih]
          simp only [peelStep, h]
          rw [hfix]

/-- A step of the peeling moves down the program. -/
theorem peelStep_lt (ws : WordProgram) (hb : Backward ws) (p : ℕ) (h : peelStep ws p ≠ p) : peelStep ws p < p := by
  unfold peelStep at h ⊢
  cases hs : readoutSplit ws p with
  | none => simp [hs] at h
  | some xz =>
      simp only
      unfold readoutSplit at hs
      cases hp : ws.getD p .empty with
      | cat l x =>
          rw [hp] at hs
          dsimp only at hs
          cases hl : ws.getD l .empty with
          | cat y z =>
              rw [hl] at hs
              simp only [Option.some.injEq] at hs
              subst hs
              have hpl := getD_ne_empty_lt ws hp (by simp)
              have hll := getD_ne_empty_lt ws hl (by simp)
              have h1 := hb p hpl
              rw [List.getD_eq_getElem _ _ hpl] at hp
              rw [hp] at h1
              have h2 := hb l hll
              rw [List.getD_eq_getElem _ _ hll] at hl
              rw [hl] at h2
              simp only
              omega
          | _ => rw [hl] at hs; simp at hs
      | _ => rw [hp] at hs; simp at hs

/-- **The peeling stops within as many steps as the node.** -/
theorem peel_stable (ws : WordProgram) (hb : Backward ws) : ∀ (p n : ℕ), p ≤ n →
    peelStep ws ((peelStep ws)^[n] p) = (peelStep ws)^[n] p := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro n hn
    cases n with
    | zero =>
        have : p = 0 := by omega
        subst this
        by_contra hne
        have := peelStep_lt ws hb 0 hne
        omega
    | succ n =>
        rw [Function.iterate_succ_apply]
        by_cases hfix : peelStep ws p = p
        · rw [hfix]
          have : ∀ m, (peelStep ws)^[m] p = p := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply, hfix, ihm]
          rw [this, hfix]
        · have hlt := peelStep_lt ws hb p hfix
          exact ih _ hlt n (by omega)

theorem peelNode_min (ws : WordProgram) (hb : Backward ws) (p d : ℕ) (hp : p < ws.length) :
    peelNode ws p d = (peelStep ws)^[min d ws.length] p := by
  rw [peelNode_iterate]
  by_cases hd : d ≤ ws.length
  · rw [Nat.min_eq_left hd]
  · rw [Nat.min_eq_right (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, d = m + ws.length := ⟨d - ws.length, by omega⟩
    rw [Function.iterate_add_apply]
    clear hd
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, peel_stable ws hb p ws.length (by omega)]

theorem peelNode_out (ws : WordProgram) (p d : ℕ) (hp : ws.length ≤ p) : peelNode ws p d = p := by
  rw [peelNode_iterate]
  have hfix : peelStep ws p = p := by
    simp [peelStep, readoutSplit, List.getD_eq_getElem?_getD, List.getElem?_eq_none hp]
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply, hfix, ih]

theorem peelNode_min' (ws : WordProgram) (hb : Backward ws) (p d : ℕ) :
    peelNode ws p d = (peelStep ws)^[min d ws.length] p := by
  by_cases hp : p < ws.length
  · exact peelNode_min ws hb p d hp
  · rw [peelNode_out ws p d (by omega), ← peelNode_iterate, peelNode_out ws p _ (by omega)]

/-! ## The programs -/

section Prog

open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run wordNodeCodeProgram
  wordNodeCodeProgram_run CodeB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run takeP takeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run addP addP_run singleProgram singleProgram_run)

/-- **One step of the peeling as a program.** -/
def peelStepP : Program (ℕ × WordProgram) ℕ (prodBitEncoding NB (listBitEncoding wordNodeBits)) NB :=
  let p : Program _ ℕ (prodBitEncoding NB (listBitEncoding wordNodeBits)) NB := projectFirst _ _
  let ws := projectSecond NB (listBitEncoding wordNodeBits)
  let c := wordNodeCodeProgram.comp (getDP p ws .empty)
  let l := (projectFirst NB NB).comp ((projectSecond NB _).comp c)
  let c2 := wordNodeCodeProgram.comp (getDP l ws .empty)
  ifProgram (isNatProgram ((projectFirst NB _).comp c) 3)
    (ifProgram (isNatProgram ((projectFirst NB _).comp c2) 3) ((projectSecond NB NB).comp ((projectSecond NB _).comp c2)) p) p

theorem peelStepP_run (p : ℕ) (ws : WordProgram) : peelStepP.run (p, ws) = peelStep ws p := by
  unfold peelStepP peelStep readoutSplit
  cases h : ws.getD p .empty with
  | cat l x =>
      cases h2 : ws.getD l .empty with
      | cat y z => simp_all [Direct.wordNodeCode, List.getD_eq_getElem?_getD]
      | empty => simp_all [Direct.wordNodeCode, List.getD_eq_getElem?_getD]
      | letter a o => cases o <;> simp_all [Direct.wordNodeCode, List.getD_eq_getElem?_getD]
      | dual a => simp_all [Direct.wordNodeCode, List.getD_eq_getElem?_getD]
  | empty => simp_all [Direct.wordNodeCode, List.getD_eq_getElem?_getD]
  | letter a o => cases o <;> simp_all [Direct.wordNodeCode, List.getD_eq_getElem?_getD]
  | dual a => simp_all [Direct.wordNodeCode, List.getD_eq_getElem?_getD]

theorem peelStepP_size (p : ℕ) (ws : WordProgram) :
    NB.size (peelStepP.run (p, ws)) ≤ NB.size p + 1 * (listBitEncoding wordNodeBits).size ws + 0 := by
  rw [peelStepP_run]
  unfold peelStep readoutSplit
  cases h : ws.getD p .empty with
  | cat l x =>
      simp only [h]
      cases h2 : ws.getD l .empty with
      | cat y z =>
          have := child_size_le (n := l) (a := z) (Or.inr (Or.inl ⟨y, h2⟩))
          simp only [h2, CompileProg.NB, Section14Record.NB] at *
          omega
      | _ => simp only [h2]; omega
  | _ => simp only [h]; omega

/-- **The peeling as a program**, a fold over copies of the program. -/
def peelFoldP : Program (ℕ × List WordProgram) ℕ (prodBitEncoding NB (listBitEncoding (listBitEncoding wordNodeBits)))
    NB :=
  linFold NB (listBitEncoding wordNodeBits) peelStepP 1 0 peelStepP_size

theorem peelFoldP_run (ws : WordProgram) (f p : ℕ) :
    peelFoldP.run (p, List.replicate f ws) = (peelStep ws)^[f] p := by
  rw [peelFoldP, linFold_run]
  induction f generalizing p with
  | zero => rfl
  | succ f ih => rw [List.replicate_succ, List.foldl_cons, peelStepP_run, ih, Function.iterate_succ_apply]

variable {X : Type} {eX : BitEncoding X} (wsP : Program X WordProgram eX (listBitEncoding wordNodeBits))

/-- **The node left after the absorbed crossings are peeled off, as a program.** -/
def peelP (pP dP : Program X ℕ eX NB) : Program X ℕ eX NB :=
  peelFoldP.comp (pP.fanout (mapWithProgram ((framedPrefixRange wordNodeBits).comp (dP.fanout wsP)) (inProgram wsP)))

theorem peelP_run (pP dP : Program X ℕ eX NB) (x : X) (hb : Backward (wsP.run x)) :
    (peelP wsP pP dP).run x = peelNode (wsP.run x) (pP.run x) (dP.run x) := by
  rw [peelNode_min' _ hb]
  unfold peelP
  simp only [Program.comp_run, Program.fanout_run, mapWithProgram_run, framedPrefixRange_run, inProgram_run, List.map_const',
    List.length_range]
  exact peelFoldP_run _ _ _

/-- The number of local tensors of an event, as a program. -/
def evCostP {Y : Type} {eY : BitEncoding Y} (e : Program Y Ev eY evBits) : Program Y ℕ eY NB :=
  let f := (injOutP evFieldsBits Ev.fields Ev.fields_injective).comp e
  let t := (projectFirst NB _).comp f
  let d := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond TB _).comp ((projectSecond NB _).comp f)))
  ifProgram (isNatProgram t 1) (natProgram 1) (ifProgram (isNatProgram t 2) (addP d (natProgram 1)) (natProgram 0))

theorem evCostP_run {Y : Type} {eY : BitEncoding Y} (e : Program Y Ev eY evBits) (y : Y) :
    (evCostP e).run y = evCost (e.run y) := by
  unfold evCostP
  have hf : ((injOutP evFieldsBits Ev.fields Ev.fields_injective).comp e).run y = (e.run y).fields := rfl
  simp only [ifProgram_run, isNatProgram_run, Program.comp_run, hf, projectFirst_run, projectSecond_run, natProgram_run, addP_run]
  cases e.run y <;> simp [Ev.fields, evCost]

end Prog

theorem readoutsEv_eq (ws : WordProgram) : ∀ (es : List Ev) (j : ℕ),
    (readoutsEv ws es j).1 = (es.mapIdx fun k e => rdOut ws (j + ((es.take k).map evCost).sum) e).flatten
  | [], j => rfl
  | e :: es, j => by
      rw [readoutsEv, readoutsEv_eq ws es, List.mapIdx_cons, List.flatten_cons]
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      congr 2
      congr 1
      funext k e'
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [Nat.add_assoc]

section Prog2

open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run
  flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run takeP takeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run addP addP_run singleProgram singleProgram_run)

variable {X : Type} {eX : BitEncoding X} (wsP : Program X WordProgram eX (listBitEncoding wordNodeBits))

/-- **The readout leaves of a list of events, as a program**, from the number `j`. -/
def readoutsP (evsP : Program X (List Ev) eX evsB) (jProgram : Program X ℕ eX NB) :
    Program X (List (ℕ × ℕ)) eX (listBitEncoding (prodBitEncoding NB NB)) :=
  let e : Program ((ℕ × Ev) × X) Ev (prodBitEncoding (prodBitEncoding NB evBits) eX) evBits :=
    (projectSecond NB evBits).comp (entProgram _)
  let f := (injOutP evFieldsBits Ev.fields Ev.fields_injective).comp e
  let p := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond TB _).comp ((projectSecond NB _).comp f)))
  let d := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond TB _).comp ((projectSecond NB _).comp f)))
  let jk := addP (inProgram jProgram) (naturalListSum.comp (mapWithProgram (takeP ((projectFirst NB evBits).comp (entProgram _)) (inProgram evsP))
    (evCostP (entProgram evBits))))
  flatMapWithProgram (enumProgram evsP)
    (ifProgram (isNatProgram ((projectFirst NB _).comp f) 2) (singleProgram (jk.fanout (peelP (inProgram wsP) p d)))
      (constant _ (listBitEncoding (prodBitEncoding NB NB)) []))

theorem readoutsP_run (evsP : Program X (List Ev) eX evsB) (jProgram : Program X ℕ eX NB) (x : X)
    (hb : Backward (wsP.run x)) :
    (readoutsP wsP evsP jProgram).run x = (readoutsEv (wsP.run x) (evsP.run x) (jProgram.run x)).1 := by
  rw [readoutsEv_eq]
  unfold readoutsP
  rw [flatMapWithProgram_run, enumProgram_run, flatMap_mapIdx_pair]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_mapIdx]
    have hf : ∀ ev : Ev, ∀ y, ((injOutP evFieldsBits Ev.fields Ev.fields_injective).comp
        ((projectSecond NB evBits).comp (entProgram (eI := eX) (prodBitEncoding NB evBits)))).run ((k, ev), y) =
        ev.fields := fun _ _ => rfl
    simp only [ifProgram_run, isNatProgram_run, hf, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, singleProgram_run,
      Program.fanout_run, addP_run, inProgram_run, naturalListSum_run, mapWithProgram_run, takeP_run, evCostP_run,
      constant_run]
    rw [peelP_run (inProgram wsP) _ _ (((k, (evsP.run x)[k]'(by simpa using h1)), x)) hb]
    simp only [Program.comp_run, projectFirst_run, projectSecond_run, hf, inProgram_run]
    cases (evsP.run x)[k]'(by simpa using h1) <;> simp [Ev.fields, rdOut, List.map_take]

/-- **The readout leaves of a tree with the numbers of their local tensors, as a program.** -/
def readoutLegsP (tP : Program X RTree eX rtreeBits) : Program X (List (ℕ × ℕ)) eX (listBitEncoding (prodBitEncoding NB NB)) :=
  readoutsP wsP (treeEvsP tP) (natProgram 2)

theorem readoutLegsP_run (tP : Program X RTree eX rtreeBits) (x : X) (hb : Backward (wsP.run x)) :
    (readoutLegsP wsP tP).run x = (RTree.readoutLegs (wsP.run x) (tP.run x) 2).1 := by
  rw [readoutLegsP, readoutsP_run wsP _ _ x hb, treeEvsP_run, natProgram_run, readoutLegs_eq]

end Prog2

/-! ## The words of the local tensors of a detached tree from the events -/

section Local

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- The local tensor of one event at the number `j`, with its words. -/
def lwOut (s : Bool) (j : ℕ) : Ev → List (ℕ × Word × Word)
  | .dup => [(j, [Cat.colourLetter s false], [Cat.colourLetter s false, Cat.colourLetter s false])]
  | .rd k _ _ => [(j, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k))]
  | _ => []

/-- **The local tensors of a list of events with their words**, from the number `j`, with the number reached. -/
def localWordsEv (s : Bool) : List Ev → ℕ → List (ℕ × Word × Word) × ℕ
  | [], j => ([], j)
  | e :: es, j => (lwOut Cat s j e ++ (localWordsEv s es (j + evCost e)).1, (localWordsEv s es (j + evCost e)).2)

theorem localWordsEv_append (s : Bool) : ∀ (a b : List Ev) (j : ℕ),
    localWordsEv Cat s (a ++ b) j = ((localWordsEv Cat s a j).1 ++ (localWordsEv Cat s b (localWordsEv Cat s a j).2).1,
      (localWordsEv Cat s b (localWordsEv Cat s a j).2).2)
  | [], b, j => by simp [localWordsEv]
  | e :: a, b, j => by
      rw [List.cons_append, localWordsEv, localWordsEv_append s a b, localWordsEv]
      simp [List.append_assoc]

mutual
theorem localWords_eq (s : Bool) : ∀ (t : RTree) (j : ℕ),
    RTree.localWords Cat s t j = localWordsEv Cat s (treeEvs t) j
  | .equality cs, j => by rw [RTree.localWords, treeEvs, localWords_forest_eq s cs j]
  | .crossing _ p inv c, j => by
      rw [RTree.localWords, treeEvs, List.cons_append, localWordsEv, localWordsEv_append, localWords_eq s c]
      simp [localWordsEv, evCost, lwOut]
  | .readout _ k p d, j => by simp [RTree.localWords, treeEvs, localWordsEv, evCost, lwOut, Nat.add_assoc]
  | .corner _, j => by simp [RTree.localWords, treeEvs, localWordsEv, evCost, lwOut]

theorem localWords_forest_eq (s : Bool) : ∀ (cs : RForest) (j : ℕ),
    RForest.localWords Cat s cs j = localWordsEv Cat s (forestEvs cs) j
  | .nil, j => by simp [RForest.localWords, forestEvs, localWordsEv, evCost, lwOut]
  | .cons t .nil, j => by rw [RForest.localWords, forestEvs, localWords_eq s t]
  | .cons t (.cons u rest), j => by
      rw [RForest.localWords, forestEvs, localWordsEv_append, localWordsEv_append, localWordsEv,
        ← localWords_eq s t, ← localWords_forest_eq s (.cons u rest)]
      simp [localWordsEv, evCost, lwOut]
end

theorem localWordsEv_fst (s : Bool) : ∀ (es : List Ev) (j : ℕ),
    (localWordsEv Cat s es j).1 = (es.mapIdx fun k e => lwOut Cat s (j + ((es.take k).map evCost).sum) e).flatten
  | [], j => rfl
  | e :: es, j => by
      rw [localWordsEv, localWordsEv_fst s es, List.mapIdx_cons, List.flatten_cons]
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      congr 2
      congr 1
      funext k e'
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [Nat.add_assoc]

theorem localWordsEv_snd (s : Bool) : ∀ (es : List Ev) (j : ℕ),
    (localWordsEv Cat s es j).2 = j + (es.map evCost).sum
  | [], j => rfl
  | e :: es, j => by rw [localWordsEv, localWordsEv_snd s es]; simp; omega

end Local

/-! ## The words of the local tensors of a detached tree, as a program -/

section DetProg

open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run takeP takeP_run lookupDP lookupDP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run addP addP_run singleProgram singleProgram_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

theorem find?_lookupV {V : Type} (l : List (ℕ × V)) (j : ℕ) :
    ((l.map fun e => (e.1, some e.2)).lookup j).getD none = (l.find? fun e => e.1 = j).map Prod.snd := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases h : a.1 = j
      · simp [List.lookup, List.find?, h]
      · have : (j == a.1) = false := by simp; omega
        simp [List.lookup, List.find?, h, this, ih]

variable {J : Type} {eJ : BitEncoding J} (rP : Program J Record eJ recordData) (iP jProgram : Program J ℕ eJ NB)
  (detSrcP : Program (RTree × (WordProgram × ℕ)) Word (prodBitEncoding rtreeBits (prodBitEncoding programBits NB))
    (listBitEncoding PB))
  (sideP : Program Letter Bool PB BB) (wlP : Program Letter Word PB (listBitEncoding PB))
  (rwP : Program (Bool × ℕ) Letter (prodBitEncoding BB NB) PB)

/-- A colour letter of the side read by a program. -/
def colourLetterP {Y : Type} {eY : BitEncoding Y} (sP : Program Y Bool eY BB) (c : Bool) : Program Y Letter eY PB :=
  ifProgram sP (constant eY PB (Cat.colourLetter true c)) (constant eY PB (Cat.colourLetter false c))

@[simp] theorem colourLetterP_run {Y : Type} {eY : BitEncoding Y} (sP : Program Y Bool eY BB) (c : Bool) (y : Y) :
    (colourLetterP Cat sP c).run y = Cat.colourLetter (sP.run y) c := by
  unfold colourLetterP
  rw [ifProgram_run]
  cases sP.run y <;> simp [constant_run]

/-- The encoding of a local tensor with its words. -/
abbrev lWB : BitEncoding (ℕ × Word × Word) := prodBitEncoding NB UVB

/-- **The local tensors of a list of events with their words, as a program**, from the number `2`. -/
def localWordsP (evsP : Program J (List Ev) eJ evsB) (sP : Program J Bool eJ BB) :
    Program J (List (ℕ × Word × Word)) eJ (listBitEncoding lWB) :=
  let e : Program ((ℕ × Ev) × J) Ev (prodBitEncoding (prodBitEncoding NB evBits) eJ) evBits :=
    (projectSecond NB evBits).comp (entProgram _)
  let f := (injOutP evFieldsBits Ev.fields Ev.fields_injective).comp e
  let k := (projectFirst NB _).comp ((projectSecond TB _).comp ((projectSecond NB _).comp f))
  let jk := addP (natProgram 2) (naturalListSum.comp (mapWithProgram (takeP ((projectFirst NB evBits).comp (entProgram _)) (inProgram evsP))
    (evCostP (entProgram evBits))))
  let cl := colourLetterP Cat (inProgram sP) false
  flatMapWithProgram (enumProgram evsP)
    (ifProgram (isNatProgram ((projectFirst NB _).comp f) 1)
      (singleProgram (jk.fanout ((singleProgram cl).fanout (EvenProg.consP cl (singleProgram cl)))))
      (ifProgram (isNatProgram ((projectFirst NB _).comp f) 2)
        (singleProgram (jk.fanout ((singleProgram cl).fanout (wlP.comp (rwP.comp ((inProgram sP).fanout k))))))
        (constant _ (listBitEncoding lWB) [])))

theorem localWordsP_run (evsP : Program J (List Ev) eJ evsB) (sP : Program J Bool eJ BB) (x : J)
    (hwl : ∀ a, wlP.run a = Cat.wl a) (hrw : ∀ s k, rwP.run (s, k) = Cat.readoutWire s k) :
    (localWordsP Cat wlP rwP evsP sP).run x = (localWordsEv Cat (sP.run x) (evsP.run x) 2).1 := by
  rw [localWordsEv_fst]
  unfold localWordsP
  rw [flatMapWithProgram_run, enumProgram_run, flatMap_mapIdx_pair]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_mapIdx]
    have hf : ∀ ev : Ev, ∀ y, ((injOutP evFieldsBits Ev.fields Ev.fields_injective).comp
        ((projectSecond NB evBits).comp (entProgram (eI := eJ) (prodBitEncoding NB evBits)))).run ((k, ev), y) =
        ev.fields := fun _ _ => rfl
    simp only [ifProgram_run, isNatProgram_run, hf, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, singleProgram_run,
      Program.fanout_run, addP_run, inProgram_run, naturalListSum_run, mapWithProgram_run, takeP_run, evCostP_run,
      constant_run, EvenProg.consP_run, colourLetterP_run, natProgram_run, hwl, hrw]
    cases (evsP.run x)[k]'(by simpa using h1) <;> simp [Ev.fields, lwOut, List.map_take]

/-- **The words of the local tensor `j` of a detached tree, as a program.** -/
def detWordsP : Program J (Option (Word × Word)) eJ (optionBitEncoding UVB) :=
  let F := nodeFP rP iP
  let w := getDP (natProgram 0) ((projectFirst LNB _).comp ((projectSecond NB _).comp F)) 0
  let t := (optionGetD rtreeBits (.corner 0)).comp ((projectSecond LNB _).comp ((projectSecond LNB _).comp
    ((projectSecond LNB _).comp ((projectSecond NB _).comp F))))
  let src := detSrcP.comp (t.fanout ((programP rP).fanout w))
  let m := getDP (natProgram 0) src (0, false)
  let s := sideP.comp m
  let evs := treeEvsP t
  let lw := localWordsP Cat wlP rwP evs s
  let fin := addP (natProgram 2) (naturalListSum.comp (mapWithProgram evs (evCostP (entProgram evBits))))
  let none' := constant eJ (optionBitEncoding UVB) none
  let pair (u v : Program J Word eJ (listBitEncoding PB)) := (optionSome UVB).comp (u.fanout v)
  ifProgram (isNatProgram (lengthProgram src) 1)
    (ifProgram (isNatProgram jProgram 0)
      (pair (wlP.comp m) (EvenProg.consP (colourLetterP Cat s true) (singleProgram (colourLetterP Cat s false))))
      (ifProgram (isNatProgram jProgram 1)
        (pair (constant eJ _ []) (singleProgram (colourLetterP Cat s false)))
        (ifProgram (eqNP jProgram fin)
          (pair (EvenProg.consP (colourLetterP Cat s true) (singleProgram (colourLetterP Cat s false))) (constant eJ _ []))
          (lookupDP jProgram (mapWithProgram lw (((projectFirst NB UVB).comp (entProgram lWB)).fanout
            ((optionSome UVB).comp ((projectSecond NB UVB).comp (entProgram lWB))))) none'))))
    none'

theorem detWordsP_run (x : J) (hsrc : ∀ t ws w, detSrcP.run (t, (ws, w)) = (K.detached t ws w).src)
    (hside : ∀ a, sideP.run a = Cat.side a) (hwl : ∀ a, wlP.run a = Cat.wl a)
    (hrw : ∀ s k, rwP.run (s, k) = Cat.readoutWire s k) (t : RTree) (w : ℕ)
    (hn : (rP.run x).exprs.getD (iP.run x) (.cup 0) = .detached t w) :
    (detWordsP Cat rP iP jProgram detSrcP sideP wlP rwP).run x = Record.legWords Cat K (rP.run x) (iP.run x) (jProgram.run x) := by
  have hnode : (getDP iP (exprsP rP) (.cup 0)).run x = .detached t w := by
    simp only [getDP_run, exprsP_run]; exact hn
  unfold detWordsP Record.legWords
  rw [hn]
  simp only [ifProgram_run, isNatProgram_run, Program.comp_run, nodeFP, enodeFieldsP_run, hnode, ENode.fields, getDP_run,
    projectFirst_run, projectSecond_run, natProgram_run, optionGetD_run, Option.getD_some, Program.fanout_run,
    programP_run, hsrc, lengthProgram_run, constant_run, optionSome_run, EvenProg.consP_run, singleProgram_run,
    colourLetterP_run, hside, hwl, eqNP_run, addP_run, naturalListSum_run, mapWithProgram_run, evCostP_run, entProgram_run,
    treeEvsP_run, lookupDP_run, localWordsP_run Cat wlP rwP _ _ x hwl hrw, projectFirst_run]
  rw [find?_lookupV]
  simp only [List.getD_cons_zero]
  cases hs : (K.detached t (rP.run x).program w).src with
  | nil => simp
  | cons m rest =>
      cases rest with
      | nil =>
          simp only [List.length_singleton, decide_true, ↓reduceIte, List.getD_cons_zero, localWords_eq,
            localWordsEv_snd]
          by_cases h0 : jProgram.run x = 0
          · simp [h0]
          · by_cases h1 : jProgram.run x = 1
            · simp [h1]
            · by_cases hf : jProgram.run x = 2 + ((treeEvs t).map evCost).sum
              · simp [h0, h1, hf]
              · simp [h0, h1, hf, List.map_map, Function.comp_def]
      | cons m' rest' => simp

end DetProg

end SymPlGH.Paper.Section14Record
