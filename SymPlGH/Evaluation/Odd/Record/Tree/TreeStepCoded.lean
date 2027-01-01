module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStepInstrs
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeKeepTest
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSameTest
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintSpecEq

/-!
# The instructions of the record trees of the tree steps from coded parts

Lemmas 12.7 and 12.8 and Theorem 15.20 and Lemma 15.23.

The juxtaposition of coded complete parts (`codedJoin`) is the code of their juxtaposition (`codeA_joinT`). The
postorder instructions of the record tree of the keep test of the parts are the instructions of the tokens of the
coded juxtaposition in reversed order, then the closure (`blockTokK`, `keepInstrsC`, `keepInstrsC_eq`); those of the
kernel test read the tokens with the number of letters before them, which give the role of a letter in the ladder
(`blockTokS`, `sameInstrsC`, `sameInstrsC_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The juxtaposition of coded parts**: a pair node before every part, the unit of `R` at a multiplier position
last. -/
def codedJoin (Acs : List (List ℕ × List ℕ)) : List ℕ := (Acs.map fun A => 1 :: A.1).flatten ++ [3, 0]

/-- Flat-mapping a reversed list is flattening the reversed map. -/
theorem flatMap_reverse_eq {α β : Type} (l : List α) (f : α → List β) :
    l.reverse.flatMap f = ((l.map f).reverse).flatten := by
  rw [List.flatMap_def, List.map_reverse]

/-- The head of the length-one slice at `p` is the entry at `p`. -/
theorem headD_take_drop {α : Type} (l : List α) (p : ℕ) (a : α) : ((l.drop p).take 1).headD a = l.getD p a := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l.drop p with
  | nil =>
    have : l.length ≤ p := List.drop_eq_nil_iff.mp h
    rw [List.getElem?_eq_none (by omega)]
    rfl
  | cons x xs =>
    have h1 : l[p]? = some x := by
      rw [← List.head?_drop, h]
      rfl
    rw [h1]
    rfl

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws) {d : ℕ} (pc : R.Perms → Fin d)

/-- **The code of a juxtaposition of complete parts** is the juxtaposition of their codes. -/
theorem codeA_joinT : ∀ (As : List (DTree (DNode R) × List (Option (Fin R.letters)))),
    (∀ A ∈ As, R.TreeFacts laws A) → (R.codeA pc (R.joinT laws As)).1 = codedJoin (As.map (R.codeA pc))
  | [], _ => by
    have h1 : R.dOutputs DNode.cupRoot = [some none] := rfl
    simp [joinT, codeA, codedJoin, DTree.star, h1, DTree.flatOf, DTree.flatOfL, DTree.leaves, tokCode, dcode, dtag,
      dpay, ocode]
  | A :: As, hf => by
    obtain ⟨-, hl, -⟩ := hf A List.mem_cons_self
    obtain ⟨-, hl', -⟩ := R.treeFacts_joinT laws As fun B hB => hf B (List.mem_cons_of_mem _ hB)
    have hrest := codeA_joinT As fun B hB => hf B (List.mem_cons_of_mem _ hB)
    change (R.codeA pc (.node .pair [A.1, (R.joinT laws As).1], A.2 ++ (R.joinT laws As).2)).1 = _
    rw [codeA_pair (pc := pc) A (R.joinT laws As) hl hl']
    simp only [codedJoin, List.map_cons, List.flatten_cons, List.cons_append, List.append_assoc] at hrest ⊢
    rw [hrest]

/-- **The instructions of a token of a coded tree in the keep test**: a leaf with its position type, a node with the
binary instructions of its children and its unary instruction. -/
def blockTokK (tok : ℕ) : List (FixedRecordInstruction (Fin R.choiceBound) (Fin (R.letters + 1))
    (Fin (8 * R.dpayBound d) ⊕ Fin 1) ((Fin (8 * R.dpayBound d) × Fin (R.bondB laws pc + 1)) ⊕ Fin 1)) :=
  if tok % 2 = 0 then
    if h : tok / 2 < R.letters + 1 then [Sum.inl (⟨tok / 2, h⟩, R.leafAllowed ⟨tok / 2, h⟩)] else []
  else if h : tok / 2 < 8 * R.dpayBound d then
    DTree.nodeBlock (A := R.codedAlphabet laws pc) (U := Fin 1) (Bx := Fin 1) (B := R.bondB laws pc) R.choice0
      ⟨tok / 2, h⟩ ((R.codedAlphabet laws pc).outputs ⟨tok / 2, h⟩).length
  else []

/-- The keyed block tokens of a leaf are its tag with its allowed values. -/
theorem blockTokK_leaf (o : Option (Fin R.letters)) :
    R.blockTokK laws pc (2 * R.ocode o) = [Sum.inl (R.tagOfO o, R.leafAllowed (R.tagOfO o))] := by
  have h := R.ocode_lt o
  unfold blockTokK
  rw [ite_eq_left (by omega), dite_eq_left (by omega)]
  have e : (⟨2 * R.ocode o / 2, by omega⟩ : Fin (R.letters + 1)) = R.tagOfO o := Fin.ext (by simp [tagOfO])
  rw [e]

/-- **The instructions of the keep test from the coded juxtaposition**: the tokens in reversed order, then the
closure. -/
def keepInstrsC (flat : List ℕ) : List (FixedRecordInstruction (Fin R.choiceBound) (Fin (R.letters + 1))
    (Fin (8 * R.dpayBound d) ⊕ Fin 1) ((Fin (8 * R.dpayBound d) × Fin (R.bondB laws pc + 1)) ⊕ Fin 1)) :=
  flat.reverse.flatMap (R.blockTokK laws pc) ++ [Sum.inr (Sum.inl (Sum.inr 0, R.closeChoices))]

variable {pc}

/-- The keyed block tokens of a node are the encoded node at the bond bound. -/
theorem blockTokK_node (hpc : Function.Injective pc) (ν : DNode R) (n : ℕ) (hn : (R.dOutputs ν).length = n) :
    R.blockTokK laws pc (2 * R.dcode pc ν + 1) =
      DTree.nodeBlock (A := R.codedAlphabet laws pc) (U := Fin 1) (Bx := Fin 1) (B := R.bondB laws pc) R.choice0
        (R.encN pc ν) n := by
  have h := R.dcode_lt pc ν
  unfold blockTokK
  rw [ite_eq_right (by omega), dite_eq_left (by omega)]
  have e : (⟨(2 * R.dcode pc ν + 1) / 2, by omega⟩ : Fin (8 * R.dpayBound d)) = R.encN pc ν :=
    Fin.ext (by simp [encN]; omega)
  rw [e, R.outputs_encN laws hpc, hn]

mutual
/-- **The items of a tree read as tokens in the keep test.** -/
theorem preItems_keep (hpc : Function.Injective pc) : ∀ (T : DTree (DNode R)) (p : ℕ)
    (gs : List (Option (Fin R.letters))), DTree.WF (R.distAlphabet laws) T →
    (DTree.preItems (T.mapNode (R.encN pc)) p).map (DTree.itemBlock (A := R.codedAlphabet laws pc) (U := Fin 1)
      (Bx := Fin 1) (B := R.bondB laws pc) (R.tagsOf gs) R.leafAllowed R.choice0) =
      (DTree.flatOf T ((gs.drop p).take T.leaves)).map fun t => R.blockTokK laws pc (R.tokCode pc t)
  | .leaf, p, gs, _ => by
    simp only [DTree.mapNode, DTree.preItems, List.map_cons, List.map_nil, DTree.itemBlock, DTree.flatOf,
      DTree.leaves, tokCode, Sum.elim_inl, R.blockTokK_leaf laws pc, tagsOf, headD_take_drop]
  | .node ν cs, p, gs, hT => by
    obtain ⟨h1, h2⟩ := hT
    simp only [DTree.mapNode, DTree.preItems, List.map_cons, DTree.itemBlock, DTree.flatOf, DTree.leaves,
      tokCode, Sum.elim_inr]
    rw [R.blockTokK_node laws hpc ν (DTree.mapNodeL (R.encN pc) cs).length
        (by rw [DTree.length_mapNodeL]; exact h1),
      preItemsL_keep hpc cs p gs h2]
    rfl
/-- The items of a list of trees read as tokens in the keep test. -/
theorem preItemsL_keep (hpc : Function.Injective pc) : ∀ (cs : List (DTree (DNode R))) (p : ℕ)
    (gs : List (Option (Fin R.letters))), DTree.WFL (R.distAlphabet laws) cs →
    (DTree.preItemsL (DTree.mapNodeL (R.encN pc) cs) p).map (DTree.itemBlock (A := R.codedAlphabet laws pc)
      (U := Fin 1) (Bx := Fin 1) (B := R.bondB laws pc) (R.tagsOf gs) R.leafAllowed R.choice0) =
      (DTree.flatOfL cs ((gs.drop p).take (DTree.leavesL cs))).map fun t => R.blockTokK laws pc (R.tokCode pc t)
  | [], _, _, _ => rfl
  | c :: cs, p, gs, hcs => by
    obtain ⟨hc, hcs⟩ := hcs
    simp only [DTree.mapNodeL, DTree.preItemsL, List.map_append, DTree.flatOfL, DTree.leaves_mapNode]
    rw [preItems_keep hpc c p gs hc, preItemsL_keep hpc cs (p + c.leaves) gs hcs]
    have e1 : ((gs.drop p).take (DTree.leavesL (c :: cs))).take c.leaves = (gs.drop p).take c.leaves := by
      rw [List.take_take]
      congr 1
      change min c.leaves (c.leaves + DTree.leavesL cs) = c.leaves
      omega
    have e2 : ((gs.drop p).take (DTree.leavesL (c :: cs))).drop c.leaves =
        (gs.drop (p + c.leaves)).take (DTree.leavesL cs) := by
      rw [List.drop_take, List.drop_drop]
      congr 1
      change c.leaves + DTree.leavesL cs - c.leaves = DTree.leavesL cs
      omega
    rw [e1, e2]
end

/-- **The instructions of the record tree of the keep test** of complete parts are those of their coded
juxtaposition. -/
theorem keepInstrsC_eq (hpc : Function.Injective pc) (As : List (DTree (DNode R) × List (Option (Fin R.letters))))
    (hf : ∀ A ∈ As, R.TreeFacts laws A) :
    R.keepInstrsC laws pc (codedJoin (As.map (R.codeA pc))) = (R.keepTree laws pc As).postorder := by
  obtain ⟨hwf, hlv, -, -, -⟩ := R.treeFacts_joinT laws As hf
  unfold keepInstrsC keepTree
  rw [FixedRecordTree.postorder, DTree.postorder_fixedOf _ _ _ (fun n => R.dOutputs_ne_nil _) _ _
    (R.wf_mapNode laws hpc _ hwf), ← R.codeA_joinT laws pc As hf, flatMap_reverse_eq, flatMap_reverse_eq,
    R.preItems_keep laws hpc _ 0 _ hwf, List.drop_zero, List.take_of_length_le (by rw [hlv])]
  simp only [codeA, List.map_map]
  rfl

/-! ## The kernel test -/

end RecordDatum

/-- A leaf token of a letter position. -/
def isLetterTok (tok : ℕ) : Bool := decide (tok % 2 = 0 ∧ tok / 2 ≠ 0)

/-- **The tokens of a coded tree with the number of letter positions before them**, from `b` on. -/
def withCounts : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | b, t :: ts => (t, b) :: withCounts (b + if isLetterTok t then 1 else 0) ts

/-- Counting with offsets over a concatenation shifts the second part by its letters. -/
theorem withCounts_append : ∀ (b : ℕ) (l l' : List ℕ),
    withCounts b (l ++ l') = withCounts b l ++ withCounts (b + l.countP isLetterTok) l'
  | b, [], l' => by simp [withCounts]
  | b, t :: l, l' => by
    simp only [List.cons_append, withCounts, List.countP_cons]
    rw [withCounts_append _ l l']
    congr 3
    split_ifs <;> omega

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws) {d : ℕ} (pc : R.Perms → Fin d)

/-- A slot token is a letter token exactly when the slot is filled. -/
theorem isLetterTok_tokCode_leaf (o : Option (Fin R.letters)) :
    isLetterTok (R.tokCode pc (Sum.inl o)) = decide (o ≠ none) := by
  cases o <;> simp [isLetterTok, tokCode, ocode]

/-- A node token is not a letter token. -/
theorem isLetterTok_tokCode_node (ν : DNode R) : isLetterTok (R.tokCode pc (Sum.inr ν)) = false := by
  simp [isLetterTok, tokCode]

mutual
/-- **The letter positions of a coded tree** are those of its leaves. -/
theorem countProgram_flatOf : ∀ (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))),
    ((DTree.flatOf T ts).map (R.tokCode pc)).countP isLetterTok = R.nLetters (ts.take T.leaves)
  | .leaf, ts => by
    cases ts with
    | nil => simp [DTree.flatOf, R.isLetterTok_tokCode_leaf pc, nLetters]
    | cons o ts =>
      cases o <;> simp [DTree.flatOf, DTree.leaves, R.isLetterTok_tokCode_leaf pc, nLetters]
  | .node ν cs, ts => by
    simp only [DTree.flatOf, List.map_cons, List.countP_cons, R.isLetterTok_tokCode_node pc, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero, DTree.leaves]
    exact countProgram_flatOfL cs ts
/-- The letter positions of a coded list of trees are those of their leaves. -/
theorem countProgram_flatOfL : ∀ (cs : List (DTree (DNode R))) (ts : List (Option (Fin R.letters))),
    ((DTree.flatOfL cs ts).map (R.tokCode pc)).countP isLetterTok = R.nLetters (ts.take (DTree.leavesL cs))
  | [], ts => by simp [DTree.flatOfL, DTree.leavesL, nLetters]
  | c :: cs, ts => by
    simp only [DTree.flatOfL, List.map_append, List.countP_append]
    rw [countProgram_flatOf c, countProgram_flatOfL cs, List.take_take, min_self,
      show DTree.leavesL (c :: cs) = c.leaves + DTree.leavesL cs from rfl, List.take_add, R.nLetters_append]
end

/-- **The instructions of a token of a coded tree in the kernel test**, with the number of letters before it: a leaf
with its position type and its role in the ladder, a node with the binary instructions of its children and its unary
instruction. -/
def blockTokS (f : Bool) (k : ℕ) (win : Bool) (tn : ℕ × ℕ) : List (FixedRecordInstruction (Fin R.choiceBound) R.LfS
    ((Bool × Fin (8 * R.dpayBound d)) ⊕ Fin 2) (((Bool × Fin (8 * R.dpayBound d)) × Fin (R.bondB laws pc + 1)) ⊕
      Fin 1)) :=
  if tn.1 % 2 = 0 then
    if h : tn.1 / 2 < R.letters + 1 then
      [Sum.inl ((f, ⟨tn.1 / 2, h⟩, ⟨roleOf k win tn.2, roleOf_lt k win tn.2⟩),
        R.sameAllowed (f, ⟨tn.1 / 2, h⟩, ⟨roleOf k win tn.2, roleOf_lt k win tn.2⟩))]
    else []
  else if h : tn.1 / 2 < 8 * R.dpayBound d then
    DTree.nodeBlock (A := R.codedAlphabet2 laws pc) (U := Fin 2) (Bx := Fin 1) (B := R.bondB laws pc) R.choice0
      (f, ⟨tn.1 / 2, h⟩) ((R.codedAlphabet2 laws pc).outputs (f, ⟨tn.1 / 2, h⟩)).length
  else []

/-- **The instructions of the kernel test from two coded juxtapositions**: for each, the tokens with the numbers of
letters before them in reversed order and its closure, then the joining node. -/
def sameInstrsC (k : ℕ) (win : Bool) (flat flat' : List ℕ) : List (FixedRecordInstruction (Fin R.choiceBound)
    R.LfS ((Bool × Fin (8 * R.dpayBound d)) ⊕ Fin 2)
    (((Bool × Fin (8 * R.dpayBound d)) × Fin (R.bondB laws pc + 1)) ⊕ Fin 1)) :=
  ((withCounts 0 flat).reverse.flatMap (R.blockTokS laws pc false k win) ++
      [Sum.inr (Sum.inl (Sum.inr 0, R.colChoices))]) ++
    ((withCounts 0 flat').reverse.flatMap (R.blockTokS laws pc true k win) ++
      [Sum.inr (Sum.inl (Sum.inr 1, R.colChoices))]) ++
    [Sum.inr (Sum.inr (Sum.inr 0, [R.choice0]))]

/-- The same-test block tokens of a leaf are its tag with its role. -/
theorem blockTokS_leaf (f : Bool) (k : ℕ) (win : Bool) (o : Option (Fin R.letters)) (n : ℕ) :
    R.blockTokS laws pc f k win (2 * R.ocode o, n) =
      [Sum.inl ((f, R.tagOfO o, ⟨roleOf k win n, roleOf_lt k win n⟩),
        R.sameAllowed (f, R.tagOfO o, ⟨roleOf k win n, roleOf_lt k win n⟩))] := by
  have h := R.ocode_lt o
  unfold blockTokS
  rw [ite_eq_left (by simp), dite_eq_left (by omega)]
  have e : (⟨2 * R.ocode o / 2, by omega⟩ : Fin (R.letters + 1)) = R.tagOfO o := Fin.ext (by simp [tagOfO])
  rw [e]

variable {pc}

/-- The same-test block tokens of a node are the conjugate-encoded node at the bond bound. -/
theorem blockTokS_node (hpc : Function.Injective pc) (f : Bool) (k : ℕ) (win : Bool) (ν : DNode R) (n m : ℕ)
    (hn : (R.dOutputs ν).length = m) :
    R.blockTokS laws pc f k win (2 * R.dcode pc ν + 1, n) =
      DTree.nodeBlock (A := R.codedAlphabet2 laws pc) (U := Fin 2) (Bx := Fin 1) (B := R.bondB laws pc) R.choice0
        (R.encN2 pc f ν) m := by
  have h := R.dcode_lt pc ν
  unfold blockTokS
  rw [ite_eq_right (by omega), dite_eq_left (by omega)]
  have e : ((f, ⟨(2 * R.dcode pc ν + 1) / 2, by omega⟩) : Bool × Fin (8 * R.dpayBound d)) = R.encN2 pc f ν := by
    simp only [encN2, encN, Prod.mk.injEq, true_and]
    exact Fin.ext (by simp only; omega)
  rw [e, R.outputs_encN2 laws hpc, hn]

mutual
/-- **The items of a tree read as tokens in the kernel test**, with the numbers of letters before them. -/
theorem preItems_same (hpc : Function.Injective pc) (f : Bool) (k : ℕ) (win : Bool) : ∀ (T : DTree (DNode R))
    (p : ℕ) (gs : List (Option (Fin R.letters))), DTree.WF (R.distAlphabet laws) T →
    (DTree.preItems (T.mapNode (R.encN2 pc f)) p).map (DTree.itemBlock (A := R.codedAlphabet2 laws pc) (U := Fin 2)
      (Bx := Fin 1) (B := R.bondB laws pc) (R.sameTags f gs k win) R.sameAllowed R.choice0) =
      (withCounts (R.nLetters (gs.take p)) ((DTree.flatOf T ((gs.drop p).take T.leaves)).map (R.tokCode pc))).map
        (R.blockTokS laws pc f k win)
  | .leaf, p, gs, _ => by
    simp only [DTree.mapNode, DTree.preItems, List.map_cons, List.map_nil, DTree.itemBlock, DTree.flatOf,
      DTree.leaves, tokCode, Sum.elim_inl, withCounts, R.blockTokS_leaf laws pc, sameTags, headD_take_drop]
  | .node ν cs, p, gs, hT => by
    obtain ⟨h1, h2⟩ := hT
    simp only [DTree.mapNode, DTree.preItems, List.map_cons, DTree.itemBlock, DTree.flatOf, DTree.leaves,
      withCounts]
    rw [show R.tokCode pc (Sum.inr ν) = 2 * R.dcode pc ν + 1 from rfl,
      R.blockTokS_node laws hpc f k win ν _ (DTree.mapNodeL (R.encN2 pc f) cs).length
        (by rw [DTree.length_mapNodeL]; exact h1),
      show isLetterTok (2 * R.dcode pc ν + 1) = false from R.isLetterTok_tokCode_node pc ν]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [preItemsL_same hpc f k win cs p gs h2]
/-- The items of a list of trees read as tokens in the kernel test. -/
theorem preItemsL_same (hpc : Function.Injective pc) (f : Bool) (k : ℕ) (win : Bool) :
    ∀ (cs : List (DTree (DNode R))) (p : ℕ) (gs : List (Option (Fin R.letters))),
    DTree.WFL (R.distAlphabet laws) cs →
    (DTree.preItemsL (DTree.mapNodeL (R.encN2 pc f) cs) p).map (DTree.itemBlock (A := R.codedAlphabet2 laws pc)
      (U := Fin 2) (Bx := Fin 1) (B := R.bondB laws pc) (R.sameTags f gs k win) R.sameAllowed R.choice0) =
      (withCounts (R.nLetters (gs.take p))
        ((DTree.flatOfL cs ((gs.drop p).take (DTree.leavesL cs))).map (R.tokCode pc))).map
        (R.blockTokS laws pc f k win)
  | [], _, _, _ => rfl
  | c :: cs, p, gs, hcs => by
    obtain ⟨hc, hcs⟩ := hcs
    simp only [DTree.mapNodeL, DTree.preItemsL, List.map_append, DTree.flatOfL, DTree.leaves_mapNode]
    rw [preItems_same hpc f k win c p gs hc, preItemsL_same hpc f k win cs (p + c.leaves) gs hcs]
    have e1 : ((gs.drop p).take (DTree.leavesL (c :: cs))).take c.leaves = (gs.drop p).take c.leaves := by
      rw [List.take_take]
      congr 1
      change min c.leaves (c.leaves + DTree.leavesL cs) = c.leaves
      omega
    have e2 : ((gs.drop p).take (DTree.leavesL (c :: cs))).drop c.leaves =
        (gs.drop (p + c.leaves)).take (DTree.leavesL cs) := by
      rw [List.drop_take, List.drop_drop]
      congr 1
      change c.leaves + DTree.leavesL cs - c.leaves = DTree.leavesL cs
      omega
    rw [e1, e2, withCounts_append, R.countProgram_flatOf pc, List.take_take, min_self, ← R.nLetters_append,
      ← List.take_add, List.map_append]
end

/-- **The instructions of the record tree of the kernel test** of two lists of complete parts are those of their coded
juxtapositions. -/
theorem sameInstrsC_eq (hpc : Function.Injective pc) (As As' : List (DTree (DNode R) × List (Option (Fin R.letters))))
    (hf : ∀ A ∈ As, R.TreeFacts laws A) (hf' : ∀ A ∈ As', R.TreeFacts laws A) (k : ℕ) (win : Bool) :
    R.sameInstrsC laws pc k win (codedJoin (As.map (R.codeA pc))) (codedJoin (As'.map (R.codeA pc))) =
      (R.sameTree laws pc As As' k win).postorder := by
  obtain ⟨hwf, hlv, -, -, -⟩ := R.treeFacts_joinT laws As hf
  obtain ⟨hwf', hlv', -, -, -⟩ := R.treeFacts_joinT laws As' hf'
  unfold sameInstrsC sameTree
  simp only [FixedRecordTree.postorder]
  rw [DTree.postorder_fixedOf _ _ _ (fun n => R.dOutputs_ne_nil _) _ _ (R.wf_mapNode2 laws hpc false _ hwf),
    DTree.postorder_fixedOf _ _ _ (fun n => R.dOutputs_ne_nil _) _ _ (R.wf_mapNode2 laws hpc true _ hwf'),
    ← R.codeA_joinT laws pc As hf, ← R.codeA_joinT laws pc As' hf', flatMap_reverse_eq, flatMap_reverse_eq,
    flatMap_reverse_eq, flatMap_reverse_eq, R.preItems_same laws hpc false k win _ 0 _ hwf,
    R.preItems_same laws hpc true k win _ 0 _ hwf', List.drop_zero, List.drop_zero, List.take_zero, List.take_zero,
    List.take_of_length_le (l := (R.joinT laws As).2) (by rw [hlv]),
    List.take_of_length_le (l := (R.joinT laws As').2) (by rw [hlv'])]
  simp only [codeA]
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
