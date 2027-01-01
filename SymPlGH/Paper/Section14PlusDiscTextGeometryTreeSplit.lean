module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyStep
public import SymPlGH.Paper.Section14RecordPlusDecoProgramTreeProg
public import SymPlGH.Paper.Section14RecordProgramEntrance
public import SymPlGH.Paper.Section14RecordPlusDecoRunChainRoots

/-!
# The subtrees of a detached tree, as programs (Lemma 14.36)

The entries of the disc of a detached tree (`Record.detTreeE`) are read from the subtrees of its equality tensors
and crossings. A tree is stored by its tokens; its records in preorder (`treeRecs`) are read from the tokens by a
program. The first subtree of an equality tensor takes the records counted by a fold that keeps the number of subtrees
still to be read (`firstStep`, `first_tree`); so the first subtree and the equality tensor of the further subtrees are
programs on the tree (`eqFirstP`, `eqRestP`), and so is the child of a crossing (`crossChildP`).

The length of the string of the dual items of a tree (`dualItemsLen`) is the sum of the lengths of the words of the
nodes of its events, zero at a corner leaf (`dualItemsLen_evs`, `treeDilP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct.CompileProg (TB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (takeP takeP_run dropP dropP_run mapWithProgram mapWithProgram_run entProgram
  entProgram_run inProgram inProgram_run natProgram natProgram_run flatMapWithProgram flatMapWithProgram_run
  lengthProgram lengthProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run subP subP_run isNatProgram
  isNatProgram_run consP consP_run andBP andBP_run leP leP_run orBP orBP_run)

/-! ## The records of a tree -/

mutual
theorem flatten_treeRecs : ∀ t : RTree, (treeRecs t).flatten = t.code
  | .equality cs => by simp [treeRecs, RTree.code, flatten_forestRecs cs]
  | .crossing key p inv c => by simp [treeRecs, RTree.code, flatten_treeRecs c]
  | .readout _ _ _ _ => by simp [treeRecs, RTree.code]
  | .corner _ => by simp [treeRecs, RTree.code]

theorem flatten_forestRecs : ∀ cs : RForest, (forestRecs cs).flatten = cs.code
  | .nil => by simp [forestRecs, RForest.code]
  | .cons t rest => by simp [forestRecs, RForest.code, flatten_treeRecs t, flatten_forestRecs rest]
end

theorem parse_code (t : RTree) : (t.code.foldl parseStep ([], [])).2 = treeRecs t := by
  have h := parse_tree t [] []
  simp only [List.append_nil, List.foldl_nil, List.nil_append] at h
  rw [h]

/-! ## The first subtree of a forest -/

/-- The number of subtrees of a record: the further legs of an equality tensor, the child of a crossing. -/
def recKids (rc : List ℕ) : ℕ := if rc.headD 0 = 0 then rc.getD 1 0 else if rc.headD 0 = 1 then 1 else 0

/-- **One record read**, with the number of subtrees still to be read and the number of records read. -/
def firstStep (st : ℕ × ℕ) (rc : List ℕ) : ℕ × ℕ :=
  if st.1 = 0 then st else (st.1 - 1 + recKids rc, st.2 + 1)

theorem first_done : ∀ (l : List (List ℕ)) (c : ℕ), l.foldl firstStep (0, c) = (0, c)
  | [], _ => rfl
  | _ :: l, c => by rw [List.foldl_cons]; simp only [firstStep, ite_true]; exact first_done l c

mutual
/-- **The records of a subtree are read** with one subtree fewer still to be read. -/
theorem first_tree : ∀ (t : RTree) (n c : ℕ) (rest : List (List ℕ)),
    (treeRecs t ++ rest).foldl firstStep (n + 1, c) = rest.foldl firstStep (n, c + (treeRecs t).length)
  | .equality cs, n, c, rest => by
      rw [treeRecs, List.cons_append, List.foldl_cons]
      have h : firstStep (n + 1, c) [0, cs.length] = (n + cs.length, c + 1) := by
        simp [firstStep, recKids]
      rw [h, first_forest cs n (c + 1) rest]
      simp only [List.length_cons]; congr 2; omega
  | .crossing key p inv ch, n, c, rest => by
      rw [treeRecs, List.cons_append, List.foldl_cons]
      have h : firstStep (n + 1, c) [1, key, p, inv.toNat] = (n + 1, c + 1) := by
        simp [firstStep, recKids]
      rw [h, first_tree ch n (c + 1) rest]
      simp only [List.length_cons]; congr 2; omega
  | .readout key k p d, n, c, rest => by
      simp [treeRecs, firstStep, recKids]
  | .corner x, n, c, rest => by
      simp [treeRecs, firstStep, recKids]

theorem first_forest : ∀ (cs : RForest) (n c : ℕ) (rest : List (List ℕ)),
    (forestRecs cs ++ rest).foldl firstStep (n + cs.length, c) = rest.foldl firstStep (n, c + (forestRecs cs).length)
  | .nil, n, c, rest => by simp [forestRecs, RForest.length]
  | .cons t more, n, c, rest => by
      rw [forestRecs, List.append_assoc, RForest.length]
      have e : n + (more.length + 1) = (n + more.length) + 1 := by omega
      rw [e, first_tree t (n + more.length) c, first_forest more n]
      simp only [List.length_append]; congr 2; omega
end

/-- The number of records of the first subtree of a list of records. -/
def firstRecCount (recs : List (List ℕ)) : ℕ := (recs.foldl firstStep (1, 0)).2

theorem firstCount_tree (t : RTree) (rest : List (List ℕ)) : firstRecCount (treeRecs t ++ rest) = (treeRecs t).length := by
  unfold firstRecCount
  rw [first_tree t 0 0 rest, first_done]
  simp

/-! ## The subtrees, as trees -/

/-- **The first subtree** of an equality tensor; a corner leaf otherwise. -/
def eqFirst : RTree → RTree
  | .equality (.cons t _) => t
  | _ => .corner 0

/-- **The equality tensor of the further subtrees** after the first; a corner leaf otherwise. -/
def eqRest : RTree → RTree
  | .equality (.cons _ more) => .equality more
  | _ => .corner 0

/-- **The child of a crossing**; a corner leaf otherwise. -/
def crossChild : RTree → RTree
  | .crossing _ _ _ c => c
  | _ => .corner 0

/-- The records after the first of a tree, its code read into records. -/
def tailRecs (t : RTree) : List (List ℕ) := ((t.code.foldl parseStep ([], [])).2).drop 1

/-- The code of the first subtree, read from the records. -/
def eqFirstCode (t : RTree) : List ℕ :=
  if t.code.headD 4 = 0 ∧ 1 ≤ t.code.getD 1 0 then ((tailRecs t).take (firstRecCount (tailRecs t))).flatten else [3, 0]

/-- The code of the equality tensor of the further subtrees, read from the records. -/
def eqRestCode (t : RTree) : List ℕ :=
  if t.code.headD 4 = 0 ∧ 1 ≤ t.code.getD 1 0 then
    0 :: (t.code.getD 1 0 - 1) :: ((tailRecs t).drop (firstRecCount (tailRecs t))).flatten
  else [3, 0]

/-- The code of the child of a crossing. -/
def crossChildCode (t : RTree) : List ℕ := if t.code.headD 4 = 1 then t.code.drop 4 else [3, 0]

theorem tailRecs_eq (cs : RForest) : tailRecs (.equality cs) = forestRecs cs := by
  unfold tailRecs
  rw [parse_code]
  simp [treeRecs]

theorem eqFirstCode_eq (t : RTree) : eqFirstCode t = (eqFirst t).code := by
  unfold eqFirstCode
  rcases t with cs | ⟨key, p, inv, c⟩ | ⟨key, k, p, d⟩ | x
  · rcases cs with _ | ⟨t, more⟩
    · simp [RTree.code, RForest.length, eqFirst]
    · have h1 : (RTree.equality (.cons t more)).code.headD 4 = 0 ∧
          1 ≤ (RTree.equality (.cons t more)).code.getD 1 0 := by simp [RTree.code, RForest.length]
      rw [if_pos h1, tailRecs_eq, forestRecs, firstCount_tree, List.take_left, flatten_treeRecs]
      rfl
  · simp [RTree.code, eqFirst]
  · simp [RTree.code, eqFirst]
  · simp [RTree.code, eqFirst]

theorem eqRestCode_eq (t : RTree) : eqRestCode t = (eqRest t).code := by
  unfold eqRestCode
  rcases t with cs | ⟨key, p, inv, c⟩ | ⟨key, k, p, d⟩ | x
  · rcases cs with _ | ⟨t, more⟩
    · simp [RTree.code, RForest.length, eqRest]
    · have h1 : (RTree.equality (.cons t more)).code.headD 4 = 0 ∧
          1 ≤ (RTree.equality (.cons t more)).code.getD 1 0 := by simp [RTree.code, RForest.length]
      rw [if_pos h1, tailRecs_eq, forestRecs, firstCount_tree, List.drop_left, flatten_forestRecs]
      simp [RTree.code, RForest.length, eqRest]
  · simp [RTree.code, eqRest]
  · simp [RTree.code, eqRest]
  · simp [RTree.code, eqRest]

theorem crossChildCode_eq (t : RTree) : crossChildCode t = (crossChild t).code := by
  unfold crossChildCode
  rcases t with cs | ⟨key, p, inv, c⟩ | ⟨key, k, p, d⟩ | x
  · simp [RTree.code, crossChild]
  · simp [RTree.code, crossChild]
  · simp [RTree.code, crossChild]
  · simp [RTree.code, crossChild]

/-! ## The programs of the subtrees -/

theorem nb_size_zero : NB.size 0 = 0 := by
  simp only [NB, natBitEncoding_size_eq_natSize, Nat.size_zero]

theorem geomNatSize_add_le (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ Nat.size a ≤ 2 ^ (Nat.size a + Nat.size b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ Nat.size b ≤ 2 ^ (Nat.size a + Nat.size b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

theorem nb_size_getD_le : ∀ (l : List ℕ) (j : ℕ), NB.size (l.getD j 0) ≤ LNB.size l
  | [], j => by simp only [List.getD_nil, nb_size_zero]; omega
  | x :: l, 0 => by
      have := listBitEncoding_size_cons' natBitEncoding x l
      show natBitEncoding.size x ≤ (listBitEncoding natBitEncoding).size (x :: l)
      omega
  | x :: l, j + 1 => by
      have := listBitEncoding_size_cons' natBitEncoding x l
      have ih := nb_size_getD_le l j
      show natBitEncoding.size (l.getD j 0) ≤ (listBitEncoding natBitEncoding).size (x :: l)
      change natBitEncoding.size (l.getD j 0) ≤ (listBitEncoding natBitEncoding).size l at ih
      omega

theorem recKids_size (rc : List ℕ) : NB.size (recKids rc) ≤ LNB.size rc + 1 := by
  unfold recKids
  split_ifs
  · have := nb_size_getD_le rc 1; omega
  · have : NB.size 1 = 1 := by simp only [NB, natBitEncoding_size_eq_natSize]; decide
    omega
  · rw [nb_size_zero]; omega

theorem firstStep_size (st : ℕ × ℕ) (rc : List ℕ) :
    (prodBitEncoding NB NB).size (firstStep st rc) ≤ (prodBitEncoding NB NB).size st + 2 * LNB.size rc + 6 := by
  obtain ⟨n, c⟩ := st
  unfold firstStep
  split_ifs
  · omega
  · simp only [prodBitEncoding_size]
    have h1 : NB.size (n - 1 + recKids rc) ≤ NB.size n + NB.size (recKids rc) + 1 := by
      simp only [NB, natBitEncoding_size_eq_natSize]
      calc Nat.size (n - 1 + recKids rc) ≤ Nat.size (n + recKids rc) := Nat.size_le_size (by omega)
        _ ≤ Nat.size n + Nat.size (recKids rc) + 1 := geomNatSize_add_le n (recKids rc)
    have h2 := natBitEncoding_size_succ_le c
    have h3 := recKids_size rc
    change natBitEncoding.size (c + 1) ≤ _ at h2
    change 2 * NB.size (n - 1 + recKids rc) + 1 + NB.size (c + 1) ≤ 2 * NB.size n + 1 + NB.size c + 2 * LNB.size rc + 6
    change natBitEncoding.size (c + 1) ≤ natBitEncoding.size c + 1 at h2
    change NB.size (c + 1) ≤ NB.size c + 1 at h2
    omega

/-- One record read, as a program. -/
def firstStepP : Program ((ℕ × ℕ) × List ℕ) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB NB) LNB)
    (prodBitEncoding NB NB) :=
  let n := (projectFirst NB NB).comp (projectFirst (prodBitEncoding NB NB) LNB)
  let c := (projectSecond NB NB).comp (projectFirst (prodBitEncoding NB NB) LNB)
  let rc := projectSecond (prodBitEncoding NB NB) LNB
  let tag := getDP (natProgram 0) rc 0
  let kids := ifProgram (isNatProgram tag 0) (getDP (natProgram 1) rc 0)
    (ifProgram (isNatProgram tag 1) (natProgram 1) (natProgram 0))
  ifProgram (isNatProgram n 0) (projectFirst (prodBitEncoding NB NB) LNB)
    ((addP (subP n (natProgram 1)) kids).fanout (addP c (natProgram 1)))

theorem firstStepP_run (st : ℕ × ℕ) (rc : List ℕ) : firstStepP.run (st, rc) = firstStep st rc := by
  obtain ⟨n, c⟩ := st
  simp only [firstStepP, firstStep, recKids, ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, addP_run, subP_run, getDP_run, natProgram_run, beq_iff_eq,
    decide_eq_true_eq]
  rcases rc with _ | ⟨x, rc⟩ <;> by_cases h : n = 0 <;> simp [List.headD, h] <;> split_ifs <;> simp_all

/-- The number of records of the first subtree, as a program. -/
def firstCountP {I : Type} {eI : BitEncoding I} (recs : Program I (List (List ℕ)) eI (listBitEncoding LNB)) :
    Program I ℕ eI NB :=
  (projectSecond NB NB).comp ((linFold (prodBitEncoding NB NB) LNB firstStepP 2 6 (fun st rc => by
    rw [firstStepP_run]; exact firstStep_size st rc)).comp ((constant eI (prodBitEncoding NB NB) (1, 0)).fanout recs))

theorem firstCountP_run {I : Type} {eI : BitEncoding I} (recs : Program I (List (List ℕ)) eI (listBitEncoding LNB))
    (x : I) : (firstCountP recs).run x = firstRecCount (recs.run x) := by
  have hrun : (fun s r => firstStepP.run (s, r)) = firstStep := by funext s r; exact firstStepP_run s r
  simp only [firstCountP, Program.comp_run, Program.fanout_run, constant_run, linFold_run, projectSecond_run,
    firstRecCount, hrun]

variable {I : Type} {eI : BitEncoding I} (T : Program I RTree eI rtreeBits)

/-- The records after the first of a tree, as a program. -/
def tailRecsP : Program I (List (List ℕ)) eI (listBitEncoding LNB) :=
  dropP (natProgram 1) ((projectSecond LNB (listBitEncoding LNB)).comp (parseFoldP.comp
    ((constant eI PStB ([], [])).fanout (rtreeCodeP T))))

theorem tailRecsP_run (x : I) : (tailRecsP T).run x = tailRecs (T.run x) := by
  simp [tailRecsP, tailRecs, constant_run, natProgram_run]

/-- The test of an equality tensor with a subtree. -/
def eqConsP : Program I Bool eI BB :=
  andBP (isNatProgram (getDP (natProgram 0) (rtreeCodeP T) 4) 0)
    (leP (natProgram 1) (getDP (natProgram 1) (rtreeCodeP T) 0))

theorem eqConsP_run (x : I) : (eqConsP T).run x = decide ((T.run x).code.headD 4 = 0 ∧ 1 ≤ (T.run x).code.getD 1 0) := by
  simp only [eqConsP, andBP_run, isNatProgram_run, leP_run, getDP_run, rtreeCodeP_run, natProgram_run, beq_iff_eq,
    List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_eq_getElem?]
  by_cases h1 : ((T.run x).code[0]?.getD 4 = 0) <;> by_cases h2 : 1 ≤ (T.run x).code[1]?.getD 0 <;> simp [h1, h2]

/-- **The first subtree of an equality tensor**, as a program. -/
def eqFirstP : Program I RTree eI rtreeBits :=
  rtreeP (ifProgram (eqConsP T)
      (flatMapWithProgram (takeP (firstCountP (tailRecsP T)) (tailRecsP T)) (entProgram LNB))
      (constant eI LNB [3, 0]))
    (fun x => eqFirst (T.run x)) (fun x => by
      rw [← eqFirstCode_eq]
      simp only [ifProgram_run, eqConsP_run, flatMapWithProgram_run, takeP_run, firstCountP_run, tailRecsP_run,
        entProgram_run, constant_run, eqFirstCode, decide_eq_true_eq, List.flatMap_id'])

@[simp] theorem eqFirstP_run (x : I) : (eqFirstP T).run x = eqFirst (T.run x) := rfl

/-- **The equality tensor of the further subtrees**, as a program. -/
def eqRestP : Program I RTree eI rtreeBits :=
  rtreeP (ifProgram (eqConsP T)
      (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (natProgram 0) (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (subP (getDP (natProgram 1) (rtreeCodeP T) 0) (natProgram 1))
        (flatMapWithProgram (dropP (firstCountP (tailRecsP T)) (tailRecsP T)) (entProgram LNB))))
      (constant eI LNB [3, 0]))
    (fun x => eqRest (T.run x)) (fun x => by
      rw [← eqRestCode_eq]
      simp only [ifProgram_run, eqConsP_run, flatMapWithProgram_run, dropP_run, firstCountP_run, tailRecsP_run,
        entProgram_run, constant_run, eqRestCode, decide_eq_true_eq, List.flatMap_id', SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, subP_run,
        getDP_run, rtreeCodeP_run, natProgram_run])

@[simp] theorem eqRestP_run (x : I) : (eqRestP T).run x = eqRest (T.run x) := rfl

/-- **The child of a crossing**, as a program. -/
def crossChildP : Program I RTree eI rtreeBits :=
  rtreeP (ifProgram (isNatProgram (getDP (natProgram 0) (rtreeCodeP T) 4) 1)
      (dropP (natProgram 4) (rtreeCodeP T)) (constant eI LNB [3, 0]))
    (fun x => crossChild (T.run x)) (fun x => by
      rw [← crossChildCode_eq]
      simp only [ifProgram_run, isNatProgram_run, getDP_run, rtreeCodeP_run, natProgram_run, dropP_run,
        constant_run, crossChildCode, beq_iff_eq, decide_eq_true_eq, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD,
        List.head?_eq_getElem?])

@[simp] theorem crossChildP_run (x : I) : (crossChildP T).run x = crossChild (T.run x) := rfl

/-! ## The length of the string of the dual items of a tree -/

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- The length of the word of the node of an item of a tree. -/
def nodeLenOf (ws : WordProgram) : Item → ℕ
  | .node p _ => (wordLens (Cat.plusProgram ws)).getD (Cat.flatAddr ws p) 0
  | .wire _ => 0

/-- The length of the words of the nodes of an event. -/
def evLen (ws : WordProgram) : Ev → ℕ
  | .rd _ p _ => (wordLens (Cat.plusProgram ws)).getD (Cat.flatAddr ws p) 0
  | .xpre p _ => (wordLens (Cat.plusProgram ws)).getD (Cat.flatAddr ws p) 0
  | .xpost p _ => (wordLens (Cat.plusProgram ws)).getD (Cat.flatAddr ws p) 0
  | _ => 0

theorem dualItemsLen_some (ws : WordProgram) : ∀ (l : List Item), (∀ it ∈ l, ∃ p b, it = .node p b) →
    dualItemsLen Cat ws (some l) = (l.map (nodeLenOf Cat ws)).sum
  | [], _ => by simp [dualItemsLen, dualItems, PlusCatalogue.pws, PlusCatalogue.ports]
  | it :: l, hl => by
      have ih := dualItemsLen_some ws l (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      obtain ⟨p, b, rfl⟩ := hl _ List.mem_cons_self
      simp only [dualItemsLen, Option.map_some, Option.getD_some] at ih ⊢
      have e : dualItems (Item.node p b :: l) = dualItems l ++ [Item.node p (!b)] := by
        simp [dualItems, Item.dual]
      rw [e]
      simp only [PlusCatalogue.pws, PlusCatalogue.ports, List.flatMap_append, List.length_append] at ih ⊢
      rw [ih]
      simp [PlusCatalogue.itemPorts, nodeLenOf, length_portWordAt_lens, Nat.add_comm]

theorem evItems_nodes (e : Ev) : ∀ it ∈ evItems e, ∃ p b, it = .node p b := by
  intro it hit
  cases e <;> simp only [evItems, List.mem_singleton, List.not_mem_nil] at hit
  all_goals first | exact absurd hit id | (split at hit <;> exact ⟨_, _, hit⟩) | exact ⟨_, _, hit⟩

theorem sum_evItems (ws : WordProgram) (e : Ev) : ((evItems e).map (nodeLenOf Cat ws)).sum = evLen Cat ws e := by
  cases e <;> simp only [evItems, evLen, List.map_nil, List.sum_nil] <;> (try split) <;> simp [nodeLenOf]

/-- **The length of the string of the dual items of a tree**, from its events. -/
theorem dualItemsLen_evs (ws : WordProgram) (t : RTree) :
    dualItemsLen Cat ws t.items =
      if (treeEvs t).any Ev.isCorner then 0 else ((treeEvs t).map (evLen Cat ws)).sum := by
  rw [items_eq_evs, itemsOfEvs]
  split
  · rfl
  · rw [dualItemsLen_some Cat ws _ (fun it hit => by
        obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hit
        exact evItems_nodes e it he)]
    clear *-
    induction treeEvs t with
    | nil => rfl
    | cons e es ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, sum_evItems]; rfl

variable (CP : Cat.Programs) (ws : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)

/-- The fields of an event with the input. -/
abbrev evFieldsE : Program (Ev × I) (ℕ × List CToken × ℕ × ℕ × ℕ) (prodBitEncoding evBits eI) evFieldsBits :=
  (injOutP evFieldsBits Ev.fields Ev.fields_injective).comp (entProgram evBits)

theorem evFieldsE_run (e : Ev) (x : I) : (evFieldsE (I := I) (eI := eI)).run (e, x) = e.fields := rfl

/-- The length of the words of the nodes of an event, as a program. -/
def evLenP : Program (Ev × I) ℕ (prodBitEncoding evBits eI) NB :=
  let f := evFieldsE (I := I) (eI := eI)
  let tag := (projectFirst NB _).comp f
  let a := (projectFirst NB _).comp ((projectSecond TB _).comp ((projectSecond NB _).comp f))
  let b := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond TB _).comp ((projectSecond NB _).comp f)))
  let len := fun (q : Program (Ev × I) ℕ (prodBitEncoding evBits eI) NB) =>
    getDP (flatAddrP CP (inProgram ws) q) (inProgram lens) 0
  ifProgram (isNatProgram tag 2) (len b)
    (ifProgram (orBP (isNatProgram tag 3) (isNatProgram tag 4)) (len a) (natProgram 0))

theorem evLenP_run (e : Ev) (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) :
    (evLenP Cat CP ws lens).run (e, x) = evLen Cat (ws.run x) e := by
  cases e <;> simp [evLenP, evLen, evFieldsE_run, Program.comp_run, ifProgram_run, Ev.fields, hl, natProgram_run]

/-- The test of a corner leaf event, as a program. -/
def evCornerP : Program (Ev × I) Bool (prodBitEncoding evBits eI) BB :=
  isNatProgram ((projectFirst NB _).comp (evFieldsE (I := I) (eI := eI))) 6

theorem evCornerP_run (e : Ev) (x : I) : (evCornerP (I := I) (eI := eI)).run (e, x) = e.isCorner := by
  cases e <;> simp [evCornerP, evFieldsE_run, Program.comp_run, Ev.fields, Ev.isCorner]

/-- **The length of the string of the dual items of a tree**, as a program. -/
def treeDilP : Program I ℕ eI NB :=
  ifProgram (isNatProgram (lengthProgram (filterWithProgram (treeEvsP T) evCornerP)) 0)
    (sumP (mapWithProgram (treeEvsP T) (evLenP Cat CP ws lens))) (natProgram 0)

theorem treeDilP_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) :
    (treeDilP T Cat CP ws lens).run x = dualItemsLen Cat (ws.run x) (T.run x).items := by
  rw [dualItemsLen_evs]
  simp only [treeDilP, ifProgram_run, isNatProgram_run, lengthProgram_run, filterWithProgram_run, treeEvsP_run,
    evCornerP_run, sumP_run, mapWithProgram_run, natProgram_run, beq_iff_eq, List.length_eq_zero_iff,
    List.filter_eq_nil_iff]
  have : (∀ a ∈ treeEvs (T.run x), ¬ a.isCorner = true) ↔ ¬ (treeEvs (T.run x)).any Ev.isCorner = true := by
    simp
  simp only [decide_eq_true_eq]
  by_cases h : (treeEvs (T.run x)).any Ev.isCorner = true
  · rw [if_neg (fun h' => (this.mp h') h), if_pos h]
  · rw [if_pos (this.mpr h), if_neg h]
    congr 1
    apply List.map_congr_left
    intro e _
    exact evLenP_run Cat CP ws lens e x hl

end SymPlGH.Paper.Section14Composite
