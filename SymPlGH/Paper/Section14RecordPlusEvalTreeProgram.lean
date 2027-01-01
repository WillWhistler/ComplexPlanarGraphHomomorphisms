module

public import SymPlGH.Paper.Section14RecordPlusEvalWords
public import SymPlGH.Paper.Section14RecordPlusEvalTreeProgramMachine
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLocal

/-!
# The tree of the strand of a detached tree as a program (Section 14.10; Lemma 14.23)

The tree of the strand of a detached tree with its strings by reference (`PlusCatalogue.detachedP`) reads a crossing
by the string of a node `p` at the port of the flattened node of `p`, and a listed readout with its absorbed crossings
as the chain of their strips around the readout. The absorbed crossings are read along the program for at most as many
steps as the program has nodes (`absorbedNodes`). Its ports are nodes of the expanded program
(`PlusCatalogue.detachedP_ports_lt`). Its nodes in reversed preorder are those printed by the reading of the records of
the tree (`PlusCatalogue.items_detachedP`), and so the tree is computed by a program on every input
(`PlusCatalogue.detachedPP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run revProgram revProgram_run
  lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  isNatProgram isNatProgram_run notP notP_run ltP ltP_run)

/-! ## The absorbed crossings of a readout -/

/-- **The nodes of the absorbed crossings of a readout**: from the node `p`, at most `d` steps of `readoutSplit`. -/
def absorbedNodes (ws : WordProgram) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | p, d + 1 =>
    match readoutSplit ws p with
    | some xz => xz.1 :: absorbedNodes ws xz.2 d
    | none => []

/-- The state of the reading of the absorbed crossings: whether it goes on, the node, and the nodes read. -/
abbrev AbsSt := Bool × ℕ × List ℕ

/-- The encoding of the state of the reading of the absorbed crossings. -/
abbrev AbsB : BitEncoding AbsSt := prodBitEncoding BB (prodBitEncoding NB LNB)

/-- **One step of the reading of the absorbed crossings**, on a copy of the program. -/
def absorbedStep (st : AbsSt) (w : WordProgram) : AbsSt :=
  if st.1 then
    match readoutSplit w st.2.1 with
    | some xz => (true, xz.2, st.2.2 ++ [xz.1])
    | none => (false, st.2.1, st.2.2)
  else st

theorem foldl_absorbStep_stopped (p : ℕ) (acc : List ℕ) :
    ∀ l : List WordProgram, l.foldl absorbedStep (false, p, acc) = (false, p, acc)
  | [] => rfl
  | w :: l => by
      rw [List.foldl_cons]
      exact foldl_absorbStep_stopped p acc l

theorem foldl_absorbStep (w : WordProgram) : ∀ (m p : ℕ) (acc : List ℕ),
    ((List.replicate m w).foldl absorbedStep (true, p, acc)).2.2 = acc ++ absorbedNodes w p m
  | 0, p, acc => by simp [absorbedNodes]
  | m + 1, p, acc => by
      rw [List.replicate_succ, List.foldl_cons, absorbedNodes]
      cases h : readoutSplit w p with
      | none =>
          have : absorbedStep (true, p, acc) w = (false, p, acc) := by simp [absorbedStep, h]
          rw [this, foldl_absorbStep_stopped]
          simp
      | some xz =>
          have : absorbedStep (true, p, acc) w = (true, xz.2, acc ++ [xz.1]) := by simp [absorbedStep, h]
          rw [this, foldl_absorbStep w m xz.2]
          simp

theorem absorbedStep_size (st : AbsSt) (w : WordProgram) :
    AbsB.size (absorbedStep st w) ≤ AbsB.size st + 8 * programBits.size w + 8 * wordNodeBits.size .empty + 8 := by
  obtain ⟨b, p, xs⟩ := st
  cases b with
  | false =>
      simp only [absorbedStep, Bool.false_eq_true, ↓reduceIte]
      omega
  | true =>
      simp only [absorbedStep, ↓reduceIte]
      rw [readoutSplit_eq]
      split_ifs with h
      · have e1 := lsize_getD_elem_le wordNodeBits w p .empty
        have e2 := lsize_getD_elem_le wordNodeBits w
          (SymPlGH.Record.Direct.wordNodeCode (w.getD p .empty)).2.1 .empty
        rw [wordNodeBits_size] at e1 e2
        simp only [prodBitEncoding_size, lsize_snoc]
        simp only [sz_NB, sz_LNB, sz_prog] at *
        omega
      · simp only [prodBitEncoding_size, bool_size']
        omega

/-- **One step of the reading of the absorbed crossings**, as a program. -/
def absorbedStepP : Program (AbsSt × WordProgram) AbsSt (prodBitEncoding AbsB programBits) AbsB :=
  let I := prodBitEncoding AbsB programBits
  let live : Program (AbsSt × WordProgram) Bool I BB := (projectFirst BB _).comp (projectFirst AbsB programBits)
  let pp : Program (AbsSt × WordProgram) ℕ I NB :=
    (projectFirst NB LNB).comp ((projectSecond BB _).comp (projectFirst AbsB programBits))
  let xs : Program (AbsSt × WordProgram) (List ℕ) I LNB :=
    (projectSecond NB LNB).comp ((projectSecond BB _).comp (projectFirst AbsB programBits))
  let sp := splitRP (projectSecond AbsB programBits) pp
  let some_ : Program ((ℕ × ℕ) × (AbsSt × WordProgram)) AbsSt (prodBitEncoding (prodBitEncoding NB NB) I) AbsB :=
    (constant _ BB true).fanout (((projectSecond NB NB).comp (entProgram _)).fanout
      (appP (inProgram xs) (singleProgram ((projectFirst NB NB).comp (entProgram _)))))
  ifProgram live (optCase sp (0, 0) some_ ((constant I BB false).fanout (pp.fanout xs)))
    (projectFirst AbsB programBits)

@[simp] theorem absorbedStepP_run (st : AbsSt) (w : WordProgram) : absorbedStepP.run (st, w) = absorbedStep st w := by
  obtain ⟨b, p, xs⟩ := st
  cases b with
  | false => simp [absorbedStepP, absorbedStep, ifProgram_run]
  | true =>
      simp only [absorbedStepP, ifProgram_run, optCase_run, splitRP_run, Program.comp_run, projectFirst_run,
        projectSecond_run, ↓reduceIte, absorbedStep]
      cases readoutSplit w p <;> simp [constant_run]

section Absorbed

variable {I : Type} {eI : BitEncoding I}

/-- **The nodes of the absorbed crossings of a readout**, as a program: at most as many steps as the program has
nodes. -/
def absorbedP (ws : Program I WordProgram eI programBits) (p d : Program I ℕ eI NB) : Program I (List ℕ) eI LNB :=
  (projectSecond NB LNB).comp ((projectSecond BB _).comp
    ((linFold AbsB programBits absorbedStepP 8 (8 * wordNodeBits.size .empty + 8)
      (fun st w => by rw [absorbedStepP_run]; exact absorbedStep_size st w)).comp
      (((constant eI BB true).fanout (p.fanout (constant eI LNB []))).fanout
        (mapWithProgram ((framedPrefixRange wordNodeBits).comp (d.fanout ws)) (inProgram ws)))))

@[simp] theorem absorbedP_run (ws : Program I WordProgram eI programBits) (p d : Program I ℕ eI NB) (i : I) :
    (absorbedP ws p d).run i = absorbedNodes (ws.run i) (p.run i) (min (d.run i) (ws.run i).length) := by
  have hrun : (fun s y => absorbedStepP.run (s, y)) = absorbedStep := by funext s y; simp
  simp only [absorbedP, Program.comp_run, Program.fanout_run, constant_run, linFold_run, hrun, mapWithProgram_run,
    framedPrefixRange_run, inProgram_run, projectSecond_run]
  have hl : (List.map (fun _ => ws.run i) (List.range (min (d.run i) (ws.run i).length))) =
      List.replicate (min (d.run i) (ws.run i).length) (ws.run i) := by
    rw [List.map_const', List.length_range]
  rw [hl, foldl_absorbStep]
  simp

end Absorbed

/-! ## The tree with its strings by reference -/

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The port of the flattened node of a node of the program**, or the empty word off the program. -/
def PlusCatalogue.nodePort (p : ℕ) (b : Bool) : ℕ × Bool :=
  if p < ws.length then (Cat.flatAddr ws p, b) else (Cat.emptyAddr ws, false)

theorem PlusCatalogue.nodePort_lt (p : ℕ) (b : Bool) : (Cat.nodePort ws p b).1 < (Cat.plusProgram ws).length := by
  have h1 := Cat.le_length_plusProgram ws
  have h2 := Cat.n0_lt_n1' ws
  unfold PlusCatalogue.nodePort
  split_ifs with h
  · have := Cat.flatAddr_lt ws p h
    simp only [PlusCatalogue.n0] at h2
    omega
  · simp only [PlusCatalogue.emptyAddr]
    omega

/-- The chain of strips of the absorbed crossings around a listed readout. -/
def PlusCatalogue.readoutP (k p d : ℕ) : GPTree :=
  (absorbedNodes ws p (min d ws.length)).foldr (fun x acc => .strip (Cat.nodePort ws x true) acc) (.dec k)

mutual
/-- **The tree of the strand of a detached tree, with its strings by reference**: an equality tensor is the product
of its further legs in the opposite order, a crossing by the string of a node is the strip at the port of its
flattened node (dual to the passage), a listed readout is the chain of the strips of its absorbed crossings around it,
and a corner leaf is the empty product. -/
def PlusCatalogue.detachedP {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) : RTree → GPTree
  | .equality cs => PlusCatalogue.detachedPF Cat ws cs .unit
  | .crossing _ p inv c => .strip (Cat.nodePort ws p (!inv)) (PlusCatalogue.detachedP Cat ws c)
  | .readout _ k p d => Cat.readoutP ws k p d
  | .corner _ => .unit

/-- The trees of a forest, in the opposite order, in front of `acc`. -/
def PlusCatalogue.detachedPF {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) : RForest → GPTree → GPTree
  | .nil, acc => acc
  | .cons t rest, acc => PlusCatalogue.detachedPF Cat ws rest (.prod (PlusCatalogue.detachedP Cat ws t) acc)
end

theorem ports_foldr_strip (f : ℕ → ℕ × Bool) (k : ℕ) : ∀ xs : List ℕ,
    (xs.foldr (fun x acc => GPTree.strip (f x) acc) (.dec k)).ports = xs.map f
  | [] => rfl
  | x :: xs => by simp [GPTree.ports, ports_foldr_strip f k xs]

theorem items_foldr_strip (f : ℕ → ℕ × Bool) (k : ℕ) : ∀ xs : List ℕ,
    (xs.foldr (fun x acc => GPTree.strip (f x) acc) (.dec k)).items = xs.map (fun x => (2, f x)) ++ [(3, (k, false))]
  | [] => rfl
  | x :: xs => by simp [GPTree.items, items_foldr_strip f k xs]

mutual
/-- **The ports of the tree are nodes of the expanded program.** -/
theorem PlusCatalogue.detachedP_ports_lt {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) :
    ∀ (t : RTree), ∀ y ∈ (Cat.detachedP ws t).ports, y.1 < (Cat.plusProgram ws).length
  | .equality cs, y, hy => PlusCatalogue.detachedPF_ports_lt Cat ws cs .unit (by simp [GPTree.ports]) y hy
  | .crossing _ p inv c, y, hy => by
      simp only [PlusCatalogue.detachedP, GPTree.ports, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact Cat.nodePort_lt ws p (!inv)
      · exact PlusCatalogue.detachedP_ports_lt Cat ws c y hy
  | .readout _ k p d, y, hy => by
      simp only [PlusCatalogue.detachedP, PlusCatalogue.readoutP, ports_foldr_strip, List.mem_map] at hy
      obtain ⟨x, -, rfl⟩ := hy
      exact Cat.nodePort_lt ws x true
  | .corner _, y, hy => by simp [PlusCatalogue.detachedP, GPTree.ports] at hy

theorem PlusCatalogue.detachedPF_ports_lt {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) :
    ∀ (cs : RForest) (acc : GPTree),
    (∀ y ∈ acc.ports, y.1 < (Cat.plusProgram ws).length) →
    ∀ y ∈ (Cat.detachedPF ws cs acc).ports, y.1 < (Cat.plusProgram ws).length
  | .nil, acc, h, y, hy => h y hy
  | .cons t rest, acc, h, y, hy => by
      refine PlusCatalogue.detachedPF_ports_lt Cat ws rest _ ?_ y hy
      intro z hz
      simp only [GPTree.ports, List.mem_append] at hz
      rcases hz with hz | hz
      · exact PlusCatalogue.detachedP_ports_lt Cat ws t z hz
      · exact h z hz
end

/-! ## Its nodes in reversed preorder -/

/-- The node of the empty product. -/
abbrev gpUnit : ℕ × (ℕ × Bool) := (0, (0, false))
/-- The node of a product. -/
abbrev gpProd : ℕ × (ℕ × Bool) := (1, (0, false))

/-- The node printed at the end of a crossing. -/
def PlusCatalogue.gpCr (p : ℕ) (inv : Bool) : List (ℕ × (ℕ × Bool)) := [(2, Cat.nodePort ws p (!inv))]

/-- The nodes of a listed readout with its absorbed crossings, in reversed preorder. -/
def PlusCatalogue.gpRd (k p d : ℕ) : List (ℕ × (ℕ × Bool)) :=
  (3, (k, false)) :: ((absorbedNodes ws p (min d ws.length)).map fun x => (2, Cat.nodePort ws x true)).reverse

mutual
/-- **The nodes of the tree in reversed preorder** are those printed by the reading of its records. -/
theorem PlusCatalogue.items_detachedP {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) : ∀ t : RTree,
    (Cat.detachedP ws t).items.reverse = revItemsT gpUnit gpProd (Cat.gpCr ws) (Cat.gpRd ws) t
  | .equality cs => by
      rw [PlusCatalogue.detachedP, PlusCatalogue.items_detachedPF Cat ws cs .unit, revItemsT]
      rfl
  | .crossing _ p inv c => by
      rw [PlusCatalogue.detachedP, revItemsT, ← PlusCatalogue.items_detachedP Cat ws c]
      simp [GPTree.items, PlusCatalogue.gpCr]
  | .readout _ k p d => by
      rw [PlusCatalogue.detachedP, revItemsT, PlusCatalogue.readoutP, items_foldr_strip]
      simp [PlusCatalogue.gpRd]
  | .corner _ => by simp [PlusCatalogue.detachedP, revItemsT, GPTree.items]

theorem PlusCatalogue.items_detachedPF {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) :
    ∀ (cs : RForest) (acc : GPTree),
    (Cat.detachedPF ws cs acc).items.reverse =
      acc.items.reverse ++ revItemsF gpUnit gpProd (Cat.gpCr ws) (Cat.gpRd ws) cs
  | .nil, acc => by simp [PlusCatalogue.detachedPF, revItemsF]
  | .cons t rest, acc => by
      rw [PlusCatalogue.detachedPF, PlusCatalogue.items_detachedPF Cat ws rest, revItemsF, GPTree.items,
        ← PlusCatalogue.items_detachedP Cat ws t]
      simp
end

/-! ## The program -/

section Prog

variable {Cat} (CP : Cat.Programs)

/-- The encoding of a node of a tree with its strings by reference. -/
abbrev gpItemBits : BitEncoding (ℕ × (ℕ × Bool)) := prodBitEncoding NB (prodBitEncoding NB BB)

/-- The input of the program. -/
abbrev gpInBits : BitEncoding (Bool × (RTree × WordProgram)) := prodBitEncoding BB (prodBitEncoding rtreeBits programBits)

/-- **The port of the flattened node of a node**, as a program. -/
def nodePortP {J : Type} {eJ : BitEncoding J} (w : Program J WordProgram eJ programBits) (p : Program J ℕ eJ NB)
    (b : Program J Bool eJ BB) : Program J (ℕ × Bool) eJ (prodBitEncoding NB BB) :=
  ifProgram (ltP p (lengthProgram w)) ((flatAddrP CP w p).fanout b) ((emptyAddrP CP w).fanout (constant eJ BB false))

@[simp] theorem nodePortP_run {J : Type} {eJ : BitEncoding J} (w : Program J WordProgram eJ programBits)
    (p : Program J ℕ eJ NB) (b : Program J Bool eJ BB) (j : J) :
    (nodePortP CP w p b).run j = Cat.nodePort (w.run j) (p.run j) (b.run j) := by
  unfold nodePortP PlusCatalogue.nodePort
  by_cases h : p.run j < (w.run j).length <;> simp [ifProgram_run, h, constant_run]

/-- The program of the input. -/
abbrev gpWs : Program (Bool × (RTree × WordProgram)) WordProgram gpInBits programBits :=
  (projectSecond rtreeBits programBits).comp (projectSecond BB _)
/-- The tree of the input. -/
abbrev gpT : Program (Bool × (RTree × WordProgram)) RTree gpInBits rtreeBits :=
  (projectFirst rtreeBits programBits).comp (projectSecond BB _)

/-- The input of the body of the map over the records. -/
abbrev gpRecIn : BitEncoding (List ℕ × (Bool × (RTree × WordProgram))) := prodBitEncoding LNB gpInBits

/-- A field of a record. -/
abbrev gpFld (k : ℕ) : Program (List ℕ × (Bool × (RTree × WordProgram))) ℕ gpRecIn NB := getDP (natProgram k) (entProgram LNB) 0

/-- The program in the body of the map over the records. -/
abbrev gpRecWs : Program (List ℕ × (Bool × (RTree × WordProgram))) WordProgram gpRecIn programBits := inProgram gpWs

/-- **The nodes a record prints**, as a program. -/
def gpRecItemsP : Program (List ℕ × (Bool × (RTree × WordProgram))) (List (ℕ × (ℕ × Bool))) gpRecIn
    (listBitEncoding gpItemBits) :=
  let crP := singleProgram ((natProgram 2).fanout (nodePortP CP gpRecWs (gpFld 2) (notP (isNatProgram (gpFld 3) 1))))
  let body : Program (ℕ × (List ℕ × (Bool × (RTree × WordProgram)))) (ℕ × (ℕ × Bool))
      (prodBitEncoding NB gpRecIn) gpItemBits :=
    (natProgram 2).fanout (nodePortP CP (inProgram gpRecWs) (entProgram NB) (constant _ BB true))
  let rdP := SymPlGH.Evaluation.Odd.Record.EvenProg.consP ((natProgram 3).fanout ((gpFld 2).fanout (constant _ BB false)))
    (revProgram (mapWithProgram (absorbedP gpRecWs (gpFld 3) (gpFld 4)) body))
  ifProgram (isNatProgram (gpFld 0) 1) crP (ifProgram (isNatProgram (gpFld 0) 2) rdP (constant _ (listBitEncoding gpItemBits) []))

theorem beq_one_eq (n : ℕ) : (n == 1) = decide (n = 1) := by
  by_cases h : n = 1 <;> simp [h]

@[simp] theorem gpRecItemsP_run (r : List ℕ) (x : Bool × (RTree × WordProgram)) :
    (gpRecItemsP CP).run (r, x) = recItems (Cat.gpCr x.2.2) (Cat.gpRd x.2.2) r := by
  unfold gpRecItemsP recItems
  simp [ifProgram_run, natProgram_run, constant_run, PlusCatalogue.gpRd, PlusCatalogue.gpCr, beq_one_eq, Function.comp_def]

/-- The records of the tree of the input. -/
def gpRecsP : Program (Bool × (RTree × WordProgram)) (List (List ℕ)) gpInBits (listBitEncoding LNB) :=
  (projectSecond LNB (listBitEncoding LNB)).comp (parseFoldP.comp
    ((constant gpInBits PStB ([], [])).fanout (rtreeCodeP gpT)))

theorem gpRecsP_run (x : Bool × (RTree × WordProgram)) : gpRecsP.run x = treeRecs x.2.1 := by
  have h := parse_tree x.2.1 [] []
  simp only [List.append_nil, List.foldl_nil, List.nil_append] at h
  simp [gpRecsP, constant_run, h]

/-- **The nodes of the tree of the input in preorder**, as a program. -/
def gpItemsP : Program (Bool × (RTree × WordProgram)) (List (ℕ × (ℕ × Bool))) gpInBits
    (listBitEncoding gpItemBits) :=
  revProgram ((projectSecond (IStkB gpItemBits) (ItB gpItemBits)).comp ((itemFoldP gpItemBits gpUnit gpProd).comp
    ((constant gpInBits (IStateB gpItemBits) ([], [])).fanout
      (mapWithProgram gpRecsP ((entProgram LNB).fanout (gpRecItemsP CP))))))

theorem gpItemsP_run (x : Bool × (RTree × WordProgram)) :
    (gpItemsP CP).run x = (Cat.detachedP x.2.2 x.2.1).items := by
  have hm : (gpRecsP.run x).map (fun a => (a, (gpRecItemsP CP).run (a, x))) =
      (treeRecs x.2.1).map (itemEnt (Cat.gpCr x.2.2) (Cat.gpRd x.2.2)) := by
    rw [gpRecsP_run]
    apply List.map_congr_left
    intro r _
    simp [itemEnt]
  simp only [gpItemsP, revProgram_run, Program.comp_run, Program.fanout_run, constant_run, mapWithProgram_run, itemFoldP_run, entProgram_run,
    projectSecond_run]
  rw [hm, itemFold_treeRecs, ← Cat.items_detachedP x.2.2 x.2.1, List.reverse_reverse]

end Prog

/-- **The tree of the strand of a detached tree, with its strings by reference**, as a program. -/
def PlusCatalogue.detachedPP (CP : Cat.Programs) : Program (Bool × (RTree × WordProgram)) GPTree gpInBits gptreeBits :=
  castP gptreeBits (gpItemsP CP) (fun x => Cat.detachedP x.2.2 x.2.1) fun x => by
    rw [gpItemsP_run]
    rfl

/-- **The program computes the tree on every input.** -/
theorem PlusCatalogue.detachedPP_run (CP : Cat.Programs) (s : Bool) (t : RTree) (ws : WordProgram) :
    (Cat.detachedPP CP).run (s, (t, ws)) = Cat.detachedP ws t := rfl

end SymPlGH.Paper.Section14Record
