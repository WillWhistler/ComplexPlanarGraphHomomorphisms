module

public import SymPlGH.Even.Direct.Core.CoreNesting
public import SymPlGH.Even.Direct.IslandWords
public import SymPlGH.Even.Direct.Compile.CompileProgramNodeRun

/-!
# The writer of the concatenated words of crossings, as a program

Lemma 14.23 (a writer adds word nodes only by `Cat` and `Dual`).
The nodes that write the concatenated word of the crossings `ξ` after `n` nodes (`crossNodes`) are, in closed form,
the dual nodes of the dual crossings in order, the empty node, and one node joining each crossing to the word of the
later crossings, the last crossing first (`crossClosed`, `crossNodes_eq_closed`); there are `d + 1 + |ξ|` of them for
`d` dual crossings. So the words of a list of crossing lists written one after another (`crossNodesSeq`) are the
written words of each list after the earlier ones (`crossNodesSeq_eq`), at the addresses `crossSeqAddress_eq`. The
programs compute them by maps over the crossings, without folds (`crossProgram_run`, `crossSeqProgram_run`, `crossSeqAddrProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run CodeB tableAddr tableAddrProgram tableAddrProgram_run
  tableB RB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run subP subP_run ltP ltP_run)

/-! ## Word nodes -/

section Nodes

variable {I : Type} {eI : BitEncoding I}

/-- A word node from its code. -/
def nodeOfCodeProgram (code : Program I (ℕ × ℕ × ℕ) eI CodeB) (node : I → WordNode ℕ ℕ)
    (h : ∀ i, code.run i = wordNodeCode (node i)) : Program I (WordNode ℕ ℕ) eI wordNodeBits :=
  Program.ofEncodedWord wordNodeBits ((encodeAsBits CodeB).comp code) node fun i => by
    simp only [Program.comp_run, encodeAsBits_run, h]
    rfl

/-- The node concatenating the words at two addresses. -/
def catNodeP (x y : Program I ℕ eI NB) : Program I (WordNode ℕ ℕ) eI wordNodeBits :=
  nodeOfCodeProgram ((constant _ NB 3).fanout (x.fanout y)) (fun i => .cat (x.run i) (y.run i)) fun i => by
    simp [wordNodeCode]

/-- Running the program `catNodeP x y` on `i` returns `.cat (x.run i) (y.run i)`. -/
@[simp] theorem catNodeP_run (x y : Program I ℕ eI NB) (i : I) : (catNodeP x y).run i = .cat (x.run i) (y.run i) :=
  rfl

/-- The node of the dual word of the word at an address. -/
def dualNodeP (x : Program I ℕ eI NB) : Program I (WordNode ℕ ℕ) eI wordNodeBits :=
  nodeOfCodeProgram ((constant _ NB 4).fanout (x.fanout (constant _ NB 0))) (fun i => .dual (x.run i)) fun i => by
    simp [wordNodeCode]

/-- Running the program `dualNodeP x` on `i` returns `.dual (x.run i)`. -/
@[simp] theorem dualNodeP_run (x : Program I ℕ eI NB) (i : I) : (dualNodeP x).run i = .dual (x.run i) := rfl

/-- The node of a letter in an orientation. -/
def letterNodeP (x : Program I ℕ eI NB) (o : Bool) : Program I (WordNode ℕ ℕ) eI wordNodeBits :=
  nodeOfCodeProgram ((constant _ NB (if o then 2 else 1)).fanout (x.fanout (constant _ NB 0))) (fun i => .letter (x.run i) o)
    fun i => by cases o <;> simp [wordNodeCode]

/-- Running the program `letterNodeP x o` on `i` returns `.letter (x.run i) o`. -/
@[simp] theorem letterNodeP_run (x : Program I ℕ eI NB) (o : Bool) (i : I) :
    (letterNodeP x o).run i = .letter (x.run i) o := rfl

end Nodes

/-! ## The closed form of the written nodes -/

/-- The number of dual crossings among the first `i` crossings. -/
def dualsBefore (ξ : List (ℕ × Bool)) (i : ℕ) : ℕ := ((ξ.take i).filter fun x => x.2).length

/-- The number of dual crossings. -/
def dualCount (ξ : List (ℕ × Bool)) : ℕ := (ξ.filter fun x => x.2).length

/-- The node joining the crossing `i`, which is `x`, to the word of the later crossings. -/
def crossCatAt (addr : ℕ → ℕ) (n : ℕ) (ξ : List (ℕ × Bool)) (i : ℕ) (x : ℕ × Bool) : WordNode ℕ ℕ :=
  .cat (if x.2 then n + dualsBefore ξ i else addr x.1) (n + dualCount ξ + (ξ.length - i) - 1)

/-- **The written nodes in closed form**: the dual nodes of the dual crossings in order, the empty node, then one node
joining each crossing to the word of the later crossings, the last crossing first. -/
def crossClosed (addr : ℕ → ℕ) (n : ℕ) (ξ : List (ℕ × Bool)) : WordProgram :=
  ((ξ.filter fun x => x.2).map fun x => WordNode.dual (addr x.1)) ++
    (WordNode.empty :: (ξ.mapIdx fun i x => crossCatAt addr n ξ i x).reverse)

/-- The closed crossing list has one node per dual port, one start node and one node per port. -/
theorem length_crossClosed (addr : ℕ → ℕ) (n : ℕ) (ξ : List (ℕ × Bool)) :
    (crossClosed addr n ξ).length = dualCount ξ + 1 + ξ.length := by
  simp [crossClosed, dualCount]
  omega

/-- The crossing concatenation after an unflipped port advances the index. -/
theorem crossCatAt_succ_false (addr : ℕ → ℕ) (n e : ℕ) (ξ : List (ℕ × Bool)) (i : ℕ) (x : ℕ × Bool) :
    crossCatAt addr n ((e, false) :: ξ) (i + 1) x = crossCatAt addr n ξ i x := by
  simp [crossCatAt, dualsBefore, dualCount, List.take_succ_cons, List.filter_cons]

/-- The crossing concatenation after a flipped port advances the index and the node counter. -/
theorem crossCatAt_succ_true (addr : ℕ → ℕ) (n e : ℕ) (ξ : List (ℕ × Bool)) (i : ℕ) (x : ℕ × Bool) :
    crossCatAt addr n ((e, true) :: ξ) (i + 1) x = crossCatAt addr (n + 1) ξ i x := by
  simp only [crossCatAt, dualsBefore, dualCount, List.take_succ_cons, List.filter_cons, ↓reduceIte,
    List.length_cons, Nat.add_sub_add_right]
  congr 1
  · split_ifs <;> omega
  · omega

/-- **The written nodes are the closed form.** -/
theorem crossNodes_eq_closed (addr : ℕ → ℕ) : ∀ (n : ℕ) (ξ : List (ℕ × Bool)), crossNodes addr n ξ = crossClosed addr n ξ
  | _, [] => rfl
  | n, (e, false) :: ξ => by
      have ih := crossNodes_eq_closed addr n ξ
      have hl := length_crossClosed addr n ξ
      have step : crossNodes addr n ((e, false) :: ξ) =
          crossNodes addr n ξ ++ [.cat (addr e) (n + (crossNodes addr n ξ).length - 1)] := by
        simp [crossNodes]
      have hm : (((e, false) :: ξ).mapIdx fun i x => crossCatAt addr n ((e, false) :: ξ) i x) =
          crossCatAt addr n ((e, false) :: ξ) 0 (e, false) :: ξ.mapIdx fun i x => crossCatAt addr n ξ i x := by
        rw [List.mapIdx_cons]
        congr 1
        congr 1
        funext i x
        exact crossCatAt_succ_false addr n e ξ i x
      have h0 : crossCatAt addr n ((e, false) :: ξ) 0 (e, false) =
          .cat (addr e) (n + (dualCount ξ + 1 + ξ.length) - 1) := by
        simp [crossCatAt, dualCount, List.filter_cons]
        omega
      first | rw [step, ih, hl] | (rw [step]; dsimp only; rw [ih, hl])
      unfold crossClosed
      rw [hm, h0, List.reverse_cons]
      simp [List.filter_cons]
  | n, (e, true) :: ξ => by
      have ih := crossNodes_eq_closed addr (n + 1) ξ
      have hl := length_crossClosed addr (n + 1) ξ
      have step : crossNodes addr n ((e, true) :: ξ) =
          (.dual (addr e) :: crossNodes addr (n + 1) ξ) ++
            [.cat n (n + 1 + (crossNodes addr (n + 1) ξ).length - 1)] := by
        simp [crossNodes]
      have hm : (((e, true) :: ξ).mapIdx fun i x => crossCatAt addr n ((e, true) :: ξ) i x) =
          crossCatAt addr n ((e, true) :: ξ) 0 (e, true) :: ξ.mapIdx fun i x => crossCatAt addr (n + 1) ξ i x := by
        rw [List.mapIdx_cons]
        congr 1
        congr 1
        funext i x
        exact crossCatAt_succ_true addr n e ξ i x
      have h0 : crossCatAt addr n ((e, true) :: ξ) 0 (e, true) =
          .cat n (n + 1 + (dualCount ξ + 1 + ξ.length) - 1) := by
        simp [crossCatAt, dualsBefore, dualCount, List.filter_cons]
        omega
      first | rw [step, ih, hl] | (rw [step]; dsimp only; rw [ih, hl])
      unfold crossClosed
      rw [hm, h0, List.reverse_cons]
      simp [List.filter_cons]

/-- The crossing nodes have one node per dual port, one start node and one node per port. -/
theorem length_crossNodes (addr : ℕ → ℕ) (n : ℕ) (ξ : List (ℕ × Bool)) :
    (crossNodes addr n ξ).length = dualCount ξ + 1 + ξ.length := by
  rw [crossNodes_eq_closed, length_crossClosed]

/-! ## The words of a list of crossing lists -/

/-- The number of nodes written for the crossing lists before the list `i`. -/
def seqOffset (ξs : List (List (ℕ × Bool))) (i : ℕ) : ℕ :=
  ((ξs.take i).map fun ξ => dualCount ξ + 1 + ξ.length).sum

/-- **The words of a list of crossing lists**: the written words of each list after the earlier ones. -/
theorem crossNodesSeq_eq (addr : ℕ → ℕ) : ∀ (n : ℕ) (ξs : List (List (ℕ × Bool))),
    crossNodesSeq addr n ξs = (ξs.mapIdx fun i ξ => crossNodes addr (n + seqOffset ξs i) ξ).flatten
  | _, [] => rfl
  | n, ξ :: ξs => by
      rw [crossNodesSeq, crossNodesSeq_eq addr _ ξs, List.mapIdx_cons, List.flatten_cons, length_crossNodes]
      simp only [seqOffset, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.take_succ_cons,
        List.map_cons, List.sum_cons, Nat.add_assoc]

/-- **The address of the word of the list `k`.** -/
theorem crossSeqAddress_eq (addr : ℕ → ℕ) : ∀ (n : ℕ) (ξs : List (List (ℕ × Bool))) (k : ℕ),
    crossSeqAddress addr n ξs k = if k < ξs.length then
      n + seqOffset ξs k + dualCount (ξs.getD k []) + (ξs.getD k []).length else 0
  | _, [], k => by simp [crossSeqAddress]
  | n, ξ :: ξs, 0 => by
      simp only [crossSeqAddress, crossAddress, length_crossNodes, List.length_cons, Nat.zero_lt_succ, ↓reduceIte,
        seqOffset, List.take_zero, List.map_nil, List.sum_nil, List.getD_cons_zero]
      omega
  | n, ξ :: ξs, k + 1 => by
      rw [crossSeqAddress, crossSeqAddress_eq addr _ ξs k, length_crossNodes]
      simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getD_cons_succ, seqOffset, List.take_succ_cons,
        List.map_cons, List.sum_cons]
      split_ifs <;> omega

/-! ## The programs -/

/-- The input of the writer: the length of the program, the crossings and the ribbon table. -/
abbrev CrossIn := (ℕ × List (ℕ × Bool)) × List (ℕ × ℕ)

/-- The encoding of the input of the writer. -/
abbrev crossInB : BitEncoding CrossIn := prodBitEncoding (prodBitEncoding NB RB) tableB

/-- The encoding of a crossing with its position. -/
abbrev iCB : BitEncoding (ℕ × (ℕ × Bool)) := prodBitEncoding NB PortB

/-- The second projection program returns the second component. -/
theorem map_snd_run : (projectSecond NB BB).run = fun x : ℕ × Bool => x.2 := rfl

/-- The number of dual crossings of a list. -/
def dualCountProgram {I : Type} {eI : BitEncoding I} (ξ : Program I (List (ℕ × Bool)) eI RB) : Program I ℕ eI NB :=
  (lengthFramedList PortB).comp ((filterFramedList (projectSecond NB BB)).comp ξ)

/-- Running the program `dualCountProgram ξ` on `i` returns `dualCount (ξ.run i)`. -/
@[simp] theorem dualCountProgram_run {I : Type} {eI : BitEncoding I} (ξ : Program I (List (ℕ × Bool)) eI RB) (i : I) :
    (dualCountProgram ξ).run i = dualCount (ξ.run i) := by
  simp only [dualCountProgram, Program.comp_run, filterFramedList_run, lengthFramedList_run, map_snd_run, dualCount]

/-- The node joining a crossing to the word of the later crossings. -/
def crossCatProgram : Program ((ℕ × (ℕ × Bool)) × CrossIn) (WordNode ℕ ℕ) (prodBitEncoding iCB crossInB) wordNodeBits :=
  let J := prodBitEncoding iCB crossInB
  let i : Program ((ℕ × (ℕ × Bool)) × CrossIn) ℕ J NB := (projectFirst NB PortB).comp (projectFirst iCB crossInB)
  let x : Program ((ℕ × (ℕ × Bool)) × CrossIn) (ℕ × Bool) J PortB :=
    (projectSecond NB PortB).comp (projectFirst iCB crossInB)
  let inp : Program ((ℕ × (ℕ × Bool)) × CrossIn) CrossIn J crossInB := projectSecond iCB crossInB
  let n : Program ((ℕ × (ℕ × Bool)) × CrossIn) ℕ J NB := (projectFirst NB RB).comp ((projectFirst _ tableB).comp inp)
  let ξ : Program ((ℕ × (ℕ × Bool)) × CrossIn) (List (ℕ × Bool)) J RB :=
    (projectSecond NB RB).comp ((projectFirst _ tableB).comp inp)
  let tbl : Program ((ℕ × (ℕ × Bool)) × CrossIn) (List (ℕ × ℕ)) J tableB := (projectSecond _ tableB).comp inp
  let before : Program ((ℕ × (ℕ × Bool)) × CrossIn) ℕ J NB := dualCountProgram ((takeFramedList PortB).comp (i.fanout ξ))
  let left : Program ((ℕ × (ℕ × Bool)) × CrossIn) ℕ J NB :=
    ifProgram ((projectSecond NB BB).comp x) (addP n before)
      (tableAddrProgram.comp (((projectFirst NB BB).comp x).fanout tbl))
  let right : Program ((ℕ × (ℕ × Bool)) × CrossIn) ℕ J NB :=
    subP (addP (addP n (dualCountProgram ξ)) (subP ((lengthFramedList PortB).comp ξ) i)) (constant _ NB 1)
  catNodeP left right

/-- Running the program `crossCatProgram` on `((i, x), ((n, ξ), tbl))` returns `crossCatAt (tableAddr tbl)
n ξ i x`. -/
theorem crossCatProgram_run (i : ℕ) (x : ℕ × Bool) (n : ℕ) (ξ : List (ℕ × Bool)) (tbl : List (ℕ × ℕ)) :
    crossCatProgram.run ((i, x), ((n, ξ), tbl)) = crossCatAt (tableAddr tbl) n ξ i x := by
  simp only [crossCatProgram, catNodeP_run, ifProgram_run, addP_run, subP_run, dualCountProgram_run, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, takeFramedList_run, lengthFramedList_run,
    tableAddrProgram_run, constant_run, crossCatAt, dualsBefore, dualCount]

/-- **The writer of the concatenated word of crossings.** -/
def crossProgram : Program CrossIn WordProgram crossInB WPB :=
  let ξ : Program CrossIn (List (ℕ × Bool)) crossInB RB := (projectSecond NB RB).comp (projectFirst _ tableB)
  let tbl : Program CrossIn (List (ℕ × ℕ)) crossInB tableB := projectSecond _ tableB
  let dualEntry : Program ((ℕ × Bool) × List (ℕ × ℕ)) (WordNode ℕ ℕ) (prodBitEncoding PortB tableB) wordNodeBits :=
    dualNodeP (tableAddrProgram.comp (((projectFirst NB BB).comp (projectFirst PortB tableB)).fanout
      (projectSecond PortB tableB)))
  let duals : Program CrossIn WordProgram crossInB WPB :=
    (mapFramedList dualEntry).comp ((attachRetainedToFramedList PortB tableB).comp
      (((filterFramedList (projectSecond NB BB)).comp ξ).fanout tbl))
  let cats : Program CrossIn WordProgram crossInB WPB :=
    (reverseFramedList wordNodeBits).comp ((mapFramedList crossCatProgram).comp ((attachRetainedToFramedList iCB crossInB).comp
      (((enumerateFramedList PortB).comp ξ).fanout (Program.identity crossInB))))
  (appendFramedList wordNodeBits).comp
    (duals.fanout ((consFramedList wordNodeBits).comp ((constant _ wordNodeBits WordNode.empty).fanout cats)))

/-- **The writer writes the nodes of the concatenated word of the crossings.** -/
theorem crossProgram_run (n : ℕ) (ξ : List (ℕ × Bool)) (tbl : List (ℕ × ℕ)) :
    crossProgram.run ((n, ξ), tbl) = crossNodes (tableAddr tbl) n ξ := by
  rw [crossNodes_eq_closed]
  have hc : crossCatProgram.run = fun p : (ℕ × (ℕ × Bool)) × CrossIn =>
      crossCatAt (tableAddr p.2.2) p.2.1.1 p.2.1.2 p.1.1 p.1.2 :=
    funext fun p => crossCatProgram_run p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2
  simp only [crossProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    appendFramedList_run, consFramedList_run, constant_run, mapFramedList_run, attachRetainedToFramedList_run,
    filterFramedList_run, reverseFramedList_run, enumerateFramedList_run, Program.identity_run, map_snd_run,
    List.map_map, crossClosed, hc, map_mapIdx_eq]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [tableAddrProgram_run]

/-- The input of the writer of a list of crossing lists. -/
abbrev SeqIn := (ℕ × List (List (ℕ × Bool))) × List (ℕ × ℕ)

/-- The encoding of the input of the writer of a list of crossing lists. -/
abbrev seqInB : BitEncoding SeqIn := prodBitEncoding (prodBitEncoding NB (listBitEncoding RB)) tableB

/-- The marks of the nodes written for a crossing list: one for each of them. -/
def nodeMarks (ξ : List (ℕ × Bool)) : List (ℕ × Bool) := (ξ.filter fun x => x.2) ++ ((0, false) :: ξ)

/-- The node marks have one entry per dual port, one start entry and one entry per port. -/
theorem length_nodeMarks (ξ : List (ℕ × Bool)) : (nodeMarks ξ).length = dualCount ξ + 1 + ξ.length := by
  simp [nodeMarks, dualCount]
  omega

/-- The sequence offset of `i` is the number of node marks of the first `i` crossing lists. -/
theorem seqOffset_eq (ξs : List (List (ℕ × Bool))) (i : ℕ) :
    seqOffset ξs i = ((ξs.take i).map nodeMarks).flatten.length := by
  unfold seqOffset
  rw [List.length_flatten, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ξ _
  exact (length_nodeMarks ξ).symm

/-- The marks of a crossing list, as a program. -/
def nodeMarksProgram : Program (List (ℕ × Bool)) (List (ℕ × Bool)) RB RB :=
  (appendFramedList PortB).comp (((filterFramedList (projectSecond NB BB))).fanout
    ((consFramedList PortB).comp ((constant _ PortB (0, false)).fanout (Program.identity RB))))

/-- Running the program `nodeMarksProgram` on `ξ` returns `nodeMarks ξ`. -/
@[simp] theorem nodeMarksProgram_run (ξ : List (ℕ × Bool)) : nodeMarksProgram.run ξ = nodeMarks ξ := by
  simp [nodeMarksProgram, nodeMarks, map_snd_run]

/-- The number of nodes written for the crossing lists before the list `i`, as a program. -/
def seqOffsetProgram {I : Type} {eI : BitEncoding I} (i : Program I ℕ eI NB)
    (ξs : Program I (List (List (ℕ × Bool))) eI (listBitEncoding RB)) : Program I ℕ eI NB :=
  (lengthFramedList PortB).comp ((flattenFramedList PortB).comp ((mapFramedList nodeMarksProgram).comp
    ((takeFramedList RB).comp (i.fanout ξs))))

/-- Running the program `seqOffsetProgram i ξs` on `x` returns `seqOffset (ξs.run x) (i.run x)`. -/
@[simp] theorem seqOffsetProgram_run {I : Type} {eI : BitEncoding I} (i : Program I ℕ eI NB)
    (ξs : Program I (List (List (ℕ × Bool))) eI (listBitEncoding RB)) (x : I) :
    (seqOffsetProgram i ξs).run x = seqOffset (ξs.run x) (i.run x) := by
  have h : nodeMarksProgram.run = nodeMarks := funext nodeMarksProgram_run
  simp only [seqOffsetProgram, Program.comp_run, Program.fanout_run, takeFramedList_run, mapFramedList_run, h,
    flattenFramedList_run, lengthFramedList_run, seqOffset_eq]

/-- The fields of the input of the writer of a list of crossing lists. -/
def seqN : Program SeqIn ℕ seqInB NB := (projectFirst NB _).comp (projectFirst _ tableB)
/-- The crossing lists. -/
def seqLists : Program SeqIn (List (List (ℕ × Bool))) seqInB (listBitEncoding RB) :=
  (projectSecond NB _).comp (projectFirst _ tableB)
/-- The ribbon table. -/
def seqTbl : Program SeqIn (List (ℕ × ℕ)) seqInB tableB := projectSecond _ tableB

/-- Running the program `seqN` on `x` returns `x.1.1`. -/
@[simp] theorem seqN_run (x : SeqIn) : seqN.run x = x.1.1 := by simp [seqN]
/-- Running the program `seqLists` on `x` returns `x.1.2`. -/
@[simp] theorem seqLists_run (x : SeqIn) : seqLists.run x = x.1.2 := by simp [seqLists]
/-- Running the program `seqTbl` on `x` returns `x.2`. -/
@[simp] theorem seqTbl_run (x : SeqIn) : seqTbl.run x = x.2 := by simp [seqTbl]

/-- The words of the crossing list `i`, written after the earlier ones. -/
def crossSeqEntryProgram : Program ((ℕ × List (ℕ × Bool)) × SeqIn) WordProgram
    (prodBitEncoding (prodBitEncoding NB RB) seqInB) WPB :=
  let J := prodBitEncoding (prodBitEncoding NB RB) seqInB
  let i : Program ((ℕ × List (ℕ × Bool)) × SeqIn) ℕ J NB := (projectFirst NB RB).comp (projectFirst _ seqInB)
  let ξ : Program ((ℕ × List (ℕ × Bool)) × SeqIn) (List (ℕ × Bool)) J RB :=
    (projectSecond NB RB).comp (projectFirst _ seqInB)
  let inp : Program ((ℕ × List (ℕ × Bool)) × SeqIn) SeqIn J seqInB := projectSecond _ seqInB
  crossProgram.comp (((addP (seqN.comp inp) (seqOffsetProgram i (seqLists.comp inp))).fanout ξ).fanout (seqTbl.comp inp))

/-- Running the program `crossSeqEntryProgram` on `((i, ξ), x)` returns `crossNodes (tableAddr x.2) (x.1.1
+ seqOffset x.1.2 i) ξ`. -/
theorem crossSeqEntryProgram_run (i : ℕ) (ξ : List (ℕ × Bool)) (x : SeqIn) :
    crossSeqEntryProgram.run ((i, ξ), x) = crossNodes (tableAddr x.2) (x.1.1 + seqOffset x.1.2 i) ξ := by
  simp only [crossSeqEntryProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, addP_run,
    seqOffsetProgram_run, seqN_run, seqLists_run, seqTbl_run]
  exact crossProgram_run _ _ _

/-- **The writer of a list of crossing lists**, one after another. -/
def crossSeqProgram : Program SeqIn WordProgram seqInB WPB :=
  (flattenFramedList wordNodeBits).comp ((mapFramedList crossSeqEntryProgram).comp
    ((attachRetainedToFramedList (prodBitEncoding NB RB) seqInB).comp
      (((enumerateFramedList RB).comp seqLists).fanout (Program.identity seqInB))))

/-- **The writer writes the words of the crossing lists one after another.** -/
theorem crossSeqProgram_run (n : ℕ) (ξs : List (List (ℕ × Bool))) (tbl : List (ℕ × ℕ)) :
    crossSeqProgram.run ((n, ξs), tbl) = crossNodesSeq (tableAddr tbl) n ξs := by
  rw [crossNodesSeq_eq]
  simp only [crossSeqProgram, Program.comp_run, Program.fanout_run, flattenFramedList_run, mapFramedList_run,
    attachRetainedToFramedList_run, enumerateFramedList_run, Program.identity_run, seqLists_run, List.map_map]
  congr 1
  rw [map_mapIdx_eq]
  congr 1
  funext i ξ
  exact crossSeqEntryProgram_run i ξ ((n, ξs), tbl)

/-- **The address of the word of the crossing list `k`**, as a program. -/
def crossSeqAddrProgram : Program (ℕ × SeqIn) ℕ (prodBitEncoding NB seqInB) NB :=
  let k : Program (ℕ × SeqIn) ℕ (prodBitEncoding NB seqInB) NB := projectFirst NB seqInB
  let inp : Program (ℕ × SeqIn) SeqIn (prodBitEncoding NB seqInB) seqInB := projectSecond NB seqInB
  let ξs := seqLists.comp inp
  let ξ : Program (ℕ × SeqIn) (List (ℕ × Bool)) (prodBitEncoding NB seqInB) RB :=
    SymPlGH.Evaluation.Odd.Record.EvenProg.getDP k ξs []
  ifProgram (ltP k ((lengthFramedList RB).comp ξs))
    (addP (addP (addP (seqN.comp inp) (seqOffsetProgram k ξs)) (dualCountProgram ξ)) ((lengthFramedList PortB).comp ξ))
    (constant _ NB 0)

/-- Running the program `crossSeqAddrProgram` on `(k, ((n, ξs), tbl))` returns `crossSeqAddress (tableAddr
tbl) n ξs k`. -/
theorem crossSeqAddrProgram_run (k : ℕ) (n : ℕ) (ξs : List (List (ℕ × Bool))) (tbl : List (ℕ × ℕ)) :
    crossSeqAddrProgram.run (k, ((n, ξs), tbl)) = crossSeqAddress (tableAddr tbl) n ξs k := by
  rw [crossSeqAddress_eq]
  simp only [crossSeqAddrProgram, ifProgram_run, ltP_run, addP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, lengthFramedList_run, seqN_run, seqLists_run, seqOffsetProgram_run, dualCountProgram_run,
    SymPlGH.Evaluation.Odd.Record.EvenProg.getDP_run, constant_run]
  by_cases hk : k < ξs.length
  · simp [hk]
  · simp [hk]

end SymPlGH.Record.Direct.CoreProg
