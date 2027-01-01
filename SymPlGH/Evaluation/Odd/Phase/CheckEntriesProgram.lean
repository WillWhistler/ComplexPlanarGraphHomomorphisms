module

public import SymPlGH.Evaluation.Odd.Phase.CheckEntriesNat
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListPrefixRange
public import SymPlGH.Complexity.Structured.FramedListSplitLengths
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVerticesProgram

/-!
# The checking entries as a program

Lemma 15.24.

The checking entries of all members of the canonical family at a word of pieces are computed by one
polynomial-time program from the word of pieces, the class codes and the two index lists (all lists of
naturals), over fixed tables (`CheckTables`): every step of `CheckTables.checkNat` is a structured
program over framed lists, and the members are enumerated in the order of `familyIndex`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace CheckProgram

open SymPlGH.Complexity SymPlGH.Complexity.Structured

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "NLL" => listBitEncoding (listBitEncoding natBitEncoding)
local notation "BB" => boolBitEncoding

/-- The positions of a list. -/
def rangeOf {α : Type} (E : BitEncoding α) : Program (List α) (List ℕ) (listBitEncoding E) NL :=
  (framedPrefixRange E).comp ((lengthFramedList E).fanout (Program.identity _))

/-- The range program outputs the range of the length. -/
@[simp] theorem rangeOf_run {α : Type} (E : BitEncoding α) (l : List α) :
    (rangeOf E).run l = List.range l.length := by
  simp [rangeOf]

/-- The entries of a list satisfying a predicate with a retained context. -/
def filterWhere {α Ctx : Type} {E : BitEncoding α} {CE : BitEncoding Ctx}
    (pred : Program (α × Ctx) Bool (prodBitEncoding E CE) BB) :
    Program (List α × Ctx) (List α) (prodBitEncoding (listBitEncoding E) CE) (listBitEncoding E) :=
  (mapFramedList (projectFirst E CE)).comp
    ((filterFramedList pred).comp (attachRetainedToFramedList E CE))

/-- The filter program keeps the elements satisfying the predicate program. -/
@[simp] theorem filterWhere_run {α Ctx : Type} {E : BitEncoding α} {CE : BitEncoding Ctx}
    (pred : Program (α × Ctx) Bool (prodBitEncoding E CE) BB) (l : List α) (c : Ctx) :
    (filterWhere pred).run (l, c) = l.filter fun a => pred.run (a, c) := by
  simp only [filterWhere, Program.comp_run, attachRetainedToFramedList_run, filterFramedList_run,
    mapFramedList_run, List.filter_map, List.map_map]
  change List.map id (List.filter (fun a => pred.run (a, c)) l) = _
  rw [List.map_id]

/-- The number of entries of a list satisfying a predicate with a retained context. -/
def countWhere {α Ctx : Type} {E : BitEncoding α} {CE : BitEncoding Ctx}
    (pred : Program (α × Ctx) Bool (prodBitEncoding E CE) BB) :
    Program (List α × Ctx) ℕ (prodBitEncoding (listBitEncoding E) CE) NB :=
  (lengthFramedList E).comp (filterWhere pred)

/-- The counting program counts the entries satisfying the predicate. -/
@[simp] theorem countWhere_run {α Ctx : Type} {E : BitEncoding α} {CE : BitEncoding Ctx}
    (pred : Program (α × Ctx) Bool (prodBitEncoding E CE) BB) (l : List α) (c : Ctx) :
    (countWhere pred).run (l, c) = (l.filter fun a => pred.run (a, c)).length := by
  simp [countWhere]

/-- The entry of a fixed list of lists at an index (`[]` beyond it). -/
def tableList (tab : List (List ℕ)) : Program ℕ (List ℕ) NB NL :=
  (selectFramedListGetD NL []).comp ((Program.identity NB).fanout (constant NB NLL tab))

/-- The table program returns the row at `i`, or the empty list. -/
@[simp] theorem tableList_run (tab : List (List ℕ)) (i : ℕ) : (tableList tab).run i = tab.getD i [] := by
  simp [tableList, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

/-- `(i, k) ↦ [i, …, i]` (`k` copies, at most the length of the bound list). -/
def replicateIdx : Program ((ℕ × ℕ) × List ℕ) (List ℕ) (prodBitEncoding (prodBitEncoding NB NB) NL) NL := by
  let I := prodBitEncoding (prodBitEncoding NB NB) NL
  let i : Program ((ℕ × ℕ) × List ℕ) ℕ I NB := (projectFirst NB NB).comp (projectFirst _ NL)
  let k : Program ((ℕ × ℕ) × List ℕ) ℕ I NB := (projectSecond NB NB).comp (projectFirst _ NL)
  let r := (framedPrefixRange NB).comp (k.fanout (projectSecond _ NL))
  exact (mapFramedList (projectSecond NB NB)).comp ((attachRetainedToFramedList NB NB).comp (r.fanout i))

/-- The replicate program returns `i` repeated `min k |u|` times. -/
@[simp] theorem replicateIdx_run (i k : ℕ) (u : List ℕ) :
    replicateIdx.run ((i, k), u) = List.replicate (min k u.length) i := by
  simp only [replicateIdx, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    framedPrefixRange_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
  change List.map (fun _ => i) _ = _
  rw [List.map_const', List.length_range]

/-- **The generator sequence** of an exponent list: generator `i` repeated `k_i` times. -/
def seqProgram : Program (List ℕ × List ℕ) (List ℕ) (prodBitEncoding NL NL) NL :=
  (flattenFramedList NB).comp ((mapFramedList replicateIdx).comp
    ((attachRetainedToFramedList (prodBitEncoding NB NB) NL).comp
      (((enumerateFramedList NB).comp (projectFirst NL NL)).fanout (projectSecond NL NL))))

/-- Repeating each element `l_i` of a list `k_i` times is a flat map over the zipped list. -/
theorem repSeq_eq_flatMap {α : Type} : ∀ (l : List α) (ks : List ℕ),
    repSeq l ks = (l.zip ks).flatMap fun p => List.replicate p.2 p.1
  | [], _ => by simp [repSeq]
  | _ :: _, [] => by simp [repSeq]
  | a :: l, k :: ks => by simp [repSeq, repSeq_eq_flatMap l ks]

/-- The sequence program outputs the repeated sequence. -/
theorem seqProgram_run (ks u : List ℕ) (hk : ∀ k ∈ ks, k ≤ u.length) :
    seqProgram.run (ks, u) = repSeq (List.range ks.length) ks := by
  simp only [seqProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    enumerateFramedList_run, attachRetainedToFramedList_run, mapFramedList_run, flattenFramedList_run,
    List.map_map]
  rw [repSeq_eq_flatMap, List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_mapIdx, Function.comp_apply, replicateIdx_run,
      List.getElem_zip, List.getElem_range]
    rw [Nat.min_eq_left (hk _ (List.getElem_mem _))]

/-- The number of occurrences of a fixed value in a list. -/
def countConst (c : ℕ) : Program (List ℕ) ℕ NL NB :=
  (lengthFramedList NB).comp (filterFramedList (equal.comp ((Program.identity NB).fanout (constant NB NB c))))

/-- The count program returns the number of occurrences of `c`. -/
@[simp] theorem countConst_run (c : ℕ) (l : List ℕ) : (countConst c).run l = l.count c := by
  simp only [countConst, Program.comp_run, filterFramedList_run, lengthFramedList_run,
    List.count_eq_length_filter]
  congr 1

/-- Membership of a value in a fixed list. -/
def memConst {α : Type} [BEq α] [LawfulBEq α] (E : BitEncoding α) (keys : List α) : Program α Bool E BB :=
  lessThan.comp ((firstIndexFramedList E).comp ((Program.identity E).fanout
    (constant E (listBitEncoding E) keys)) |>.fanout (constant E NB keys.length))

/-- The membership program decides membership in the constant keys. -/
@[simp] theorem memConst_run {α : Type} [BEq α] [LawfulBEq α] (E : BitEncoding α) (keys : List α) (a : α) :
    (memConst E keys).run a = decide (a ∈ keys) := by
  simp [memConst, List.idxOf_lt_length_iff]

/-- The pairs `i < j` of positions of a list. -/
def pairsOf {α : Type} (E : BitEncoding α) :
    Program (List α) (List (ℕ × ℕ)) (listBitEncoding E) (listBitEncoding (prodBitEncoding NB NB)) :=
  (filterFramedList lessThan).comp ((cartesianFramedList NB NB).comp ((rangeOf E).fanout (rangeOf E)))

/-- The pairs program returns the ordered pairs below the length of the list. -/
@[simp] theorem pairsOf_run {α : Type} (E : BitEncoding α) (l : List α) :
    (pairsOf E).run l = pairsBelow l.length := by
  simp only [pairsOf, Program.comp_run, Program.fanout_run, rangeOf_run, cartesianFramedList_run,
    filterFramedList_run, pairsBelow]
  congr 1

/-- Folding conjunction over a mapped list is `all`. -/
theorem foldl_and_map {α : Type} (f : α → Bool) : ∀ (l : List α) (b : Bool),
    (l.map f).foldl (fun acc v => acc && v) b = (b && l.all f)
  | [], b => by simp
  | a :: l, b => by
    rw [List.map_cons, List.foldl_cons, foldl_and_map f l, List.all_cons, Bool.and_assoc]

/-- The concatenation of fixed table entries along a list of indices. -/
def flatTable (tab : List (List ℕ)) : Program (List ℕ) (List ℕ) NL NL :=
  (flattenFramedList NB).comp (mapFramedList (tableList tab))

/-- The flat table program concatenates the table rows. -/
@[simp] theorem flatTable_run (tab : List (List ℕ)) (l : List ℕ) :
    (flatTable tab).run l = l.flatMap fun i => tab.getD i [] := by
  simp only [flatTable, Program.comp_run, mapFramedList_run, flattenFramedList_run, List.flatMap_def]
  congr 1


/-- The lengths of fixed table entries along a list of indices. -/
def lensTable (tab : List (List ℕ)) : Program (List ℕ) (List ℕ) NL NL :=
  mapFramedList ((lengthFramedList NB).comp (tableList tab))

/-- The lengths program returns the length of the table row at each entry. -/
@[simp] theorem lensTable_run (tab : List (List ℕ)) (l : List ℕ) :
    (lensTable tab).run l = l.map fun i => (tab.getD i []).length := by
  simp [lensTable]

/-- The class counts agree on a fixed list of codes. -/
def countsOkProgram (codes : List ℕ) : Program (List ℕ × List ℕ) Bool (prodBitEncoding NL NL) BB :=
  allBoolFramedListProgram.comp (listFixedPrograms _ _ (codes.map fun c =>
    equal.comp (((countConst c).comp (projectFirst NL NL)).fanout ((countConst c).comp (projectSecond NL NL)))))

/-- The counts program checks that all codes have equal counts. -/
theorem countsOkProgram_run (codes col cl : List ℕ) :
    (countsOkProgram codes).run (col, cl) = codes.all fun c => col.count c == cl.count c := by
  simp only [countsOkProgram, Program.comp_run, listFixedPrograms_run, List.map_map, allBoolFramedListProgram_run]
  rw [foldl_and_map, Bool.true_and]
  congr 1
  funext c
  simp [equal_run, beq_eq_decide]

local notation "CE" => prodBitEncoding NL NL

/-- `(p, (col, cl)) ↦ cl_p`. -/
def selC : Program (ℕ × (List ℕ × List ℕ)) ℕ (prodBitEncoding NB CE) NB :=
  (selectFramedListGetD NB 0).comp ((projectFirst NB CE).fanout ((projectSecond NL NL).comp (projectSecond NB CE)))

/-- The selection program returns the class at position `p`. -/
@[simp] theorem selC_run (p : ℕ) (col cl : List ℕ) : selC.run (p, (col, cl)) = cl.getD p 0 := by
  simp [selC, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

/-- `(j, (cl, c)) ↦ [cl_j = c]`. -/
def eqAt : Program (ℕ × (List ℕ × ℕ)) Bool (prodBitEncoding NB (prodBitEncoding NL NB)) BB :=
  equal.comp (((selectFramedListGetD NB 0).comp ((projectFirst NB _).fanout
    ((projectFirst NL NB).comp (projectSecond NB _)))).fanout ((projectSecond NL NB).comp (projectSecond NB _)))

/-- The equality program tests whether the class at `j` is `c`. -/
@[simp] theorem eqAt_run (j : ℕ) (cl : List ℕ) (c : ℕ) : eqAt.run (j, (cl, c)) = (cl.getD j 0 == c) := by
  simp [eqAt, selectFramedListGetD_run, List.getD_eq_getElem?_getD, equal_run, beq_eq_decide]

/-- `(j, (p, (cl, c))) ↦ [j < p] [cl_j = c]`. -/
def rankPred : Program (ℕ × (ℕ × (List ℕ × ℕ))) Bool
    (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NL NB))) BB :=
  andBoolProgram.comp ((lessThan.comp ((projectFirst NB _).fanout ((projectFirst NB _).comp (projectSecond NB _)))).fanout
    (eqAt.comp ((projectFirst NB _).fanout ((projectSecond NB _).comp (projectSecond NB _)))))

/-- The rank predicate program tests `j < p` and that the class at `j` is `c`. -/
@[simp] theorem rankPred_run (j p : ℕ) (cl : List ℕ) (c : ℕ) :
    rankPred.run (j, (p, (cl, c))) = (decide (j < p) && cl.getD j 0 == c) := by
  simp [rankPred]

/-- The rank of a position among the positions of its class. -/
def rankProgram : Program (ℕ × (List ℕ × List ℕ)) ℕ (prodBitEncoding NB CE) NB :=
  (countWhere rankPred).comp (((rangeOf NB).comp ((projectSecond NL NL).comp (projectSecond NB CE))).fanout
    ((projectFirst NB CE).fanout (((projectSecond NL NL).comp (projectSecond NB CE)).fanout selC)))

/-- The rank program outputs the natural rank. -/
@[simp] theorem rankProgram_run (p : ℕ) (col cl : List ℕ) :
    rankProgram.run (p, (col, cl)) = CheckTables.rankNat cl p := by
  simp [rankProgram, CheckTables.rankNat]

/-- The number of positions of the class of a position. -/
def countProgram : Program (ℕ × (List ℕ × List ℕ)) ℕ (prodBitEncoding NB CE) NB :=
  (countWhere eqAt).comp (((rangeOf NB).comp ((projectSecond NL NL).comp (projectSecond NB CE))).fanout
    (((projectSecond NL NL).comp (projectSecond NB CE)).fanout selC))

/-- The count program outputs the natural count. -/
@[simp] theorem countProgram_run (p : ℕ) (col cl : List ℕ) :
    countProgram.run (p, (col, cl)) = CheckTables.countNat cl p := by
  simp [countProgram, CheckTables.countNat]

/-- The positions of the class of a position in the class codes of the exponent word. -/
def positionsProgram : Program (ℕ × (List ℕ × List ℕ)) (List ℕ) (prodBitEncoding NB CE) NL :=
  (filterWhere eqAt).comp (((rangeOf NB).comp ((projectFirst NL NL).comp (projectSecond NB CE))).fanout
    (((projectFirst NL NL).comp (projectSecond NB CE)).fanout selC))

/-- The positions program outputs the positions of the class at `p`. -/
@[simp] theorem positionsProgram_run (p : ℕ) (col cl : List ℕ) :
    positionsProgram.run (p, (col, cl)) = CheckTables.positions col (cl.getD p 0) := by
  simp [positionsProgram, CheckTables.positions]

/-- The swapped rank from the rank, the count and the class code. -/
def srankProgram (sw : List ℕ) : Program (ℕ × (ℕ × ℕ)) ℕ (prodBitEncoding NB (prodBitEncoding NB NB)) NB := by
  let I := prodBitEncoding NB (prodBitEncoding NB NB)
  let r : Program (ℕ × (ℕ × ℕ)) ℕ I NB := projectFirst NB _
  let cnt : Program (ℕ × (ℕ × ℕ)) ℕ I NB := (projectFirst NB NB).comp (projectSecond NB _)
  let c : Program (ℕ × (ℕ × ℕ)) ℕ I NB := (projectSecond NB NB).comp (projectSecond NB _)
  let cond := andBoolProgram.comp (((memConst NB sw).comp c).fanout
    (lessThan.comp ((constant I NB 1).fanout cnt)))
  let isZero := equal.comp (r.fanout (constant I NB 0))
  let isOne := equal.comp (r.fanout (constant I NB 1))
  let inner := (selectByBool NB).comp (isZero.fanout ((constant I NB 1).fanout
    ((selectByBool NB).comp (isOne.fanout ((constant I NB 0).fanout r)))))
  exact (selectByBool NB).comp (cond.fanout (inner.fanout r))

/-- The switched rank program exchanges ranks zero and one for switched classes of size at least
    two. -/
theorem srankProgram_run (sw : List ℕ) (r cnt c : ℕ) :
    (srankProgram sw).run (r, (cnt, c)) =
      if decide (c ∈ sw) && decide (2 ≤ cnt) then (if r = 0 then 1 else if r = 1 then 0 else r) else r := by
  simp only [srankProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    memConst_run, constant_run, lessThan_run, andBoolProgram_run, equal_run, selectByBool_run]
  have h : decide (1 < cnt) = decide (2 ≤ cnt) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]; omega
  rw [h]
  simp

/-- **The source position of a target position** of the canonical placement. -/
def ordEntry (sw : List ℕ) : Program (ℕ × (List ℕ × List ℕ)) ℕ (prodBitEncoding NB CE) NB :=
  (selectFramedListGetD NB 0).comp (((srankProgram sw).comp (rankProgram.fanout (countProgram.fanout selC))).fanout
    positionsProgram)

/-- The order entry program returns the position in the column of the class at `p` with its
    switched rank. -/
theorem ordEntry_run (sw : List ℕ) (p : ℕ) (col cl : List ℕ) :
    (ordEntry sw).run (p, (col, cl)) =
      (CheckTables.positions col (cl.getD p 0)).getD (CheckTables.srankNat sw cl p) 0 := by
  simp only [ordEntry, Program.comp_run, Program.fanout_run, srankProgram_run, rankProgram_run,
    countProgram_run, selC_run, positionsProgram_run, selectFramedListGetD_run, CheckTables.srankNat]
  simp only [List.getD_eq_getElem?_getD]

/-- **The source positions of the canonical placement.** -/
def ordProgram (sw : List ℕ) : Program (List ℕ × List ℕ) (List ℕ) CE NL :=
  (mapFramedList (ordEntry sw)).comp ((attachRetainedToFramedList NB CE).comp
    (((rangeOf NB).comp (projectSecond NL NL)).fanout (Program.identity CE)))

/-- The order program outputs the canonical natural order. -/
theorem ordProgram_run (sw col cl : List ℕ) :
    (ordProgram sw).run (col, cl) =
      (List.range cl.length).map fun p =>
        (CheckTables.positions col (cl.getD p 0)).getD (CheckTables.srankNat sw cl p) 0 := by
  simp only [ordProgram, Program.comp_run, Program.fanout_run, rangeOf_run, projectSecond_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  exact ordEntry_run sw p col cl

/-- `(q, (ord, y)) ↦ y_{ord⁻¹ q}`. -/
def pullEntry : Program (ℕ × (List ℕ × List ℕ)) ℕ (prodBitEncoding NB CE) NB :=
  (selectFramedListGetD NB 0).comp (((firstIndexFramedList NB).comp ((projectFirst NB CE).fanout
    ((projectFirst NL NL).comp (projectSecond NB CE)))).fanout ((projectSecond NL NL).comp (projectSecond NB CE)))

/-- **The pulled-back index list.** -/
def pullProgram : Program (List ℕ × List ℕ) (List ℕ) CE NL :=
  (mapFramedList pullEntry).comp ((attachRetainedToFramedList NB CE).comp
    (((rangeOf NB).comp (projectFirst NL NL)).fanout (Program.identity CE)))

/-- The pull program pulls natural indices along an order. -/
theorem pullProgram_run (ord y : List ℕ) : pullProgram.run (ord, y) = CheckTables.pullNat ord y := by
  simp only [pullProgram, Program.comp_run, Program.fanout_run, rangeOf_run, projectFirst_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map, CheckTables.pullNat]
  refine List.map_congr_left fun q _ => ?_
  simp [pullEntry, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

local notation "PB" => prodBitEncoding NB NB
local notation "C3" => prodBitEncoding NL (prodBitEncoding NL NL)

/-- `(i, (a, b)) ↦ (a_i, b_i)`. -/
def pairAt : Program (ℕ × (List ℕ × List ℕ)) (ℕ × ℕ) (prodBitEncoding NB CE) PB :=
  ((selectFramedListGetD NB 0).comp ((projectFirst NB CE).fanout ((projectFirst NL NL).comp (projectSecond NB CE)))).fanout
    ((selectFramedListGetD NB 0).comp ((projectFirst NB CE).fanout ((projectSecond NL NL).comp (projectSecond NB CE))))

/-- The pair program returns the entries at `i` of both lists. -/
@[simp] theorem pairAt_run (i : ℕ) (a b : List ℕ) : pairAt.run (i, (a, b)) = (a.getD i 0, b.getD i 0) := by
  simp [pairAt, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

section Tables

variable (oddKeys : List (ℕ × ℕ))

/-- The parity of the index list `b` on the word `a` at position `i`. -/
def parAt : Program (ℕ × (List ℕ × List ℕ)) Bool (prodBitEncoding NB CE) BB :=
  (memConst PB oddKeys).comp pairAt

/-- The parity program tests whether the pair of entries at `i` is an odd key. -/
@[simp] theorem parAt_run (i : ℕ) (a b : List ℕ) :
    (parAt oddKeys).run (i, (a, b)) = decide ((a.getD i 0, b.getD i 0) ∈ oddKeys) := by
  simp [parAt]

/-- The predicate of the Koszul count of a routing. -/
def routePred : Program ((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) Bool (prodBitEncoding PB C3) BB := by
  let I := prodBitEncoding PB C3
  let i : Program ((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) ℕ I NB := (projectFirst NB NB).comp (projectFirst PB C3)
  let j : Program ((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) ℕ I NB := (projectSecond NB NB).comp (projectFirst PB C3)
  let u : Program ((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) (List ℕ) I NL := (projectFirst NL CE).comp (projectSecond PB C3)
  let ord : Program ((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) (List ℕ) I NL :=
    (projectFirst NL NL).comp ((projectSecond NL CE).comp (projectSecond PB C3))
  let y : Program ((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) (List ℕ) I NL :=
    (projectSecond NL NL).comp ((projectSecond NL CE).comp (projectSecond PB C3))
  let oj := (selectFramedListGetD NB 0).comp (j.fanout ord)
  let oi := (selectFramedListGetD NB 0).comp (i.fanout ord)
  let pi := (parAt oddKeys).comp (i.fanout (u.fanout y))
  let pj := (parAt oddKeys).comp (j.fanout (u.fanout y))
  exact andBoolProgram.comp ((andBoolProgram.comp ((lessThan.comp (oj.fanout oi)).fanout pi)).fanout pj)

/-- The route predicate program tests an inversion of the order at `i, j` with both pairs odd. -/
theorem routePred_run (i j : ℕ) (u ord y : List ℕ) :
    (routePred oddKeys).run ((i, j), (u, (ord, y))) =
      (decide (ord.getD j 0 < ord.getD i 0) && decide ((u.getD i 0, y.getD i 0) ∈ oddKeys) &&
        decide ((u.getD j 0, y.getD j 0) ∈ oddKeys)) := by
  simp [routePred, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

/-- **The Koszul count of a routing.** -/
def routeProgram : Program (List ℕ × (List ℕ × List ℕ)) ℕ C3 NB :=
  (countWhere (routePred oddKeys)).comp
    (((pairsOf NB).comp ((projectFirst NL NL).comp (projectSecond NL CE))).fanout (Program.identity C3))

/-- The route program outputs the route count. -/
theorem routeProgram_run {K : Type} [Field K] (T : CheckTables K) (hk : T.oddKeys = oddKeys) (u ord y : List ℕ) :
    (routeProgram oddKeys).run (u, (ord, y)) = T.routeCount u ord y := by
  simp only [routeProgram, Program.comp_run, Program.fanout_run, pairsOf_run, projectFirst_run,
    projectSecond_run, countWhere_run, CheckTables.routeCount, CheckTables.par, hk]
  congr 1
  refine List.filter_congr fun q _ => ?_
  exact routePred_run oddKeys q.1 q.2 u ord y

/-- The predicate of a term of the count of the operator-coordinate sign (`second` selects `x'` at `j`). -/
def densPred (second : Bool) : Program ((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) Bool (prodBitEncoding PB C3) BB := by
  let I := prodBitEncoding PB C3
  let i : Program ((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) ℕ I NB := (projectFirst NB NB).comp (projectFirst PB C3)
  let j : Program ((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) ℕ I NB := (projectSecond NB NB).comp (projectFirst PB C3)
  let w : Program ((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) (List ℕ) I NL := (projectFirst NL CE).comp (projectSecond PB C3)
  let x : Program ((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) (List ℕ) I NL :=
    (projectFirst NL NL).comp ((projectSecond NL CE).comp (projectSecond PB C3))
  let x' : Program ((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) (List ℕ) I NL :=
    (projectSecond NL NL).comp ((projectSecond NL CE).comp (projectSecond PB C3))
  let pi := (parAt oddKeys).comp (i.fanout (w.fanout x'))
  let pj := (parAt oddKeys).comp (j.fanout (w.fanout (if second then x' else x)))
  exact andBoolProgram.comp (pi.fanout pj)

/-- The density predicate program tests that the relevant pairs at `i` and `j` are odd keys. -/
theorem densPred_run (second : Bool) (i j : ℕ) (w x x' : List ℕ) :
    (densPred oddKeys second).run ((i, j), (w, (x, x'))) =
      (decide ((w.getD i 0, x'.getD i 0) ∈ oddKeys) &&
        decide ((w.getD j 0, (if second then x' else x).getD j 0) ∈ oddKeys)) := by
  cases second <;> simp [densPred]

/-- **The count of the sign of the operator coordinates.** -/
def densityProgram : Program (List ℕ × (List ℕ × List ℕ)) ℕ C3 NB :=
  add.comp (((countWhere (densPred oddKeys false)).comp
      (((pairsOf NB).comp (projectFirst NL CE)).fanout (Program.identity C3))).fanout
    ((countWhere (densPred oddKeys true)).comp
      (((pairsOf NB).comp (projectFirst NL CE)).fanout (Program.identity C3))))

/-- The density program computes the density count of the checking tables. -/
theorem densityProgram_run {K : Type} [Field K] (T : CheckTables K) (hk : T.oddKeys = oddKeys) (w x x' : List ℕ) :
    (densityProgram oddKeys).run (w, (x, x')) = T.densityCount w x x' := by
  simp only [densityProgram, Program.comp_run, Program.fanout_run, pairsOf_run, projectFirst_run,
    countWhere_run, add_run, CheckTables.densityCount, CheckTables.par, hk, Program.identity_run]
  congr 2
  · refine List.filter_congr fun q _ => ?_
    exact densPred_run oddKeys false q.1 q.2 w x x'
  · refine List.filter_congr fun q _ => ?_
    exact densPred_run oddKeys true q.1 q.2 w x x'

end Tables

/-- Looking up `k` in the table `keys.map f` at the index of `k` gives `f k` when `k` is a key, and
    `d` otherwise. -/
alias table_lookup := SymPlGH.Evaluation.Odd.Record.TreeFold.lookup_table

section Field

open SymPlGH.Statement (Presentation)

variable {d : ℕ} (Q : Presentation d)

local notation "KB" => Q.bitEncoding
local notation "KeyE" => prodBitEncoding NB (prodBitEncoding NL NL)

/-- A generator entry from the fixed table. -/
def entryProgram (T : CheckTables Q.K) : Program (ℕ × (List ℕ × List ℕ)) Q.K KeyE KB :=
  fixedFiniteValueTableProgram KeyE KB T.entryKeys T.entryVal 0

/-- The entry program outputs the table entry. -/
theorem entryProgram_run (T : CheckTables Q.K) (key : ℕ × (List ℕ × List ℕ)) :
    (entryProgram Q T).run key = T.entry key := by
  rw [entryProgram, fixedFiniteValueTableProgram_run, table_lookup]
  rfl

/-- **The product of the generator entries at the blocks.** -/
def blockProgram (T : CheckTables Q.K) : Program (List ℕ × (List ℕ × (List ℕ × List ℕ))) Q.K
    (prodBitEncoding NL C3) KB := by
  let I := prodBitEncoding NL C3
  let sq : Program (List ℕ × (List ℕ × (List ℕ × List ℕ))) (List ℕ) I NL := projectFirst NL C3
  let ln : Program (List ℕ × (List ℕ × (List ℕ × List ℕ))) (List ℕ) I NL :=
    (projectFirst NL CE).comp (projectSecond NL C3)
  let x : Program (List ℕ × (List ℕ × (List ℕ × List ℕ))) (List ℕ) I NL :=
    (projectFirst NL NL).comp ((projectSecond NL CE).comp (projectSecond NL C3))
  let x' : Program (List ℕ × (List ℕ × (List ℕ × List ℕ))) (List ℕ) I NL :=
    (projectSecond NL NL).comp ((projectSecond NL CE).comp (projectSecond NL C3))
  let A := (splitLengthsFramedList NB).comp (ln.fanout x)
  let A' := (splitLengthsFramedList NB).comp (ln.fanout x')
  let Z := (zipFramedListsWithDefault NL NL []).comp (A.fanout A')
  let Z2 := (zipFramedListsWithDefault NB CE ([], [])).comp (sq.fanout Z)
  exact Q.fieldListProduct.comp ((mapFramedList (entryProgram Q T)).comp Z2)

/-- The block program outputs the product of the block entries. -/
theorem blockProgram_run (T : CheckTables Q.K) (sq ln x x' : List ℕ) (hl : ln.length = sq.length) :
    (blockProgram Q T).run (sq, (ln, (x, x'))) =
      ((sq.zip ((ln.splitLengths x).zip (ln.splitLengths x'))).map T.entry).prod := by
  simp only [blockProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    splitLengthsFramedList_run, Presentation.fieldListProduct_run, mapFramedList_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (by simpa using hl.symm),
    zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (by simp)]
  congr 1
  exact List.map_congr_left fun key _ => entryProgram_run Q T key

/-- The sign of a count: `-1` for odd counts. -/
def signProgram : Program ℕ Q.K NB KB :=
  (selectByBool KB).comp (parity.fanout ((constant NB KB (-1)).fanout (constant NB KB 1)))

/-- The sign program outputs the sign of the parity of `m`. -/
theorem signProgram_run (m : ℕ) : (signProgram Q).run m = if m % 2 = 1 then -1 else 1 := by
  simp [signProgram]

/-- `(a, Ls) ↦ Ls.map (a :: ·)`. -/
def consEach : Program (ℕ × List (List ℕ)) (List (List ℕ)) (prodBitEncoding NB NLL) NLL :=
  (mapFramedList ((consFramedList NB).comp ((projectSecond NL NB).fanout (projectFirst NL NB)))).comp
    ((attachRetainedToFramedList NL NB).comp ((projectSecond NB NLL).fanout (projectFirst NB NLL)))

/-- The program prepends `a` to every list. -/
@[simp] theorem consEach_run (a : ℕ) (Ls : List (List ℕ)) : consEach.run (a, Ls) = Ls.map (a :: ·) := by
  simp [consEach]

/-- **The exponent lists** of length `t` with entries at most the length of the input list, in
lexicographic order. -/
def expListsProgram : ℕ → Program (List ℕ) (List (List ℕ)) NL NLL
  | 0 => constant NL NLL [[]]
  | t + 1 => (flattenFramedList NL).comp ((mapFramedList consEach).comp
      ((attachRetainedToFramedList NB NLL).comp
        (((framedPrefixRangeSucc NB).comp ((lengthFramedList NB).fanout (Program.identity NL))).fanout
          (expListsProgram t))))

/-- The exponent lists program outputs the exponent vectors. -/
theorem expListsProgram_run : ∀ (t : ℕ) (u : List ℕ),
    (expListsProgram t).run u = (expVectors u.length t).map List.ofFn
  | 0, _ => by simp [expListsProgram, expVectors]
  | t + 1, u => by
    simp only [expListsProgram, Program.comp_run, Program.fanout_run, framedPrefixRangeSucc_run,
      lengthFramedList_run, Program.identity_run, min_self, expListsProgram_run t u,
      attachRetainedToFramedList_run, mapFramedList_run, List.map_map, flattenFramedList_run, expVectors,
      List.map_flatMap, ← List.range_succ]
    rw [List.flatMap_def]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply, consEach_run, List.map_map]
    refine List.map_congr_left fun f _ => ?_
    simp [List.ofFn_succ]

/-- The exponent vectors are bounded by `N`. -/
theorem mem_expVectors : ∀ {N t : ℕ} {n : Fin t → ℕ}, n ∈ expVectors N t → ∀ i, n i ≤ N
  | _, 0, _, _, i => i.elim0
  | N, t + 1, n, h, i => by
    simp only [expVectors, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨a, ha, f, hf, rfl⟩ := h
    refine Fin.cases ?_ (fun i => ?_) i
    · simp; omega
    · simpa using mem_expVectors hf i

local notation "IE" => prodBitEncoding NL C3
local notation "ME" => prodBitEncoding NL IE

/-- **The checking entry of one member** from the exponent list and the input lists. -/
def memberProgram (T : CheckTables Q.K) (sw : List ℕ) :
    Program (List ℕ × (List ℕ × (List ℕ × (List ℕ × List ℕ)))) Q.K ME KB := by
  let ks : Program (List ℕ × (List ℕ × (List ℕ × (List ℕ × List ℕ)))) (List ℕ) ME NL := projectFirst NL IE
  let u : Program (List ℕ × (List ℕ × (List ℕ × (List ℕ × List ℕ)))) (List ℕ) ME NL :=
    (projectFirst NL C3).comp (projectSecond NL IE)
  let cl : Program (List ℕ × (List ℕ × (List ℕ × (List ℕ × List ℕ)))) (List ℕ) ME NL :=
    (projectFirst NL CE).comp ((projectSecond NL C3).comp (projectSecond NL IE))
  let s : Program (List ℕ × (List ℕ × (List ℕ × (List ℕ × List ℕ)))) (List ℕ) ME NL :=
    (projectFirst NL NL).comp ((projectSecond NL CE).comp ((projectSecond NL C3).comp (projectSecond NL IE)))
  let s' : Program (List ℕ × (List ℕ × (List ℕ × (List ℕ × List ℕ)))) (List ℕ) ME NL :=
    (projectSecond NL NL).comp ((projectSecond NL CE).comp ((projectSecond NL C3).comp (projectSecond NL IE)))
  let sq := seqProgram.comp (ks.fanout u)
  let col := (flatTable T.gCol).comp sq
  let wW := (flatTable T.gWord).comp sq
  let ln := (lensTable T.gWord).comp sq
  let ok := (countsOkProgram T.codes).comp (col.fanout cl)
  let ord := (ordProgram sw).comp (col.fanout cl)
  let xs := pullProgram.comp (ord.fanout s)
  let xs' := pullProgram.comp (ord.fanout s')
  let r := add.comp (((routeProgram T.oddKeys).comp (u.fanout (ord.fanout s))).fanout
    ((routeProgram T.oddKeys).comp (u.fanout (ord.fanout s'))))
  let cnt := add.comp (r.fanout ((densityProgram T.oddKeys).comp (wW.fanout (xs.fanout xs'))))
  let val := Q.multiplicationProgram.comp (((signProgram Q).comp cnt).fanout
    ((blockProgram Q T).comp (sq.fanout (ln.fanout (xs.fanout xs')))))
  exact (selectByBool KB).comp (ok.fanout (val.fanout (constant ME KB 0)))

/-- The member program outputs the natural checking entry. -/
theorem memberProgram_run (T : CheckTables Q.K) (sw ks u cl s s' : List ℕ) (hks : ks.length = T.gWord.length)
    (hk : ∀ k ∈ ks, k ≤ u.length) :
    (memberProgram Q T sw).run (ks, (u, (cl, (s, s')))) = T.checkNat sw u cl s s' ks := by
  have hseq : seqProgram.run (ks, u) = T.seq ks := by rw [seqProgram_run _ _ hk, CheckTables.seq, hks]
  have hl : ((T.seq ks).map fun i => (T.gWord.getD i []).length).length = (T.seq ks).length := by simp
  simp only [memberProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, hseq,
    flatTable_run, lensTable_run, countsOkProgram_run, ordProgram_run, pullProgram_run,
    routeProgram_run T.oddKeys T rfl, densityProgram_run T.oddKeys T rfl, add_run, signProgram_run,
    blockProgram_run Q T _ _ _ _ hl, Presentation.multiplicationProgram_run, selectByBool_run, constant_run]
  rfl

/-- **The checking entries of all members** in the order of the exponent lists `ks` and the swapped
class lists `sws`. -/
def entriesProgram (T : CheckTables Q.K) (sws : List (List ℕ)) (t : ℕ) :
    Program (List ℕ × (List ℕ × (List ℕ × List ℕ))) (List Q.K) IE (listBitEncoding KB) :=
  (flattenFramedList KB).comp ((mapFramedList (listFixedPrograms ME KB (sws.map (memberProgram Q T)))).comp
    ((attachRetainedToFramedList NL IE).comp
      (((expListsProgram t).comp (projectFirst NL C3)).fanout (Program.identity IE))))

/-- The entries program outputs all checking entries
    (Lemma 15.24). -/
theorem entriesProgram_run (T : CheckTables Q.K) (sws : List (List ℕ)) (t : ℕ)
    (inp : List ℕ × (List ℕ × (List ℕ × List ℕ))) :
    (entriesProgram Q T sws t).run inp =
      ((expVectors inp.1.length t).map List.ofFn).flatMap fun ks =>
        sws.map fun sw => (memberProgram Q T sw).run (ks, inp) := by
  simp only [entriesProgram, Program.comp_run, Program.fanout_run, projectFirst_run, Program.identity_run,
    expListsProgram_run, attachRetainedToFramedList_run, mapFramedList_run, flattenFramedList_run,
    List.map_map, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun n _ => ?_
  simp [listFixedPrograms_run, List.map_map]

end Field

end CheckProgram

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {V : VerificationData R laws} {P : PhaseRecipe R laws}

/-- **The checking entries of the canonical family as a program** (Lemma 15.24):
from the word of pieces, the class codes and the two index lists, one polynomial-time program prints the
checking entries of all members of the canonical family at `(s, s')`, in the order of `familyIndex`. -/
theorem exists_checkEntriesProgram (D : RealizationData V P) {C : Type} [Fintype C] [DecidableEq C]
    {letterOf : C → Fin V.pieces} (gens : List (V.ColouredGen C letterOf))
    (hgens : ∀ g ∈ gens, g.state.1 ∈ D.dom [] g.word) (code : C → ℕ) (hcode : Function.Injective code)
    (bs : List (C → Bool)) :
    ∃ prog : Program (List ℕ × List ℕ × List ℕ × List ℕ) (List P.L'.K)
        (prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding (listBitEncoding natBitEncoding)
          (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding))))
        (listBitEncoding P.L'.toValueCodecPresentation.bitEncoding),
      ∀ (U : List (Fin V.pieces)) (cls : Fin U.length → C) (_hcls : ∀ i, letterOf (cls i) = U.get i)
        (s s' : WordIdx V.spin U),
        prog.run (U.map Fin.val, List.ofFn (fun i => code (cls i)), wordIdxNats s, wordIdxNats s') =
          (familyIndex gens.length U.length bs).map fun nb =>
            checkEntry D.toPhaseRealization gens U cls nb s s' := by
  refine ⟨CheckProgram.entriesProgram P.L'.toValueCodecPresentation
    (checkTablesOf D.toPhaseRealization gens code) (bs.map (swCodes code)) gens.length,
    fun U cls hcls s s' => ?_⟩
  refine (CheckProgram.entriesProgram_run _ _ _ _ _).trans ?_
  simp only [List.length_map]
  unfold familyIndex
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun n hn => ?_
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply]
  refine (CheckProgram.memberProgram_run _ _ _ _ _ _ _ _ (by simp [checkTablesOf])
      (fun k hk => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
        simpa using CheckProgram.mem_expVectors hn i)).trans ?_
  rw [checkEntry_eq_checkNat D gens hgens code hcode U cls hcls (n, b) s s', List.map_ofFn]
  rfl

end SymPlGH.Evaluation.Odd.Record
