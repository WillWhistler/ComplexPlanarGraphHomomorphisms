module

public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Finite

/-!
# Programs for local list edits

Costed programs of the structured interface for edits of a framed list at given positions:

* `swapAtDefault`, `swapAtProgram`: exchange the entries at `i` and `i + 1` (no change when
  `i + 1` is not a position);
* `eraseTwoProgram`: remove the entries at `i` and `i + 1`;
* `firstOtherIndex`, `firstOtherIndexProgram`: the first position other than `j` whose key
  agrees with the key at `j`, or `j` when there is none.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.ListEdit

open SymPlGH.Complexity.Structured

variable {α : Type}

/-- Exchange the entries at `i` and `i + 1`, when both exist. -/
def swapAtDefault (w : List α) (i : ℕ) (z : α) : List α :=
  w.mapIdx fun k e => if i + 1 < w.length then
    (if k = i then w.getD (i + 1) z else if k = i + 1 then w.getD i z else e) else e

/-- The client of the swap: the retained position, test, and two entries. -/
def swapClient (encoding : BitEncoding α) :
    Program ((ℕ × (Bool × (α × α))) × (ℕ × α)) α
      (prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding boolBitEncoding
        (prodBitEncoding encoding encoding))) (prodBitEncoding natBitEncoding encoding)) encoding := by
  let R := prodBitEncoding natBitEncoding (prodBitEncoding boolBitEncoding
    (prodBitEncoding encoding encoding))
  let E := prodBitEncoding natBitEncoding encoding
  let ret := projectFirst R E
  let ent := projectSecond R E
  let i := (projectFirst natBitEncoding _).comp ret
  let ok := (projectFirst boolBitEncoding _).comp ((projectSecond natBitEncoding _).comp ret)
  let xy := (projectSecond boolBitEncoding _).comp ((projectSecond natBitEncoding _).comp ret)
  let x := (projectFirst encoding encoding).comp xy
  let y := (projectSecond encoding encoding).comp xy
  let k := (projectFirst natBitEncoding encoding).comp ent
  let e := (projectSecond natBitEncoding encoding).comp ent
  let atI := equal.comp (k.fanout i)
  let atI1 := equal.comp (k.fanout (successor.comp i))
  let inner := (selectByBool encoding).comp (atI.fanout (y.fanout
    ((selectByBool encoding).comp (atI1.fanout (x.fanout e)))))
  exact (selectByBool encoding).comp (ok.fanout (inner.fanout e))

/-- The swap client exchanges the entries at positions `i` and `i + 1` when `ok` holds and leaves
    the list unchanged otherwise. -/
theorem swapClient_run (encoding : BitEncoding α) (i : ℕ) (ok : Bool) (x y : α) (k : ℕ) (e : α) :
    (swapClient encoding).run ((i, (ok, (x, y))), (k, e)) =
      if ok then (if k = i then y else if k = i + 1 then x else e) else e := by
  simp [swapClient]

/-- **Exchange of two adjacent entries.** -/
def swapAtProgram (encoding : BitEncoding α) (z : α) :
    Program (ℕ × List α) (List α) (prodBitEncoding natBitEncoding (listBitEncoding encoding))
      (listBitEncoding encoding) := by
  let I := prodBitEncoding natBitEncoding (listBitEncoding encoding)
  let i := projectFirst natBitEncoding (listBitEncoding encoding)
  let w := projectSecond natBitEncoding (listBitEncoding encoding)
  let ok := lessThan.comp ((successor.comp i).fanout ((lengthFramedList encoding).comp w))
  let x := (selectFramedListGetD encoding z).comp (i.fanout w)
  let y := (selectFramedListGetD encoding z).comp ((successor.comp i).fanout w)
  let ret : Program _ _ I _ := i.fanout (ok.fanout (x.fanout y))
  exact (indexedRetainedWordRow (swapClient encoding)).comp (ret.fanout w)

/-- The swap program exchanges two adjacent entries at position `i`. -/
theorem swapAtProgram_run (encoding : BitEncoding α) (z : α) (i : ℕ) (w : List α) :
    (swapAtProgram encoding z).run (i, w) = swapAtDefault w i z := by
  simp only [swapAtProgram, Program.comp_run, Program.fanout_run, indexedRetainedWordRow_run,
    projectFirst_run, projectSecond_run, lessThan_run, successor_run, lengthFramedList_run,
    selectFramedListGetD_run, swapAtDefault]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp [swapClient_run, List.getD_eq_getElem?_getD]

/-- **Removal of two adjacent entries.** -/
def eraseTwoProgram (encoding : BitEncoding α) :
    Program (ℕ × List α) (List α) (prodBitEncoding natBitEncoding (listBitEncoding encoding))
      (listBitEncoding encoding) := by
  let i := projectFirst natBitEncoding (listBitEncoding encoding)
  let w := projectSecond natBitEncoding (listBitEncoding encoding)
  let i2 := successor.comp (successor.comp i)
  exact (appendFramedList encoding).comp (((takeFramedList encoding).comp (i.fanout w)).fanout
    ((dropVariableFramedList encoding).comp (i2.fanout w)))

/-- The erase program removes two adjacent entries at position `i`. -/
theorem eraseTwoProgram_run (encoding : BitEncoding α) (i : ℕ) (w : List α) :
    (eraseTwoProgram encoding).run (i, w) = w.take i ++ w.drop (i + 2) := by
  simp [eraseTwoProgram]

/-- The first position other than `j` whose key equals the key at `j`, or `j` if there is none. -/
def firstOtherIndex (keys : List ℕ) (j : ℕ) : ℕ :=
  let bs := keys.mapIdx fun k x => decide (k ≠ j ∧ x = keys.getD j 0)
  if bs.idxOf true < keys.length then bs.idxOf true else j

/-- The first other index, when it differs from `j`, is a valid index carrying the same key. -/
theorem firstOtherIndex_spec {keys : List ℕ} {j r : ℕ} (h : firstOtherIndex keys j = r) (hr : r ≠ j) :
    r < keys.length ∧ keys.getD r 0 = keys.getD j 0 := by
  unfold firstOtherIndex at h
  simp only at h
  split_ifs at h with hlt
  · subst h
    have hlt' : (keys.mapIdx fun k x => decide (k ≠ j ∧ x = keys.getD j 0)).idxOf true <
        (keys.mapIdx fun k x => decide (k ≠ j ∧ x = keys.getD j 0)).length := by simpa using hlt
    have hget := List.getElem_idxOf hlt'
    simp only [List.getElem_mapIdx, decide_eq_true_eq] at hget
    refine ⟨hlt, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact hget.2
  · exact absurd h.symm hr

/-- If `q` is the only index other than `j` that carries the key at `j`, then the first other index
    of `j` is `q`. -/
theorem firstOtherIndex_unique {keys : List ℕ} {j q : ℕ} (hq : q < keys.length) (hqj : q ≠ j)
    (hkey : keys.getD q 0 = keys.getD j 0)
    (huniq : ∀ k < keys.length, k ≠ j → keys.getD k 0 = keys.getD j 0 → k = q) :
    firstOtherIndex keys j = q := by
  have hmem : true ∈ keys.mapIdx fun k x => decide (k ≠ j ∧ x = keys.getD j 0) := by
    rw [List.mem_iff_getElem]
    refine ⟨q, by simpa using hq, ?_⟩
    simp only [List.getElem_mapIdx, decide_eq_true_eq]
    refine ⟨hqj, ?_⟩
    have e : keys[q] = keys.getD q 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
    exact e.trans hkey
  have hlt := List.idxOf_lt_length_iff.mpr hmem
  have hlen : (keys.mapIdx fun k x => decide (k ≠ j ∧ x = keys.getD j 0)).idxOf true <
      keys.length := by simpa using hlt
  have hne : firstOtherIndex keys j ≠ j := by
    unfold firstOtherIndex
    simp only [hlen, ↓reduceIte]
    intro he
    have hget := List.getElem_idxOf hlt
    simp only [List.getElem_mapIdx, decide_eq_true_eq] at hget
    exact hget.1 he
  obtain ⟨h1, h2⟩ := firstOtherIndex_spec rfl hne
  exact huniq _ h1 hne h2

/-- The client of the key test: retained position and key, current position and key. -/
def otherKeyClient : Program ((ℕ × ℕ) × (ℕ × ℕ)) Bool
    (prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
      (prodBitEncoding natBitEncoding natBitEncoding)) boolBitEncoding := by
  let NN := prodBitEncoding natBitEncoding natBitEncoding
  let ret := projectFirst NN NN
  let ent := projectSecond NN NN
  let same := equal.comp (((projectFirst natBitEncoding natBitEncoding).comp ent).fanout
    ((projectFirst natBitEncoding natBitEncoding).comp ret))
  let key := equal.comp (((projectSecond natBitEncoding natBitEncoding).comp ent).fanout
    ((projectSecond natBitEncoding natBitEncoding).comp ret))
  exact (ofFiniteDomain (prodBitEncoding boolBitEncoding boolBitEncoding) boolBitEncoding
    (fun p : Bool × Bool => !p.1 && p.2)).comp (same.fanout key)

/-- The other-key client tests whether the key differs from `j` and the value equals `x`. -/
theorem otherKeyClient_run (j x k y : ℕ) :
    otherKeyClient.run ((j, x), (k, y)) = decide (k ≠ j ∧ y = x) := by
  simp [otherKeyClient]

/-- **The first other position with the same key.** -/
def firstOtherIndexProgram :
    Program (ℕ × List ℕ) ℕ (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
      natBitEncoding := by
  let j := projectFirst natBitEncoding (listBitEncoding natBitEncoding)
  let w := projectSecond natBitEncoding (listBitEncoding natBitEncoding)
  let kj := (selectFramedListGetD natBitEncoding 0).comp (j.fanout w)
  let bs := (indexedRetainedWordRow otherKeyClient).comp ((j.fanout kj).fanout w)
  let idx := (firstIndexFramedList boolBitEncoding).comp
    ((constant (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)) boolBitEncoding
      true).fanout bs)
  let ok := lessThan.comp (idx.fanout ((lengthFramedList natBitEncoding).comp w))
  exact (selectByBool natBitEncoding).comp (ok.fanout (idx.fanout j))

/-- The first-other-index program computes `firstOtherIndex`. -/
theorem firstOtherIndexProgram_run (j : ℕ) (w : List ℕ) :
    firstOtherIndexProgram.run (j, w) = firstOtherIndex w j := by
  simp only [firstOtherIndexProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, selectFramedListGetD_run, indexedRetainedWordRow_run, otherKeyClient_run,
    firstIndexFramedList_run, constant_run, lessThan_run, lengthFramedList_run, selectByBool_run,
    firstOtherIndex, List.getD_eq_getElem?_getD]
  simp

end SymPlGH.Algorithm.ListEdit
