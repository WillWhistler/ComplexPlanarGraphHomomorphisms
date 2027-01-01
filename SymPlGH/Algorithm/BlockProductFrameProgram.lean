module

public import SymPlGH.Algorithm.BlockProductFrame
public import SymPlGH.Problem.Record.RecordProductFrame
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Encoding.FinListUniformSize

/-!
# The frame of a product over interleaved blocks as a costed program

`blockFrameProgram` prints, from the coordinate markers and the blocks (positions and listed
members), the frame `blockRows` of `BlockProductFrame` in the record-frame code of the cap rule;
`blockFrameProgram_for`: it is a `RecordFrameFor` of the product relation when the blocks
partition the coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algorithm.BlockFrame

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record

variable {d : ℕ} [NeZero d]

abbrev BlockProductFrameProgram.FB (d : ℕ) := finBitEncoding d
open BlockProductFrameProgram
abbrev BlockProductFrameProgram.RowB (d : ℕ) := listBitEncoding (finBitEncoding d)
abbrev PosB := listBitEncoding natBitEncoding
abbrev BlockB (d : ℕ) := prodBitEncoding PosB (listBitEncoding (RowB d))

/-- One entry of `setBlock`. -/
def setBlockClient : Program ((List ℕ × List (Fin d)) × (ℕ × Fin d)) (Fin d)
    (prodBitEncoding (prodBitEncoding PosB (RowB d)) (prodBitEncoding natBitEncoding (FB d))) (FB d) := by
  let R := prodBitEncoding PosB (RowB d)
  let E := prodBitEncoding natBitEncoding (FB d)
  let pos := (projectFirst PosB (RowB d)).comp (projectFirst R E)
  let vals := (projectSecond PosB (RowB d)).comp (projectFirst R E)
  let k := (projectFirst natBitEncoding (FB d)).comp (projectSecond R E)
  let x := (projectSecond natBitEncoding (FB d)).comp (projectSecond R E)
  let idx := (firstIndexFramedList natBitEncoding).comp (k.fanout pos)
  let c1 := lessThan.comp (idx.fanout ((lengthFramedList natBitEncoding).comp pos))
  let c2 := lessThan.comp (idx.fanout ((lengthFramedList (FB d)).comp vals))
  let both := andBoolProgram.comp (c1.fanout c2)
  let v := (selectFramedListGetD (FB d) 0).comp (idx.fanout vals)
  exact (selectByBool (FB d)).comp (both.fanout (v.fanout x))

/-- The block-writing client returns, for position `k`, the block value at the index of `k` in
    `pos` when `k` occurs in `pos`, and `x` otherwise. -/
theorem setBlockClient_run (pos : List ℕ) (vals : List (Fin d)) (k : ℕ) (x : Fin d) :
    setBlockClient.run ((pos, vals), (k, x)) =
      if pos.idxOf k < pos.length then vals.getD (pos.idxOf k) x else x := by
  simp only [setBlockClient, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    firstIndexFramedList_run, lessThan_run, lengthFramedList_run, andBoolProgram_run,
    selectFramedListGetD_run, selectByBool_run]
  by_cases h1 : pos.idxOf k < pos.length <;> by_cases h2 : pos.idxOf k < vals.length <;>
    simp [h1, h2, List.getD_eq_getElem?_getD]

/-- **`setBlock` as a program.** -/
def setBlockProgram : Program ((List ℕ × List (Fin d)) × List (Fin d)) (List (Fin d))
    (prodBitEncoding (prodBitEncoding PosB (RowB d)) (RowB d)) (RowB d) :=
  indexedRetainedWordRow setBlockClient

/-- The block-writing program writes the values of a block into a row. -/
theorem setBlockProgram_run (pos : List ℕ) (vals row : List (Fin d)) :
    setBlockProgram.run ((pos, vals), row) = setBlock row pos vals := by
  simp [setBlockProgram, setBlock, setBlockClient_run]

/-- One step of the base row. -/
def baseStep : Program (List (Fin d) × (List ℕ × List (List (Fin d)))) (List (Fin d))
    (prodBitEncoding (RowB d) (BlockB d)) (RowB d) := by
  let row := projectFirst (RowB d) (BlockB d)
  let b := projectSecond (RowB d) (BlockB d)
  let pos := (projectFirst PosB (listBitEncoding (RowB d))).comp b
  let locs := (projectSecond PosB (listBitEncoding (RowB d))).comp b
  let head := (selectFramedListGetD (RowB d) []).comp
    ((constant (prodBitEncoding (RowB d) (BlockB d)) natBitEncoding 0).fanout locs)
  exact setBlockProgram.comp ((pos.fanout head).fanout row)

/-- The base step writes the first values of a block into the row. -/
theorem baseStep_run (row : List (Fin d)) (b : List ℕ × List (List (Fin d))) :
    baseStep.run (row, b) = setBlock row b.1 (b.2.headD []) := by
  simp only [baseStep, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, selectFramedListGetD_run, setBlockProgram_run]
  congr 1
  cases b.2 <;> rfl

/-- The bit size of an encoded list is `2 * (s + 1)`, where `s` is the sum over its entries of
    their sizes plus one. -/
theorem listSize_eq {α : Type} (enc : BitEncoding α) (L : List α) :
    (listBitEncoding enc).size L = 2 * ((L.map fun x => enc.size x + 1).sum + 1) := by
  rw [listBitEncoding_size]
  congr 1
  induction L with
  | nil => rfl
  | cons x L ih => simp only [listEncodingTokenCount, List.map_cons, List.sum_cons, ih]; omega

/-- The encoding size of a row is linear in its length. -/
theorem rowSize_le (row : List (Fin d)) :
    (RowB d).size row ≤ 2 * (row.length * (finBitEncodingUniformBound d + 1) + 1) := by
  rw [listSize_eq]
  have : (row.map fun x => (finBitEncoding d).size x + 1).sum ≤
      row.length * (finBitEncodingUniformBound d + 1) := by
    induction row with
    | nil => simp
    | cons x L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := finBitEncoding_size_le_uniformBound d x
      nlinarith
  omega

/-- The length of a row is at most its encoded size. -/
theorem length_le_rowSize (row : List (Fin d)) : row.length ≤ (RowB d).size row := by
  rw [listSize_eq]
  have : row.length ≤ (row.map fun x => (finBitEncoding d).size x + 1).sum := by
    induction row with
    | nil => simp
    | cons x L ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  omega

/-- Iterating the base step over consumed blocks keeps the row length. -/
theorem baseStep_iterate (initial : List (Fin d)) (consumed : List (List ℕ × List (List (Fin d)))) :
    (stateAfter baseStep.run initial consumed).length = initial.length := by
  induction consumed generalizing initial with
  | nil => rfl
  | cons b rest ih =>
    simp only [stateAfter, List.foldl_cons] at ih ⊢
    rw [ih, baseStep_run, length_setBlock]

/-- The intermediate states of the base step satisfy a polynomial size bound. -/
theorem baseStep_prefixBound :
    IntermediateStateSizeBound (RowB d) (BlockB d) baseStep.run
      (monomialMajorant (2 * finBitEncodingUniformBound d + 4) 1) := by
  intro initial entries consumed remaining _
  have h1 := rowSize_le (stateAfter baseStep.run initial consumed)
  rw [baseStep_iterate] at h1
  have h2 := length_le_rowSize initial
  rw [monomialMajorant_eval, pow_one, show (inputEncoding (RowB d) (BlockB d)).size (initial, entries) =
    2 * (RowB d).size initial + 1 + (listBitEncoding (BlockB d)).size entries from prodBitEncoding_size _ _ _]
  nlinarith

/-- **The base row** as a program. -/
def baseRowFold : Program (List (Fin d) × List (List ℕ × List (List (Fin d)))) (List (Fin d))
    (inputEncoding (RowB d) (BlockB d)) (RowB d) :=
  threadedListFold (RowB d) (BlockB d) baseStep _ 1 baseStep_prefixBound

/-- The base row fold writes all blocks into the row. -/
theorem baseRowFold_run (row : List (Fin d)) (blocks : List (List ℕ × List (List (Fin d)))) :
    baseRowFold.run (row, blocks) = blocks.foldl (fun row b => setBlock row b.1 (b.2.headD [])) row := by
  rw [baseRowFold, threadedListFold_run, foldWords_eq_stateAfter]
  induction blocks generalizing row with
  | nil => rfl
  | cons b rest ih =>
    simp only [stateAfter, List.foldl_cons] at ih ⊢
    rw [baseStep_run]
    exact ih _

/-- The rows of one block. -/
def blockClient : Program (List (Fin d) × (List ℕ × List (List (Fin d)))) (List (List (Fin d)))
    (prodBitEncoding (RowB d) (BlockB d)) (listBitEncoding (RowB d)) := by
  let base := projectFirst (RowB d) (BlockB d)
  let b := projectSecond (RowB d) (BlockB d)
  let pos := (projectFirst PosB (listBitEncoding (RowB d))).comp b
  let locs := (projectSecond PosB (listBitEncoding (RowB d))).comp b
  let inner : Program ((List ℕ × List (Fin d)) × List (Fin d)) (List (Fin d))
      (prodBitEncoding (prodBitEncoding PosB (RowB d)) (RowB d)) (RowB d) :=
    setBlockProgram.comp ((((projectFirst PosB (RowB d)).comp (projectFirst _ _)).fanout
      (projectSecond _ _)).fanout ((projectSecond PosB (RowB d)).comp (projectFirst _ _)))
  exact (retainedWordRow inner).comp ((pos.fanout base).fanout locs)

/-- The block client lists the rows obtained by writing each value list of a block into the base
    row. -/
theorem blockClient_run (base : List (Fin d)) (b : List ℕ × List (List (Fin d))) :
    blockClient.run (base, b) = b.2.map fun loc => setBlock base b.1 loc := by
  simp [blockClient, setBlockProgram_run]

/-- **The frame of a product over blocks**, in record-frame code. -/
def blockFrameProgram : Program (List Unit × List (List ℕ × List (List (Fin d)))) (RecordFrameCode d)
    (prodBitEncoding (listBitEncoding unitBitEncoding) (listBitEncoding (BlockB d))) (recordFrameCodeBits d) := by
  let I := prodBitEncoding (listBitEncoding unitBitEncoding) (listBitEncoding (BlockB d))
  let markers := projectFirst (listBitEncoding unitBitEncoding) (listBitEncoding (BlockB d))
  let blocks := projectSecond (listBitEncoding unitBitEncoding) (listBitEncoding (BlockB d))
  let zero := (mapFramedList (constant unitBitEncoding (FB d) 0)).comp markers
  let base := baseRowFold.comp (zero.fanout blocks)
  let rows := (flattenFramedList (RowB d)).comp ((retainedWordRow blockClient).comp (base.fanout blocks))
  let nonempty := (mapFramedList (lessThan.comp ((constant (BlockB d) natBitEncoding 0).fanout
    ((lengthFramedList (RowB d)).comp (projectSecond PosB (listBitEncoding (RowB d))))))).comp blocks
  let ok := allBoolFramedListProgram.comp nonempty
  let all := (consFramedList (RowB d)).comp (base.fanout rows)
  exact markers.fanout ((selectByBool (listBitEncoding (RowB d))).comp
    (ok.fanout (all.fanout (constant I (listBitEncoding (RowB d)) []))))

/-- The test that all blocks have nonempty value lists equals the conjunction, folded over the
    blocks, of the tests that their value lists have positive length. -/
theorem all_nonempty_iff (blocks : List (List ℕ × List (List (Fin d)))) :
    blocks.all (fun b => !b.2.isEmpty) = (blocks.map fun b => decide (0 < b.2.length)).foldl
      (fun a v => a && v) true := by
  have key : ∀ (l : List (List ℕ × List (List (Fin d)))) (a : Bool),
      (l.map fun b => decide (0 < b.2.length)).foldl (fun a v => a && v) a =
        (a && l.all (fun b => !b.2.isEmpty)) := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons b l ih =>
      intro a
      simp only [List.map_cons, List.foldl_cons, ih, List.all_cons]
      cases b.2 <;> simp
  rw [key]; simp

/-- The block frame program computes the block product frame. -/
theorem blockFrameProgram_run (markers : List Unit) (blocks : List (List ℕ × List (List (Fin d)))) :
    blockFrameProgram.run (markers, blocks) = (markers, blockRows blocks markers.length) := by
  have e1 : (constant unitBitEncoding (FB d) (0 : Fin d)).run = fun _ => 0 := funext fun _ => rfl
  have e2 : (lessThan.comp ((constant (BlockB d) natBitEncoding 0).fanout
      ((lengthFramedList (RowB d)).comp (projectSecond PosB (listBitEncoding (RowB d)))))).run =
      fun b : List ℕ × List (List (Fin d)) => decide (0 < b.2.length) := funext fun b => by simp
  simp only [blockFrameProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, mapFramedList_run, baseRowFold_run, retainedWordRow_run,
    blockClient_run, flattenFramedList_run, consFramedList_run, allBoolFramedListProgram_run,
    selectByBool_run, e1, e2]
  congr 1
  rw [blockRows, all_nonempty_iff]
  have hz : (markers.map fun _ => (0 : Fin d)) = List.replicate markers.length 0 := by
    simp [List.map_const']
  simp only [hz, baseRow, List.flatMap]
  rfl

/-- **The program prints a frame of the product relation.** -/
theorem blockFrameProgram_for (markers : List Unit) (blocks : List (List ℕ × List (List (Fin d))))
    (h : Partition blocks markers.length) :
    RecordFrameFor (BlockRel blocks (n := markers.length)) (blockFrameProgram.run (markers, blocks)) := by
  rw [blockFrameProgram_run]
  refine ⟨rfl, fun row hrow => ?_, blockRows_isFrame h⟩
  unfold blockRows at hrow
  split_ifs at hrow
  · rcases List.mem_cons.mp hrow with h1 | h1
    · rw [h1, length_baseRow]
    · obtain ⟨b, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨loc, _, rfl⟩ := List.mem_map.mp h2
      rw [length_setBlock, length_baseRow]
  · simp at hrow

end SymPlGH.Algorithm.BlockFrame
