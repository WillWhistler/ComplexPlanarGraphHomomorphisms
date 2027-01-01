module

public import SymPlGH.Problem.PresentationPfaffianSwapMachine
public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentSwapCoPrefix
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid adjacent coordinate swap on full witness rows

The generic physical list-swap machine was built for Pfaffian
relabelling. This wrapper maps it over a framed list of complete
relation witnesses, retaining the two numeric positions as an
encoded context. The semantic theorem below interprets each output
as a tuple in the swapped relation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev CaiChenAdjacentRowSwapProgram.F (d : ℕ) := finBitEncoding d
open CaiChenAdjacentRowSwapProgram
abbrev CaiChenAdjacentRowSwapProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev CaiChenAdjacentRowSwapProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev CaiChenAdjacentRowSwapProgram.Indices :=
  prodBitEncoding natBitEncoding natBitEncoding
abbrev CaiChenAdjacentRowSwapProgram.Input (d : ℕ) :=
  prodBitEncoding (Rows d) Indices

/-- Physically swap two coordinates in every supplied row. The
underlying total numeric swap handles short rows and out-of-range
indices without introducing an unpriced loop. -/
noncomputable def adjacentSwapRowsProgram
    (d : ℕ) (default : Fin d) :
    Program
      (List (List (Fin d)) × (ℕ × ℕ))
      (List (List (Fin d)))
      (Input d) (Rows d) := by
  let In := Input d
  let N2 := Indices
  let R := Row d
  let Rs := Rows d
  let rows : Program _ (List (List (Fin d)))
      In Rs := projectFirst Rs N2
  let indices : Program _ (ℕ × ℕ) In N2 :=
    projectSecond Rs N2
  let client : Program
      ((ℕ × ℕ) × List (Fin d))
      (List (Fin d))
      (prodBitEncoding N2 R) R :=
    (numericSwapFramedListProgram (F d)
      default).comp (swapProduct N2 R)
  exact (retainedWordRow client).comp
    (indices.fanout rows)

/-- The row swap program swaps two adjacent coordinates in every row. -/
@[simp] theorem adjacentSwapRowsProgram_run
    (d : ℕ) (default : Fin d)
    (rows : List (List (Fin d)))
    (left right : ℕ) :
    (adjacentSwapRowsProgram d default).run
      (rows, (left, right)) =
        rows.map (fun row =>
          numericSwapList default row left right) := by
  simp [adjacentSwapRowsProgram]

/-- A selected output row is the swapped image of a supplied input
row. -/
theorem adjacentSwapRowsProgram_mem_iff
    (d : ℕ) (default : Fin d)
    (rows : List (List (Fin d)))
    (left right : ℕ)
    (output : List (Fin d)) :
    output ∈ (adjacentSwapRowsProgram d default).run
      (rows, (left, right)) ↔
      ∃ row ∈ rows,
        numericSwapList default row left right = output := by
  rw [adjacentSwapRowsProgram_run]
  exact List.mem_map

/-- At valid positions, the physically swapped row's new left cell
is the old right cell. -/
theorem numericSwapList_cell_left
    {d n : ℕ} (default : Fin d)
    (row : List (Fin d))
    (hrow : row.length = n)
    (left right : Fin n) :
    (numericSwapList default row
      left.val right.val)[left.val]? =
        row[right.val]? := by
  have hleft : left.val < row.length := by
    omega
  have hright : right.val < row.length := by
    omega
  have hlen : (numericSwapList default row
      left.val right.val).length = n := by
    simp [numericSwapList, hrow]
  have hleftOut : left.val <
      (numericSwapList default row
        left.val right.val).length := by
    omega
  have hget := numericSwapList_getElem
    default row left.val right.val left.val
      hleft hright hleft
  simpa [List.getElem?_eq_getElem hleftOut,
    List.getElem?_eq_getElem hright] using
      congrArg some hget

/-- The swapped row's new right cell is the old left cell. -/
theorem numericSwapList_cell_right
    {d n : ℕ} (default : Fin d)
    (row : List (Fin d))
    (hrow : row.length = n)
    (left right : Fin n) :
    (numericSwapList default row
      left.val right.val)[right.val]? =
        row[left.val]? := by
  have hleft : left.val < row.length := by
    omega
  have hright : right.val < row.length := by
    omega
  have hlen : (numericSwapList default row
      left.val right.val).length = n := by
    simp [numericSwapList, hrow]
  have hrightOut : right.val <
      (numericSwapList default row
        left.val right.val).length := by
    omega
  have hget := numericSwapList_getElem
    default row left.val right.val right.val
      hleft hright hright
  simpa [List.getElem?_eq_getElem hrightOut,
    List.getElem?_eq_getElem hleft] using
      congrArg some hget

/-- Every full related input row becomes a full row of the swapped
relation. The tuple interpretation is exact at the specified in-range
positions. -/
theorem adjacentSwapRowsProgram_sound
    {d n : ℕ} (default : Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      ∃ tuple : Fin n → Fin d,
        row = List.ofFn tuple ∧ relation tuple)
    (left right : Fin n)
    (output : List (Fin d))
    (houtput : output ∈
      (adjacentSwapRowsProgram d default).run
        (rows, (left.val, right.val))) :
    ∃ tuple : Fin n → Fin d,
      output = List.ofFn tuple ∧
        SwappedRelation relation left right tuple := by
  obtain ⟨row, hrow, hswap⟩ :=
    (adjacentSwapRowsProgram_mem_iff
      d default rows left.val right.val output).mp
        houtput
  obtain ⟨tuple, rfl, htuple⟩ := hrows row hrow
  refine ⟨swapTuple left right tuple, ?_, ?_⟩
  · rw [numericSwapList_ofFn] at hswap
    simpa [swapTuple, Function.comp_def] using
      hswap.symm
  · simpa [SwappedRelation] using htuple

end SymPlGH.Problem.CaiChen
