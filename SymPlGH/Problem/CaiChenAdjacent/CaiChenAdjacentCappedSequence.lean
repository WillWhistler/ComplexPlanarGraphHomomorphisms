module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentCompressedSequence
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Source-paid capped fold of adjacent frame swaps

The physical cap is the encoded size of the supplied initial state
plus the checked uniform bound on a compressed frame. On arbitrary
input words the generic capped fold is polynomial-time. For a valid
sequence of adjacent swaps the cap never fires, and its output is the
frame of the iteratively swapped relation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev Rows_caiChenAdjacentCappedSequence (d : ℕ) :=
  listBitEncoding (listBitEncoding (finBitEncoding d))
abbrev Markers_caiChenAdjacentCappedSequence := listBitEncoding unitBitEncoding
abbrev CaiChenAdjacentCappedSequence.Source (d : ℕ) := prodBitEncoding Markers_caiChenAdjacentCappedSequence (Rows_caiChenAdjacentCappedSequence d)
open CaiChenAdjacentCappedSequence
abbrev CaiChenAdjacentCappedSequence.Entries := listBitEncoding natBitEncoding
abbrev Input_caiChenAdjacentCappedSequence (d : ℕ) :=
  inputEncoding (Source d) natBitEncoding

/-- Print the exact quadratic encoded-word bound for a compressed
frame from the physical number of arity markers. -/
noncomputable def adjacentCompressedFrameBoundProgram
    (d : ℕ) : Program (List Unit) ℕ
      Markers_caiChenAdjacentCappedSequence unaryNatBitEncoding := by
  let n := framedListLengthUnary unitBitEncoding
  let one := constant Markers_caiChenAdjacentCappedSequence unaryNatBitEncoding 1
  let two := constant Markers_caiChenAdjacentCappedSequence unaryNatBitEncoding 2
  let three := constant Markers_caiChenAdjacentCappedSequence unaryNatBitEncoding 3
  let dValue := constant Markers_caiChenAdjacentCappedSequence unaryNatBitEncoding d
  let fValue := constant Markers_caiChenAdjacentCappedSequence unaryNatBitEncoding
    (finBitEncodingUniformBound d + 1)
  let nd := mulUnary.comp (n.fanout dValue)
  let a := addUnary.comp (one.fanout nd)
  let nf := mulUnary.comp (n.fanout fValue)
  let twoNF := mulUnary.comp (two.fanout nf)
  let b := addUnary.comp (twoNF.fanout three)
  let product := mulUnary.comp (a.fanout b)
  let plusOne := addUnary.comp (product.fanout one)
  exact mulUnary.comp (two.fanout plusOne)

/-- `adjacentCompressedFrameBoundProgram` computes `adjacentCompressedFrameWordBound`. -/
@[simp] theorem adjacentCompressedFrameBoundProgram_run
    (d : ℕ) (markers : List Unit) :
    (adjacentCompressedFrameBoundProgram d).run markers =
      adjacentCompressedFrameWordBound d markers.length := by
  simp [adjacentCompressedFrameBoundProgram,
    adjacentCompressedFrameWordBound]
  ring

/-- The cap pays for either the initial physical state or every
subsequent compressed frame, using only source bytes. -/
noncomputable def adjacentCompressedSequenceCapProgram
    (d : ℕ) : Program
      (List Unit × List (List (Fin d))) ℕ
      (Source d) unaryNatBitEncoding := by
  let markers : Program _ (List Unit)
      (Source d) Markers_caiChenAdjacentCappedSequence :=
    projectFirst Markers_caiChenAdjacentCappedSequence (Rows_caiChenAdjacentCappedSequence d)
  let bound := (adjacentCompressedFrameBoundProgram d).comp markers
  let initialSize := physicalEncodingSizeUnary (Source d)
  exact addUnary.comp (initialSize.fanout bound)

/-- The sequence cap is the source size plus the compressed sequence budget. -/
@[simp] theorem adjacentCompressedSequenceCapProgram_run
    (d : ℕ) (markers : List Unit)
    (rows : List (List (Fin d))) :
    (adjacentCompressedSequenceCapProgram d).run
        (markers, rows) =
      (Source d).size (markers, rows) +
        adjacentCompressedFrameWordBound d markers.length := by
  simp [adjacentCompressedSequenceCapProgram]

/-- Run the source-paid capped fold on a physical numeric swap row,
returning only the final marker/frame state. -/
noncomputable def adjacentCompressedCappedSequenceProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) × List ℕ)
      (List Unit × List (List (Fin d)))
      (Input_caiChenAdjacentCappedSequence d) (Source d) := by
  let initial : Program _ _ (Input_caiChenAdjacentCappedSequence d) (Source d) :=
    projectFirst (Source d) Entries
  let entries : Program _ _ (Input_caiChenAdjacentCappedSequence d) Entries :=
    projectSecond (Source d) Entries
  let cap : Program _ ℕ (Input_caiChenAdjacentCappedSequence d) unaryNatBitEncoding :=
    (adjacentCompressedSequenceCapProgram d).comp initial
  let folded :=
    (cappedThreadFold (Source d) natBitEncoding
      (adjacentCompressedFrameStateProgram d default operation)
      ([], [])).comp ((cap.fanout initial).fanout entries)
  exact (projectSecond unaryNatBitEncoding (Source d)).comp folded

/-- Under the checked frame and adjacency hypotheses, the cap never
resets any prefix. This proof permits an arbitrary sufficiently large
physical cap; the concrete program below prints one from its source. -/
private theorem adjacentCompressedCappedSequence_exactAux
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (cap : ℕ)
    (hcap : 2 * Markers_caiChenAdjacentCappedSequence.size markers + 1 +
      adjacentCompressedFrameWordBound d n ≤ cap)
    (hcurrent : (Source d).size (markers, rows) ≤ cap)
    (positions : List (Fin n × Fin n))
    (hvalid : AdjacentSwapSequenceValid positions) :
    (cappedThreadFold (Source d) natBitEncoding
      (adjacentCompressedFrameStateProgram d default operation)
      ([], [])).run
        ((cap, (markers, rows)),
          positions.map fun pair => pair.1.val) =
      (cap,
        (markers,
          adjacentCompressedSequenceRows d default operation
            markers rows positions)) := by
  induction positions generalizing relation rows with
  | nil => rfl
  | cons pair rest ih =>
      let moved := SwappedRelation relation pair.1 pair.2
      let nextRows :=
        (adjacentCompressedFrameProgram d default operation).run
          ((markers, rows), pair.1.val)
      have hnext : pair.2.val = pair.1.val + 1 :=
        hvalid pair (by simp)
      have htailValid : AdjacentSwapSequenceValid rest := by
        intro other hmem
        exact hvalid other (List.mem_cons_of_mem _ hmem)
      have hpreservesMoved : PreservesRelation operation moved :=
        swappedRelation_preserved operation relation
          hpreserves pair.1 pair.2
      have hnextFrame : MalTsevFrame moved
          (fun tuple => List.ofFn tuple ∈ nextRows) :=
        adjacentCompressedFrameProgram_isFrame default
          operation hmalTsev relation hpreserves markers
          hlen rows hrows hframe pair.1 pair.2 hnext
      have hnextRows : ∀ row ∈ nextRows, row.length = n :=
        adjacentCompressedFrameProgram_rowLength default
          operation hmalTsev relation hpreserves markers
          hlen rows hrows hframe pair.1 pair.2 hnext
      have hnextWord : (Rows_caiChenAdjacentCappedSequence d).size nextRows ≤
          adjacentCompressedFrameWordBound d n :=
        adjacentCompressedFrameProgram_word_size_le default
          operation hmalTsev relation hpreserves markers
          hlen rows hrows hframe pair.1 pair.2 hnext
      have hnextSize : (Source d).size (markers, nextRows) ≤ cap := by
        simp only [Source, prodBitEncoding_size]
        omega
      have htail := ih moved hpreservesMoved nextRows
        hnextRows hnextFrame hnextSize htailValid
      change foldWords
          (cappedThreadStep (Source d) natBitEncoding
            (adjacentCompressedFrameStateProgram d default operation)
            ([], [])).run
          ((cappedThreadStep (Source d) natBitEncoding
            (adjacentCompressedFrameStateProgram d default operation)
            ([], [])).run
              ((cap, (markers, rows)), pair.1.val),
            rest.map fun pair => pair.1.val) =
        (cap,
          (markers,
            adjacentCompressedSequenceRows d default operation
              markers nextRows rest))
      rw [cappedThreadStep_run,
        adjacentCompressedFrameStateProgram_run]
      have hnot : ¬ cap < (Source d).size (markers, nextRows) :=
        Nat.not_lt.mpr hnextSize
      dsimp only [nextRows] at hnot
      rw [ite_eq_right hnot]
      exact htail

/-- The source-built unary cap is inactive for every valid typed
adjacent sequence. The result is a frame of the iteratively swapped
relation with the checked uniform row bound. -/
theorem adjacentCompressedCappedSequenceProgram_exact
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (positions : List (Fin n × Fin n))
    (hvalid : AdjacentSwapSequenceValid positions) :
    (adjacentCompressedCappedSequenceProgram d default operation).run
        ((markers, rows), positions.map fun pair => pair.1.val) =
      (markers,
        adjacentCompressedSequenceRows d default operation
          markers rows positions) := by
  let cap := (Source d).size (markers, rows) +
    adjacentCompressedFrameWordBound d n
  have hcap : 2 * Markers_caiChenAdjacentCappedSequence.size markers + 1 +
      adjacentCompressedFrameWordBound d n ≤ cap := by
    simp only [cap, Source, prodBitEncoding_size]
    omega
  have hcurrent : (Source d).size (markers, rows) ≤ cap := by
    simp [cap]
  have haux := adjacentCompressedCappedSequence_exactAux
    default operation hmalTsev relation hpreserves
    markers hlen rows hrows hframe cap hcap hcurrent
    positions hvalid
  change ((cappedThreadFold (Source d) natBitEncoding
    (adjacentCompressedFrameStateProgram d default operation)
    ([], [])).run
      (((adjacentCompressedSequenceCapProgram d).run
          (markers, rows), (markers, rows)),
        positions.map fun pair => pair.1.val)).2 = _
  rw [adjacentCompressedSequenceCapProgram_run]
  simpa only [cap, hlen] using congrArg Prod.snd haux

/-- The actual capped TM2 program returns a complete frame for the
relation after the full ordered swap sequence. Its rows have the
declared arity, and its count and encoded size remain source-paid. -/
theorem adjacentCompressedCappedSequenceProgram_frame
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (positions : List (Fin n × Fin n))
    (hvalid : AdjacentSwapSequenceValid positions) :
    let finalRows :=
      (adjacentCompressedCappedSequenceProgram d default operation).run
        ((markers, rows), positions.map fun pair => pair.1.val)
    finalRows.1 = markers ∧
    MalTsevFrame
      (AdjacentSwapRelationSequence relation positions)
      (fun tuple => List.ofFn tuple ∈ finalRows.2) ∧
    (∀ row ∈ finalRows.2, row.length = n) ∧
    finalRows.2.length ≤ max rows.length (1 + n * d) ∧
    (Rows_caiChenAdjacentCappedSequence d).size finalRows.2 ≤
      max ((Rows_caiChenAdjacentCappedSequence d).size rows)
        (adjacentCompressedFrameWordBound d n) := by
  rw [adjacentCompressedCappedSequenceProgram_exact
    default operation hmalTsev relation hpreserves
    markers hlen rows hrows hframe positions hvalid]
  have hresult := adjacentCompressedSequenceRows_invariant
    default operation hmalTsev relation hpreserves
    markers hlen rows hrows hframe positions hvalid
  exact ⟨rfl, hresult⟩

end SymPlGH.Problem.CaiChen
