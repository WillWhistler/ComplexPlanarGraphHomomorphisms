module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentCompressedFrame
public import SymPlGH.Complexity.TM2.ThreadedListFold

/-!
# Iterated adjacent frame swaps

Each intermediate frame is compressed before the next swap. The
semantic invariant tracks the relation after the complete ordered
swap prefix, frame soundness, full row length, and uniform row and
encoded-word bounds. A separate capped physical fold can use these
bounds without assuming that malformed input rows are small.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev Rows_caiChenAdjacentCompressedSequence (d : ℕ) :=
  listBitEncoding (listBitEncoding (finBitEncoding d))
private abbrev Markers := listBitEncoding unitBitEncoding
private abbrev Source (d : ℕ) := prodBitEncoding Markers (Rows_caiChenAdjacentCompressedSequence d)

/-- Relation transported through an ordered list of typed coordinate
swaps. The list order is the physical order of the frame updates. -/
def AdjacentSwapRelationSequence {d n : ℕ}
    (relation : (Fin n → Fin d) → Prop) :
    List (Fin n × Fin n) → (Fin n → Fin d) → Prop
  | [] => relation
  | pair :: rest =>
      AdjacentSwapRelationSequence
        (SwappedRelation relation pair.1 pair.2) rest

/-- Uniform encoded-word bound on one valid compressed frame of arity
`n`, including its optional base row. -/
def adjacentCompressedFrameWordBound (d n : ℕ) : ℕ :=
  2 * ((1 + n * d) *
    (2 * (n * (finBitEncodingUniformBound d + 1) + 1)
      + 1) + 1)

/-- Run a typed sequence of adjacent updates on physical rows. The
proof fields on positions do not enter the physical step; only the
numeric left positions do. -/
noncomputable def adjacentCompressedSequenceRows
    {n : ℕ} (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    List (Fin n × Fin n) →
      List (List (Fin d))
  | [] => rows
  | pair :: rest =>
      adjacentCompressedSequenceRows d default operation markers
        ((adjacentCompressedFrameProgram d default operation).run
          ((markers, rows), pair.1.val)) rest

/-- A valid sequence consists only of swaps between consecutive
positions in the declared arity. -/
def AdjacentSwapSequenceValid {n : ℕ}
    (positions : List (Fin n × Fin n)) : Prop :=
  ∀ pair ∈ positions, pair.2.val = pair.1.val + 1

/-- Repeated compression preserves the frame of the iteratively
transported relation. Every output row remains full-length, while
row count and encoded word size are bounded by the larger of the
initial physical frame and one normalized frame. -/
theorem adjacentCompressedSequenceRows_invariant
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
      adjacentCompressedSequenceRows d default operation markers
        rows positions
    MalTsevFrame
      (AdjacentSwapRelationSequence relation positions)
      (fun tuple => List.ofFn tuple ∈ finalRows) ∧
    (∀ row ∈ finalRows, row.length = n) ∧
    finalRows.length ≤ max rows.length (1 + n * d) ∧
    (Rows_caiChenAdjacentCompressedSequence d).size finalRows ≤
      max ((Rows_caiChenAdjacentCompressedSequence d).size rows)
        (adjacentCompressedFrameWordBound d n) := by
  induction positions generalizing relation rows with
  | nil =>
      change MalTsevFrame relation
          (fun tuple => List.ofFn tuple ∈ rows) ∧
        (∀ row ∈ rows, row.length = n) ∧
        rows.length ≤ max rows.length (1 + n * d) ∧
        (Rows_caiChenAdjacentCompressedSequence d).size rows ≤
          max ((Rows_caiChenAdjacentCompressedSequence d).size rows)
            (adjacentCompressedFrameWordBound d n)
      exact ⟨hframe, hrows, Nat.le_max_left _ _,
        Nat.le_max_left _ _⟩
  | cons pair rest ih =>
      let moved := SwappedRelation relation pair.1 pair.2
      let nextRows :=
        (adjacentCompressedFrameProgram d default operation).run
          ((markers, rows), pair.1.val)
      have hnext : pair.2.val = pair.1.val + 1 :=
        hvalid pair (by simp)
      have htail : AdjacentSwapSequenceValid rest := by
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
      have hnextCard : nextRows.length ≤ 1 + n * d := by
        simpa only [nextRows, hlen] using
          adjacentCompressedFrameProgram_card_le
            d default operation markers rows pair.1.val
      have hnextWord : (Rows_caiChenAdjacentCompressedSequence d).size nextRows ≤
          adjacentCompressedFrameWordBound d n :=
        adjacentCompressedFrameProgram_word_size_le default
          operation hmalTsev relation hpreserves markers
          hlen rows hrows hframe pair.1 pair.2 hnext
      have hresult := ih moved hpreservesMoved
        nextRows hnextRows hnextFrame htail
      change MalTsevFrame
          (AdjacentSwapRelationSequence moved rest)
          (fun tuple => List.ofFn tuple ∈
            adjacentCompressedSequenceRows d default operation
              markers nextRows rest) ∧
        (∀ row ∈ adjacentCompressedSequenceRows d default operation
            markers nextRows rest, row.length = n) ∧
        (adjacentCompressedSequenceRows d default operation
            markers nextRows rest).length ≤
          max rows.length (1 + n * d) ∧
        (Rows_caiChenAdjacentCompressedSequence d).size
          (adjacentCompressedSequenceRows d default operation
            markers nextRows rest) ≤
          max ((Rows_caiChenAdjacentCompressedSequence d).size rows)
            (adjacentCompressedFrameWordBound d n)
      refine ⟨hresult.1, hresult.2.1, ?_, ?_⟩
      · have hmid : max nextRows.length (1 + n * d) ≤
            max rows.length (1 + n * d) := by
          omega
        exact hresult.2.2.1.trans hmid
      · have hmid :
            max ((Rows_caiChenAdjacentCompressedSequence d).size nextRows)
                (adjacentCompressedFrameWordBound d n) ≤
              max ((Rows_caiChenAdjacentCompressedSequence d).size rows)
                (adjacentCompressedFrameWordBound d n) := by
          omega
        exact hresult.2.2.2.trans hmid

end SymPlGH.Problem.CaiChen
