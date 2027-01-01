module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentNormalizedFrame
public import SymPlGH.Complexity.Structured.MalTsevFrameCompressionTotal

/-!
# Bounded physical frame after one adjacent coordinate swap

The adjacent-swap writer may duplicate the entire source frame. Run
the total normalized-frame compressor immediately afterward, retaining
the source arity markers. The resulting program is costed on all
inputs; its frame theorem uses the same Mal'tsev and source-frame
resources as the adjacent swap.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdjacentCompressedFrame (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdjacentCompressedFrame (d : ℕ) := listBitEncoding (F_caiChenAdjacentCompressedFrame d)
abbrev Rows_caiChenAdjacentCompressedFrame (d : ℕ) := listBitEncoding (Row_caiChenAdjacentCompressedFrame d)
abbrev Markers_caiChenAdjacentCompressedFrame := listBitEncoding unitBitEncoding
abbrev CaiChenAdjacentCompressedFrame.Source (d : ℕ) := prodBitEncoding Markers_caiChenAdjacentCompressedFrame (Rows_caiChenAdjacentCompressedFrame d)
open CaiChenAdjacentCompressedFrame
abbrev Context_caiChenAdjacentCompressedFrame (d : ℕ) :=
  prodBitEncoding (Source d) natBitEncoding

/-- Print a full frame for the adjacent swapped relation and then
retain one base row and the bounded normalized query rows. -/
noncomputable def adjacentCompressedFrameProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) × ℕ)
      (List (List (Fin d)))
      (Context_caiChenAdjacentCompressedFrame d) (Rows_caiChenAdjacentCompressedFrame d) := by
  let source : Program _
      (List Unit × List (List (Fin d)))
      (Context_caiChenAdjacentCompressedFrame d) (Source d) :=
    projectFirst (Source d) natBitEncoding
  let markers : Program _ (List Unit)
      (Context_caiChenAdjacentCompressedFrame d) Markers_caiChenAdjacentCompressedFrame :=
    (projectFirst Markers_caiChenAdjacentCompressedFrame (Rows_caiChenAdjacentCompressedFrame d)).comp source
  let fullRows : Program _
      (List (List (Fin d)))
      (Context_caiChenAdjacentCompressedFrame d) (Rows_caiChenAdjacentCompressedFrame d) :=
    adjacentFullFrameProgram d default operation
  exact (malTsevTotalCompressedFrameProgram d operation).comp
    (markers.fanout fullRows)

/-- The compressed frame program computes the total compressed frame. -/
@[simp] theorem adjacentCompressedFrameProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (rows : List (List (Fin d)))
    (left : ℕ) :
    (adjacentCompressedFrameProgram d default operation).run
        ((markers, rows), left) =
      (malTsevTotalCompressedFrameProgram d operation).run
        (markers,
          (adjacentFullFrameProgram d default operation).run
            ((markers, rows), left)) := by
  rfl

/-- Compression bounds the complete swapped frame independently of
the number of rows in the input frame. -/
theorem adjacentCompressedFrameProgram_card_le
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (rows : List (List (Fin d)))
    (left : ℕ) :
    ((adjacentCompressedFrameProgram d default operation).run
      ((markers, rows), left)).length ≤
        1 + markers.length * d := by
  rw [adjacentCompressedFrameProgram_run]
  exact malTsevTotalCompressedFrameProgram_card_le
    d operation markers _

/-- Well-formed source rows yield full-length rows after both the
adjacent swap and the bounded compression. -/
theorem adjacentCompressedFrameProgram_rowLength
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
    (left right : Fin n)
    (hnext : right.val = left.val + 1) :
    ∀ row ∈
      (adjacentCompressedFrameProgram d default operation).run
        ((markers, rows), left.val),
      row.length = n := by
  let fullRows := (adjacentFullFrameProgram d default operation).run
    ((markers, rows), left.val)
  have hfull : ∀ row ∈ fullRows, row.length = n :=
    adjacentFullFrameProgram_rowLength default operation
      hmalTsev relation hpreserves markers hlen rows hrows
      hframe left right hnext
  intro row hrow
  rw [adjacentCompressedFrameProgram_run] at hrow
  have hselected :=
    malTsevTotalCompressedFrameRows_row_length
      d operation markers fullRows
      (by intro entry hentry; exact (hfull entry hentry).trans hlen.symm)
      row
  exact (hselected (by simpa only
    [malTsevTotalCompressedFrameProgram_run] using hrow)).trans hlen

/-- The compressed physical rows remain a complete Mal'tsev frame
for the exchanged relation, including the empty support case. -/
theorem adjacentCompressedFrameProgram_isFrame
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
    (left right : Fin n)
    (hnext : right.val = left.val + 1) :
    MalTsevFrame
      (SwappedRelation relation left right)
      (fun tuple => List.ofFn tuple ∈
        (adjacentCompressedFrameProgram d default operation).run
          ((markers, rows), left.val)) := by
  let fullRows := (adjacentFullFrameProgram d default operation).run
    ((markers, rows), left.val)
  have hfullLength : ∀ row ∈ fullRows, row.length = n :=
    adjacentFullFrameProgram_rowLength default operation
      hmalTsev relation hpreserves markers hlen rows hrows
      hframe left right hnext
  have hfullFrame : MalTsevFrame
      (SwappedRelation relation left right)
      (fun tuple => List.ofFn tuple ∈ fullRows) :=
    adjacentFullFrameProgram_isFrame default operation
      hmalTsev relation hpreserves markers hlen rows hrows
      hframe left right hnext
  let typedRows := malTsevTypedRows default n fullRows
  have htyped : typedRows.map List.ofFn = fullRows :=
    malTsevTypedRows_map_ofFn default fullRows hfullLength
  have htypedFrame : MalTsevFrame
      (SwappedRelation relation left right)
      (fun tuple => tuple ∈ typedRows) :=
    malTsevFrame_typedRows default
      (SwappedRelation relation left right)
      fullRows hfullLength hfullFrame
  have hpreservesMoved : PreservesRelation
      operation (SwappedRelation relation left right) :=
    swappedRelation_preserved operation relation
      hpreserves left right
  have hresult := malTsevTotalCompressedFrameProgram_isFrame
    operation hmalTsev
    (SwappedRelation relation left right)
    hpreservesMoved typedRows htypedFrame markers hlen
  change MalTsevFrame
    (SwappedRelation relation left right)
    (fun tuple => List.ofFn tuple ∈
      (malTsevTotalCompressedFrameProgram d operation).run
        (markers, fullRows))
  rw [← htyped]
  exact hresult

/-- At a valid source arity, the complete physical output has a
uniform quadratic word bound, independent of the source frame size. -/
theorem adjacentCompressedFrameProgram_word_size_le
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
    (left right : Fin n)
    (hnext : right.val = left.val + 1) :
    (Rows_caiChenAdjacentCompressedFrame d).size
      ((adjacentCompressedFrameProgram d default operation).run
        ((markers, rows), left.val)) ≤
      2 * ((1 + n * d) *
        (2 * (n * (finBitEncodingUniformBound d + 1) + 1)
          + 1) + 1) := by
  let fullRows := (adjacentFullFrameProgram d default operation).run
    ((markers, rows), left.val)
  have hfullLength : ∀ row ∈ fullRows, row.length = n :=
    adjacentFullFrameProgram_rowLength default operation
      hmalTsev relation hpreserves markers hlen rows hrows
      hframe left right hnext
  let typedRows := malTsevTypedRows default n fullRows
  have htyped : typedRows.map List.ofFn = fullRows :=
    malTsevTypedRows_map_ofFn default fullRows hfullLength
  have hresult := malTsevTotalCompressedFrameProgram_word_size_le
    operation typedRows markers hlen
  change (Rows_caiChenAdjacentCompressedFrame d).size
    ((malTsevTotalCompressedFrameProgram d operation).run
      (markers, fullRows)) ≤ _
  rw [← htyped]
  exact hresult

/-- Keep the physical arity markers beside the bounded swapped frame
so the result can serve as the source of the next coordinate swap. -/
noncomputable def adjacentCompressedFrameStateProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) × ℕ)
      (List Unit × List (List (Fin d)))
      (Context_caiChenAdjacentCompressedFrame d) (Source d) := by
  let source : Program _
      (List Unit × List (List (Fin d)))
      (Context_caiChenAdjacentCompressedFrame d) (Source d) :=
    projectFirst (Source d) natBitEncoding
  let markers : Program _ (List Unit)
      (Context_caiChenAdjacentCompressedFrame d) Markers_caiChenAdjacentCompressedFrame :=
    (projectFirst Markers_caiChenAdjacentCompressedFrame (Rows_caiChenAdjacentCompressedFrame d)).comp source
  exact markers.fanout
    (adjacentCompressedFrameProgram d default operation)

/-- The compressed frame program computes the compressed frame state. -/
@[simp] theorem adjacentCompressedFrameStateProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (rows : List (List (Fin d)))
    (left : ℕ) :
    (adjacentCompressedFrameStateProgram d default operation).run
      ((markers, rows), left) =
        (markers,
          (adjacentCompressedFrameProgram d default operation).run
            ((markers, rows), left)) := by
  rfl

end SymPlGH.Problem.CaiChen
