module

public import SymPlGH.Complexity.Structured.FixedWidthFramedColumn
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid reshaping of a flat answer row

Two physical marker lists determine the height and width of a row-major
grid. A retained-word program prints one binary width per left marker,
and the framed split machine partitions the flat answer row. For a
complete rectangular packet, reshaping exactly inverts flattening.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Reshape a flat framed list using two physical marker rows. -/
noncomputable def framedFixedWidthGridReshape
    {Left Right Value : Type}
    (L : BitEncoding Left) (R : BitEncoding Right)
    (V : BitEncoding Value) :
    Program ((List Left × List Right) × List Value)
      (List (List Value))
      (prodBitEncoding
        (prodBitEncoding (listBitEncoding L) (listBitEncoding R))
        (listBitEncoding V))
      (listBitEncoding (listBitEncoding V)) := by
  let LA := listBitEncoding L
  let RA := listBitEncoding R
  let VA := listBitEncoding V
  let Nodes := prodBitEncoding LA RA
  let Input := prodBitEncoding Nodes VA
  let nodes := projectFirst Nodes VA
  let left := (projectFirst LA RA).comp nodes
  let right := (projectSecond LA RA).comp nodes
  let flat := projectSecond Nodes VA
  let widthClient : Program (List Right × Left) ℕ
      (prodBitEncoding RA L) natBitEncoding :=
    (unaryToBinary.comp (framedListLengthUnary R)).comp
      (projectFirst RA L)
  let lengths := (retainedWordRow widthClient).comp
    (right.fanout left)
  exact (splitLengthsFramedList V).comp
    (lengths.fanout flat)

/-- The program cuts the flat list into one block per left marker, each of length the number of
    right markers. -/
@[simp] theorem framedFixedWidthGridReshape_run
    {Left Right Value : Type}
    (L : BitEncoding Left) (R : BitEncoding Right)
    (V : BitEncoding Value)
    (left : List Left) (right : List Right)
    (flat : List Value) :
    (framedFixedWidthGridReshape L R V).run
      ((left, right), flat) =
      (List.replicate left.length right.length).splitLengths flat := by
  simp [framedFixedWidthGridReshape]

/-- If the rows have the heights and widths given by the two marker lists, reshaping the flattened
    rows recovers the rows. -/
theorem framedFixedWidthGridReshape_complete
    {Left Right Value : Type}
    (L : BitEncoding Left) (R : BitEncoding Right)
    (V : BitEncoding Value)
    (left : List Left) (right : List Right)
    (rows : List (List Value))
    (hrows : left.length = rows.length)
    (hwidth : ∀ row ∈ rows, row.length = right.length) :
    (framedFixedWidthGridReshape L R V).run
      ((left, right), rows.flatten) = rows := by
  rw [framedFixedWidthGridReshape_run,
    hrows]
  exact fixedWidth_splitLengths_flatten rows right.length hwidth

end SymPlGH.Complexity.Structured
