module

public import SymPlGH.Complexity.Structured.FramedListSplitLengths
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# A source-paid column of a flat fixed-width packet

The marker row determines how many fixed-width blocks occur. Splitting
and selecting one fixed position in each block use the generic framed
list machines. Out-of-range inputs retain the explicit default value.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Split a flat row into one fixed-width block per marker, then select
one fixed column from each block. -/
noncomputable def fixedWidthFramedColumn
    {Marker Value : Type}
    (markerEncoding : BitEncoding Marker)
    (valueEncoding : BitEncoding Value)
    (default : Value) (width column : ℕ) :
    Program (List Marker × List Value) (List Value)
      (prodBitEncoding (listBitEncoding markerEncoding)
        (listBitEncoding valueEncoding))
      (listBitEncoding valueEncoding) := by
  let M := listBitEncoding markerEncoding
  let V := listBitEncoding valueEncoding
  let I := prodBitEncoding M V
  let lengths : Program (List Marker × List Value) (List ℕ)
      I (listBitEncoding natBitEncoding) :=
    (mapFramedList (constant markerEncoding natBitEncoding width)).comp
      (projectFirst M V)
  let flat : Program (List Marker × List Value) (List Value)
      I V := projectSecond M V
  let blocks := (splitLengthsFramedList valueEncoding).comp
    (lengths.fanout flat)
  let select : Program (List Value) Value V valueEncoding :=
    (selectFramedListGetD valueEncoding default).comp
      ((constant V natBitEncoding column).fanout
        (Program.identity V))
  exact (mapFramedList select).comp blocks

/-- The program cuts the flat list into blocks of the fixed width, one per marker, and reads the
    given column of each. -/
@[simp] theorem fixedWidthFramedColumn_run
    {Marker Value : Type}
    (markerEncoding : BitEncoding Marker)
    (valueEncoding : BitEncoding Value)
    (default : Value) (width column : ℕ)
    (markers : List Marker) (flat : List Value) :
    (fixedWidthFramedColumn markerEncoding valueEncoding
      default width column).run (markers, flat) =
      ((List.replicate markers.length width).splitLengths flat).map
        (fun row => row[column]?.getD default) := by
  change ((markers.map fun _ => width).splitLengths flat).map
      (fun row => row[column]?.getD default) = _
  simp

/-- The fixed-width split exactly reconstructs complete row-major
packets, including width zero and an empty marker row. -/
theorem fixedWidth_splitLengths_flatten
    {Value : Type} (rows : List (List Value)) (width : ℕ)
    (hrows : ∀ row ∈ rows, row.length = width) :
    (List.replicate rows.length width).splitLengths
      rows.flatten = rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      have hrow : row.length = width := hrows row (by simp)
      have htail : ∀ tail ∈ rows, tail.length = width := by
        intro tail htail
        exact hrows tail (by simp [htail])
      simp only [List.length_cons, List.replicate_succ,
        List.flatten_cons, List.splitLengths_cons]
      simp [hrow, ih htail]

end SymPlGH.Complexity.Structured
