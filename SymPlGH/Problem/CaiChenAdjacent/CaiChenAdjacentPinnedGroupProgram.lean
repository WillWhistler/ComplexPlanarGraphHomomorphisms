module

public import SymPlGH.Problem.CaiChen.CaiChenProjectedGroupValuesProgram
public import SymPlGH.Complexity.Structured.MalTsevPrefixPinFoldCorrect
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.MalTsevFrameRowsBridge

/-!
# Physical adjacent-swap group construction from a source frame

The selected anchor row pays for its prefix and old second colour.
The source frame pays for the pin fold. Fixed one- and two-coordinate
projected closure then prints the affected co-prefix group values.
These programs are total on malformed input. Their relation-specific
correctness requires a valid source frame, a related anchor, and an
adjacent in-range pair of indices.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdjacentPinnedGroupProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdjacentPinnedGroupProgram (d : ℕ) := listBitEncoding (F_caiChenAdjacentPinnedGroupProgram d)
abbrev Rows_caiChenAdjacentPinnedGroupProgram (d : ℕ) := listBitEncoding (Row_caiChenAdjacentPinnedGroupProgram d)
abbrev Markers_caiChenAdjacentPinnedGroupProgram := listBitEncoding unitBitEncoding
abbrev CaiChenAdjacentPinnedGroupProgram.Source (d : ℕ) :=
  prodBitEncoding Markers_caiChenAdjacentPinnedGroupProgram (Rows_caiChenAdjacentPinnedGroupProgram d)
open CaiChenAdjacentPinnedGroupProgram
abbrev CaiChenAdjacentPinnedGroupProgram.Request (d : ℕ) :=
  prodBitEncoding natBitEncoding (Row_caiChenAdjacentPinnedGroupProgram d)
abbrev Input_caiChenAdjacentPinnedGroupProgram (d : ℕ) :=
  prodBitEncoding (Source d) (Request d)
abbrev Pin_caiChenAdjacentPinnedGroupProgram (d : ℕ) :=
  prodBitEncoding natBitEncoding (F_caiChenAdjacentPinnedGroupProgram d)
abbrev CaiChenAdjacentPinnedGroupProgram.Pins (d : ℕ) :=
  listBitEncoding (Pin_caiChenAdjacentPinnedGroupProgram d)
abbrev Indices_caiChenAdjacentPinnedGroupProgram :=
  listBitEncoding natBitEncoding

/-- Pin the source frame to the first `left` entries of a physically
supplied anchor row, retaining the full witness rows. -/
noncomputable def adjacentPinnedFrameRowsProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        (ℕ × List (Fin d)))
      (List (List (Fin d)))
      (Input_caiChenAdjacentPinnedGroupProgram d) (Rows_caiChenAdjacentPinnedGroupProgram d) := by
  let In := Input_caiChenAdjacentPinnedGroupProgram d
  let source : Program _
      (List Unit × List (List (Fin d)))
      In (Source d) :=
    projectFirst (Source d) (Request d)
  let request : Program _
      (ℕ × List (Fin d)) In (Request d) :=
    projectSecond (Source d) (Request d)
  let left : Program _ ℕ In natBitEncoding :=
    (projectFirst natBitEncoding (Row_caiChenAdjacentPinnedGroupProgram d)).comp
      request
  let anchor : Program _ (List (Fin d))
      In (Row_caiChenAdjacentPinnedGroupProgram d) :=
    (projectSecond natBitEncoding (Row_caiChenAdjacentPinnedGroupProgram d)).comp
      request
  let enumerated : Program _
      (List (ℕ × Fin d)) In (Pins d) :=
    (enumerateFramedList (F_caiChenAdjacentPinnedGroupProgram d)).comp anchor
  let pins : Program _ (List (ℕ × Fin d))
      In (Pins d) :=
    (takeFramedList (Pin_caiChenAdjacentPinnedGroupProgram d)).comp
      (left.fanout enumerated)
  let pinned : Program _
      (List Unit × List (List (Fin d)))
      In (Source d) :=
    (malTsevPrefixPinFoldProgram d default
      operation).comp (source.fanout pins)
  exact (projectSecond Markers_caiChenAdjacentPinnedGroupProgram (Rows_caiChenAdjacentPinnedGroupProgram d)).comp pinned

/-- The pinned frame rows program computes the pinned frame rows. -/
@[simp] theorem adjacentPinnedFrameRowsProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (left : ℕ) (anchor : List (Fin d)) :
    (adjacentPinnedFrameRowsProgram d default
      operation).run
        ((markers, rows), (left, anchor)) =
      ((malTsevPrefixPinFoldProgram d default
        operation).run
          ((markers, rows),
            (anchor.mapIdx fun index value =>
              (index, value)).take left)).2 := by
  simp [adjacentPinnedFrameRowsProgram]

/-- The new first affected level is the old right coordinate. -/
noncomputable def adjacentUnaryGroupProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        (ℕ × List (Fin d)))
      (List (Fin d))
      (Input_caiChenAdjacentPinnedGroupProgram d) (Row_caiChenAdjacentPinnedGroupProgram d) := by
  let In := Input_caiChenAdjacentPinnedGroupProgram d
  let request : Program _
      (ℕ × List (Fin d)) In (Request d) :=
    projectSecond (Source d) (Request d)
  let left : Program _ ℕ In natBitEncoding :=
    (projectFirst natBitEncoding (Row_caiChenAdjacentPinnedGroupProgram d)).comp
      request
  let right : Program _ ℕ In natBitEncoding :=
    successor.comp left
  let indices : Program _ (List ℕ)
      In Indices_caiChenAdjacentPinnedGroupProgram :=
    (singletonFramedList natBitEncoding).comp right
  let frames : Program _
      (List (List (Fin d))) In (Rows_caiChenAdjacentPinnedGroupProgram d) :=
    adjacentPinnedFrameRowsProgram d default
      operation
  exact (boundedProjectedValuesProgram d 1
    default operation).comp
      ((indices.fanout frames).fanout right)

/-- The unary group program computes the unary group. -/
@[simp] theorem adjacentUnaryGroupProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (left : ℕ) (anchor : List (Fin d)) :
    (adjacentUnaryGroupProgram d default
      operation).run
        ((markers, rows), (left, anchor)) =
      (boundedProjectedValuesProgram d 1
        default operation).run
          (([left + 1],
            (adjacentPinnedFrameRowsProgram d default
              operation).run
                ((markers, rows), (left, anchor))),
            left + 1) := by
  simp [adjacentUnaryGroupProgram]

/-- The new second affected level retains only rows with the
anchor's old right colour before projecting to the old left
coordinate. -/
noncomputable def adjacentBinaryGroupProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        (ℕ × List (Fin d)))
      (List (Fin d))
      (Input_caiChenAdjacentPinnedGroupProgram d) (Row_caiChenAdjacentPinnedGroupProgram d) := by
  let In := Input_caiChenAdjacentPinnedGroupProgram d
  let request : Program _
      (ℕ × List (Fin d)) In (Request d) :=
    projectSecond (Source d) (Request d)
  let left : Program _ ℕ In natBitEncoding :=
    (projectFirst natBitEncoding (Row_caiChenAdjacentPinnedGroupProgram d)).comp
      request
  let anchor : Program _ (List (Fin d))
      In (Row_caiChenAdjacentPinnedGroupProgram d) :=
    (projectSecond natBitEncoding (Row_caiChenAdjacentPinnedGroupProgram d)).comp
      request
  let right : Program _ ℕ In natBitEncoding :=
    successor.comp left
  let leftIndex : Program _ (List ℕ)
      In Indices_caiChenAdjacentPinnedGroupProgram :=
    (singletonFramedList natBitEncoding).comp left
  let rightIndex : Program _ (List ℕ)
      In Indices_caiChenAdjacentPinnedGroupProgram :=
    (singletonFramedList natBitEncoding).comp right
  let indices : Program _ (List ℕ)
      In Indices_caiChenAdjacentPinnedGroupProgram :=
    (appendFramedList natBitEncoding).comp
      (leftIndex.fanout rightIndex)
  let fixedValue : Program _ (Fin d)
      In (F_caiChenAdjacentPinnedGroupProgram d) :=
    (selectFramedListGetD (F_caiChenAdjacentPinnedGroupProgram d) default).comp
      (right.fanout anchor)
  let frames : Program _
      (List (List (Fin d))) In (Rows_caiChenAdjacentPinnedGroupProgram d) :=
    adjacentPinnedFrameRowsProgram d default
      operation
  exact (boundedProjectedMatchedValuesProgram d
    default operation).comp
      (((indices.fanout frames).fanout
        (right.fanout fixedValue)).fanout left)

/-- The binary group program computes the binary group. -/
@[simp] theorem adjacentBinaryGroupProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (left : ℕ) (anchor : List (Fin d)) :
    (adjacentBinaryGroupProgram d default
      operation).run
        ((markers, rows), (left, anchor)) =
      (boundedProjectedMatchedValuesProgram d
        default operation).run
          ((([left, left + 1],
            (adjacentPinnedFrameRowsProgram d default
              operation).run
                ((markers, rows), (left, anchor))),
            (left + 1,
              anchor[left + 1]?.getD default)),
            left) := by
  simp [adjacentBinaryGroupProgram]

/-- The physical prefix-pin fold yields complete rows and a typed
frame of the exact anchor-prefix relation. -/
theorem adjacentPinnedFrameRows_certified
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
    (left : Fin n) (anchor : Fin n → Fin d) :
    let pinnedRows :=
      (adjacentPinnedFrameRowsProgram d default
        operation).run
          ((markers, rows),
            (left.val, List.ofFn anchor))
    (∀ row ∈ pinnedRows, row.length = n) ∧
      MalTsevFrame
        (MalTsevPinnedPrefix relation anchor left.val)
          (fun tuple => tuple ∈
            malTsevTypedRows default n pinnedRows) := by
  let pinnedRows :=
    (adjacentPinnedFrameRowsProgram d default
      operation).run
        ((markers, rows),
          (left.val, List.ofFn anchor))
  have hlength : ∀ row ∈ pinnedRows,
      row.length = n := by
    simpa only [pinnedRows,
      adjacentPinnedFrameRowsProgram_run] using
      (malTsevPrefixPinFoldProgram_row_length
        default operation anchor markers hlen
        rows hrows left.val (by omega))
  have hpinned : MalTsevFrame
      (MalTsevPinnedPrefix relation anchor left.val)
      (fun tuple => List.ofFn tuple ∈ pinnedRows) := by
    simpa only [pinnedRows,
      adjacentPinnedFrameRowsProgram_run] using
      (malTsevPrefixPinFoldProgram_isFrame
        default operation hmalTsev relation
        hpreserves anchor markers hlen rows hrows
        hframe left.val (by omega))
  exact ⟨hlength,
    malTsevFrame_typedRows default
      (MalTsevPinnedPrefix relation anchor left.val)
        pinnedRows hlength hpinned⟩

/-- The fully physical unary program prints exactly the new first
affected co-prefix group of a related source anchor. -/
theorem adjacentUnaryGroupProgram_exact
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
    (hnext : right.val = left.val + 1)
    (anchor : Fin n → Fin d)
    (hanchor : relation anchor)
    (candidate : Fin d) :
    candidate ∈
      (adjacentUnaryGroupProgram d default
        operation).run
          ((markers, rows),
            (left.val, List.ofFn anchor)) ↔
      CoPrefixAt
        (SwappedRelation relation left right)
          left (anchor right) candidate := by
  let pinnedRows :=
    (adjacentPinnedFrameRowsProgram d default
      operation).run
        ((markers, rows),
          (left.val, List.ofFn anchor))
  obtain ⟨hlength, htyped⟩ :=
    adjacentPinnedFrameRows_certified default
      operation hmalTsev relation hpreserves
      markers hlen rows hrows hframe left anchor
  have h := boundedProjectedUnaryValues_swapGroup
    default operation hmalTsev relation hpreserves
      left right hnext anchor hanchor
      (malTsevTypedRows default n pinnedRows)
      htyped candidate
  rw [malTsevTypedRows_map_ofFn
    default pinnedRows hlength] at h
  simpa only [adjacentUnaryGroupProgram_run,
    hnext, pinnedRows] using h

/-- The fully physical binary program prints exactly the new second
affected co-prefix group, using the anchor's old right colour as the
filter. -/
theorem adjacentBinaryGroupProgram_exact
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
    (hnext : right.val = left.val + 1)
    (anchor : Fin n → Fin d)
    (hanchor : relation anchor)
    (candidate : Fin d) :
    candidate ∈
      (adjacentBinaryGroupProgram d default
        operation).run
          ((markers, rows),
            (left.val, List.ofFn anchor)) ↔
      CoPrefixAt
        (SwappedRelation relation left right)
          right (anchor left) candidate := by
  let pinnedRows :=
    (adjacentPinnedFrameRowsProgram d default
      operation).run
        ((markers, rows),
          (left.val, List.ofFn anchor))
  obtain ⟨hlength, htyped⟩ :=
    adjacentPinnedFrameRows_certified default
      operation hmalTsev relation hpreserves
      markers hlen rows hrows hframe left anchor
  have h := boundedProjectedMatchedValues_swapGroup
    default operation hmalTsev relation hpreserves
      left right hnext anchor hanchor
      (malTsevTypedRows default n pinnedRows)
      htyped candidate
  rw [malTsevTypedRows_map_ofFn
    default pinnedRows hlength] at h
  have hcell :
      (List.ofFn anchor)[left.val + 1]?.getD
        default = anchor right := by
    rw [← hnext]
    simp
  simpa only [adjacentBinaryGroupProgram_run,
    hnext, pinnedRows, hcell] using h

end SymPlGH.Problem.CaiChen
