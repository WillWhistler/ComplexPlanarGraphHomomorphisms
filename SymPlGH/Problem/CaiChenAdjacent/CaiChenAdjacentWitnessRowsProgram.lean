module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentPinnedGroupProgram
public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentRowSwapProgram
public import SymPlGH.Complexity.Structured.MalTsevProjectedWitnessFilter

/-!
# Source-paid full witnesses for adjacent-swap groups

The value-only group programs identify which coordinate colours to
remove. A frame writer also needs full related rows: one for each
projected key, pinned to the selected anchor prefix. These programs
print the entire unary or same-old-`b` binary projected closure and
physically exchange the adjacent coordinates in every complete row.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdjacentWitnessRowsProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdjacentWitnessRowsProgram (d : ℕ) := listBitEncoding (F_caiChenAdjacentWitnessRowsProgram d)
abbrev Rows_caiChenAdjacentWitnessRowsProgram (d : ℕ) := listBitEncoding (Row_caiChenAdjacentWitnessRowsProgram d)
abbrev Markers_caiChenAdjacentWitnessRowsProgram := listBitEncoding unitBitEncoding
abbrev CaiChenAdjacentWitnessRowsProgram.Source (d : ℕ) :=
  prodBitEncoding Markers_caiChenAdjacentWitnessRowsProgram (Rows_caiChenAdjacentWitnessRowsProgram d)
open CaiChenAdjacentWitnessRowsProgram
abbrev CaiChenAdjacentWitnessRowsProgram.Request (d : ℕ) :=
  prodBitEncoding natBitEncoding (Row_caiChenAdjacentWitnessRowsProgram d)
abbrev Input_caiChenAdjacentWitnessRowsProgram (d : ℕ) :=
  prodBitEncoding (Source d) (Request d)
abbrev Indices_caiChenAdjacentWitnessRowsProgram := listBitEncoding natBitEncoding

/-- Old-order complete witness rows for the new first affected
level, before physically exchanging the two coordinates. -/
noncomputable def adjacentUnaryOldWitnessRowsProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        (ℕ × List (Fin d)))
      (List (List (Fin d)))
      (Input_caiChenAdjacentWitnessRowsProgram d) (Rows_caiChenAdjacentWitnessRowsProgram d) := by
  let In := Input_caiChenAdjacentWitnessRowsProgram d
  let request : Program _
      (ℕ × List (Fin d)) In (Request d) :=
    projectSecond (Source d) (Request d)
  let left : Program _ ℕ In natBitEncoding :=
    (projectFirst natBitEncoding (Row_caiChenAdjacentWitnessRowsProgram d)).comp
      request
  let right : Program _ ℕ In natBitEncoding :=
    successor.comp left
  let indices : Program _ (List ℕ)
      In Indices_caiChenAdjacentWitnessRowsProgram :=
    (singletonFramedList natBitEncoding).comp right
  let pinned : Program _
      (List (List (Fin d))) In (Rows_caiChenAdjacentWitnessRowsProgram d) :=
    adjacentPinnedFrameRowsProgram d default
      operation
  exact (malTsevProjectedWitnessBoundedProgram
    d 1 default operation).comp
      (indices.fanout pinned)

/-- The witness rows program computes the old unary witness rows. -/
@[simp] theorem adjacentUnaryOldWitnessRowsProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (left : ℕ) (anchor : List (Fin d)) :
    (adjacentUnaryOldWitnessRowsProgram d default
      operation).run
        ((markers, rows), (left, anchor)) =
      (malTsevProjectedWitnessBoundedProgram d
        1 default operation).run
          ([left + 1],
            (adjacentPinnedFrameRowsProgram d
              default operation).run
                ((markers, rows), (left, anchor))) := by
  simp [adjacentUnaryOldWitnessRowsProgram]

/-- Old-order complete witness rows for the new second affected
level, retaining exactly the anchor's old right colour. -/
noncomputable def adjacentBinaryOldWitnessRowsProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        (ℕ × List (Fin d)))
      (List (List (Fin d)))
      (Input_caiChenAdjacentWitnessRowsProgram d) (Rows_caiChenAdjacentWitnessRowsProgram d) := by
  let In := Input_caiChenAdjacentWitnessRowsProgram d
  let request : Program _
      (ℕ × List (Fin d)) In (Request d) :=
    projectSecond (Source d) (Request d)
  let left : Program _ ℕ In natBitEncoding :=
    (projectFirst natBitEncoding (Row_caiChenAdjacentWitnessRowsProgram d)).comp
      request
  let anchor : Program _ (List (Fin d))
      In (Row_caiChenAdjacentWitnessRowsProgram d) :=
    (projectSecond natBitEncoding (Row_caiChenAdjacentWitnessRowsProgram d)).comp
      request
  let right : Program _ ℕ In natBitEncoding :=
    successor.comp left
  let leftIndex : Program _ (List ℕ)
      In Indices_caiChenAdjacentWitnessRowsProgram :=
    (singletonFramedList natBitEncoding).comp left
  let rightIndex : Program _ (List ℕ)
      In Indices_caiChenAdjacentWitnessRowsProgram :=
    (singletonFramedList natBitEncoding).comp right
  let projected : Program _ (List ℕ)
      In Indices_caiChenAdjacentWitnessRowsProgram :=
    (appendFramedList natBitEncoding).comp
      (leftIndex.fanout rightIndex)
  let allowedValue : Program _ (Fin d)
      In (F_caiChenAdjacentWitnessRowsProgram d) :=
    (selectFramedListGetD (F_caiChenAdjacentWitnessRowsProgram d) default).comp
      (right.fanout anchor)
  let filterIndices : Program _ (List ℕ)
      In Indices_caiChenAdjacentWitnessRowsProgram := rightIndex
  let allowed : Program _
      (List (List (Fin d))) In (Rows_caiChenAdjacentWitnessRowsProgram d) :=
    (singletonFramedList (Row_caiChenAdjacentWitnessRowsProgram d)).comp
      ((singletonFramedList (F_caiChenAdjacentWitnessRowsProgram d)).comp
        allowedValue)
  let pinned : Program _
      (List (List (Fin d))) In (Rows_caiChenAdjacentWitnessRowsProgram d) :=
    adjacentPinnedFrameRowsProgram d default
      operation
  let closure : Program _
      (List (List (Fin d))) In (Rows_caiChenAdjacentWitnessRowsProgram d) :=
    (malTsevProjectedWitnessBoundedProgram d
      2 default operation).comp
        (projected.fanout pinned)
  exact (malTsevFilterProjectedWitnessesProgram
    d default).comp
      ((filterIndices.fanout allowed).fanout closure)

/-- The old binary witness rows program computes the bounded Mal'tsev projected witnesses of the
    pinned frame rows on columns `left` and `left + 1`, then keeps those whose column `left + 1`
    agrees with the anchor. -/
@[simp] theorem adjacentBinaryOldWitnessRowsProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (left : ℕ) (anchor : List (Fin d)) :
    (adjacentBinaryOldWitnessRowsProgram d
      default operation).run
        ((markers, rows), (left, anchor)) =
      (malTsevFilterProjectedWitnessesProgram d
        default).run
          (([left + 1],
            [[anchor[left + 1]?.getD default]]),
            (malTsevProjectedWitnessBoundedProgram d
              2 default operation).run
                ([left, left + 1],
                  (adjacentPinnedFrameRowsProgram d
                    default operation).run
                      ((markers, rows),
                        (left, anchor)))) := by
  simp [adjacentBinaryOldWitnessRowsProgram]

/-- Swapped complete witness rows for the new first affected level. -/
noncomputable def adjacentUnaryWitnessRowsProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        (ℕ × List (Fin d)))
      (List (List (Fin d)))
      (Input_caiChenAdjacentWitnessRowsProgram d) (Rows_caiChenAdjacentWitnessRowsProgram d) := by
  let In := Input_caiChenAdjacentWitnessRowsProgram d
  let request : Program _
      (ℕ × List (Fin d)) In (Request d) :=
    projectSecond (Source d) (Request d)
  let left : Program _ ℕ In natBitEncoding :=
    (projectFirst natBitEncoding (Row_caiChenAdjacentWitnessRowsProgram d)).comp
      request
  let right : Program _ ℕ In natBitEncoding :=
    successor.comp left
  let pair : Program _ (ℕ × ℕ) In
      (prodBitEncoding natBitEncoding
        natBitEncoding) :=
    left.fanout right
  exact (adjacentSwapRowsProgram d default).comp
    ((adjacentUnaryOldWitnessRowsProgram d default
      operation).fanout pair)

/-- The unary witness rows program swaps columns `left` and `left + 1` in the rows of the old unary
    witness rows program. -/
@[simp] theorem adjacentUnaryWitnessRowsProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (left : ℕ) (anchor : List (Fin d)) :
    (adjacentUnaryWitnessRowsProgram d default
      operation).run
        ((markers, rows), (left, anchor)) =
      (adjacentSwapRowsProgram d default).run
        ((adjacentUnaryOldWitnessRowsProgram d
          default operation).run
            ((markers, rows), (left, anchor)),
          (left, left + 1)) := by
  simp [adjacentUnaryWitnessRowsProgram]

/-- Swapped complete witness rows for the new second affected level. -/
noncomputable def adjacentBinaryWitnessRowsProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        (ℕ × List (Fin d)))
      (List (List (Fin d)))
      (Input_caiChenAdjacentWitnessRowsProgram d) (Rows_caiChenAdjacentWitnessRowsProgram d) := by
  let In := Input_caiChenAdjacentWitnessRowsProgram d
  let request : Program _
      (ℕ × List (Fin d)) In (Request d) :=
    projectSecond (Source d) (Request d)
  let left : Program _ ℕ In natBitEncoding :=
    (projectFirst natBitEncoding (Row_caiChenAdjacentWitnessRowsProgram d)).comp
      request
  let right : Program _ ℕ In natBitEncoding :=
    successor.comp left
  let pair : Program _ (ℕ × ℕ) In
      (prodBitEncoding natBitEncoding
        natBitEncoding) :=
    left.fanout right
  exact (adjacentSwapRowsProgram d default).comp
    ((adjacentBinaryOldWitnessRowsProgram d default
      operation).fanout pair)

/-- The binary witness rows program swaps columns `left` and `left + 1` in the rows of the old
    binary witness rows program. -/
@[simp] theorem adjacentBinaryWitnessRowsProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (left : ℕ) (anchor : List (Fin d)) :
    (adjacentBinaryWitnessRowsProgram d default
      operation).run
        ((markers, rows), (left, anchor)) =
      (adjacentSwapRowsProgram d default).run
        ((adjacentBinaryOldWitnessRowsProgram d
          default operation).run
            ((markers, rows), (left, anchor)),
          (left, left + 1)) := by
  simp [adjacentBinaryWitnessRowsProgram]

/-- The unary group-value list is exactly the right-coordinate
projection of its physically printed old-order witness rows. This
identity holds even on malformed input. -/
theorem adjacentUnaryGroup_mem_iff_oldWitnessRow
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (left : ℕ) (anchor : List (Fin d))
    (candidate : Fin d) :
    candidate ∈
      (adjacentUnaryGroupProgram d default
        operation).run
          ((markers, rows), (left, anchor)) ↔
      ∃ row ∈
        (adjacentUnaryOldWitnessRowsProgram d
          default operation).run
            ((markers, rows), (left, anchor)),
        row[left + 1]? = some candidate := by
  rw [adjacentUnaryGroupProgram_run,
    boundedProjectedValuesProgram_run,
    mem_frameNextValuesProgram_run,
    adjacentUnaryOldWitnessRowsProgram_run]

/-- The binary group-value list is exactly the left-coordinate
projection of its physically filtered old-order witness rows. -/
theorem adjacentBinaryGroup_mem_iff_oldWitnessRow
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (left : ℕ) (anchor : List (Fin d))
    (candidate : Fin d) :
    candidate ∈
      (adjacentBinaryGroupProgram d default
        operation).run
          ((markers, rows), (left, anchor)) ↔
      ∃ row ∈
        (adjacentBinaryOldWitnessRowsProgram d
          default operation).run
            ((markers, rows), (left, anchor)),
        row[left]? = some candidate := by
  rw [adjacentBinaryGroupProgram_run,
    boundedProjectedMatchedValuesProgram_run,
    malTsevFilterProjectedWitnessesProgram_run,
    mem_frameNextValuesProgram_run,
    adjacentBinaryOldWitnessRowsProgram_run,
    malTsevFilterProjectedWitnessesProgram_run]

/-- Every unary group witness row is a complete tuple in the
swapped source relation. The physical prefix pin and bounded
closure cannot introduce an unrelated row. -/
theorem adjacentUnaryWitnessRowsProgram_sound_pinned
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
    (output : List (Fin d))
    (houtput : output ∈
      (adjacentUnaryWitnessRowsProgram d default
        operation).run
          ((markers, rows),
            (left.val, List.ofFn anchor))) :
    ∃ tuple : Fin n → Fin d,
      output = List.ofFn tuple ∧
        SwappedRelation
          (MalTsevPinnedPrefix relation anchor
            left.val) left right tuple := by
  let pinnedRows :=
    (adjacentPinnedFrameRowsProgram d default
      operation).run
        ((markers, rows),
          (left.val, List.ofFn anchor))
  let oldRows :=
    (adjacentUnaryOldWitnessRowsProgram d
      default operation).run
        ((markers, rows),
          (left.val, List.ofFn anchor))
  obtain ⟨hpinnedLength, hpinnedFrame⟩ :=
    adjacentPinnedFrameRows_certified default
      operation hmalTsev relation hpreserves
      markers hlen rows hrows hframe left anchor
  have hOldSound : ∀ row ∈ oldRows,
      ∃ tuple : Fin n → Fin d,
        row = List.ofFn tuple ∧
          MalTsevPinnedPrefix relation anchor
            left.val tuple := by
    intro row hrow
    have hBound : row ∈
        (malTsevProjectedWitnessBoundedProgram d
          1 default operation).run
            ([right.val], pinnedRows) := by
      simpa only [oldRows,
        adjacentUnaryOldWitnessRowsProgram_run,
        hnext, pinnedRows] using hrow
    have hTyped : row ∈
        (malTsevProjectedWitnessBoundedProgram d
          1 default operation).run
            ([right.val],
              (malTsevTypedRows default n
                pinnedRows).map List.ofFn) := by
      simpa only [malTsevTypedRows_map_ofFn
        default pinnedRows hpinnedLength] using hBound
    obtain ⟨tuple, hsame, hpin⟩ :=
      boundedProjectedRows_sound default operation
        (MalTsevPinnedPrefix relation anchor left.val)
        (malTsevPinnedPrefix_preserves operation
          hmalTsev relation hpreserves anchor left.val)
        (malTsevTypedRows default n pinnedRows)
        hpinnedFrame.subset [right.val] row
          (by simpa using hTyped)
    exact ⟨tuple, hsame, hpin⟩
  apply adjacentSwapRowsProgram_sound
    default
      (MalTsevPinnedPrefix relation anchor left.val)
      oldRows hOldSound left right output
  simpa only [adjacentUnaryWitnessRowsProgram_run,
    hnext, oldRows] using houtput

/-- Every filtered binary group witness row is a complete tuple in
the swapped source relation. -/
theorem adjacentBinaryWitnessRowsProgram_sound_pinned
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
    (output : List (Fin d))
    (houtput : output ∈
      (adjacentBinaryWitnessRowsProgram d default
        operation).run
          ((markers, rows),
            (left.val, List.ofFn anchor))) :
    ∃ tuple : Fin n → Fin d,
      output = List.ofFn tuple ∧
        SwappedRelation
          (MalTsevPinnedPrefix relation anchor
            left.val) left right tuple := by
  let pinnedRows :=
    (adjacentPinnedFrameRowsProgram d default
      operation).run
        ((markers, rows),
          (left.val, List.ofFn anchor))
  let oldRows :=
    (adjacentBinaryOldWitnessRowsProgram d
      default operation).run
        ((markers, rows),
          (left.val, List.ofFn anchor))
  obtain ⟨hpinnedLength, hpinnedFrame⟩ :=
    adjacentPinnedFrameRows_certified default
      operation hmalTsev relation hpreserves
      markers hlen rows hrows hframe left anchor
  have hOldSound : ∀ row ∈ oldRows,
      ∃ tuple : Fin n → Fin d,
        row = List.ofFn tuple ∧
          MalTsevPinnedPrefix relation anchor
            left.val tuple := by
    intro row hrow
    have hfiltered : row ∈
        malTsevFilterProjectedWitnesses default
          [right.val]
          [[(List.ofFn anchor)[right.val]?.getD
            default]]
          ((malTsevProjectedWitnessBoundedProgram
            d 2 default operation).run
              ([left.val, right.val],
                pinnedRows)) := by
      simpa only [oldRows,
        adjacentBinaryOldWitnessRowsProgram_run,
        malTsevFilterProjectedWitnessesProgram_run,
        hnext, pinnedRows] using hrow
    have hBound : row ∈
        (malTsevProjectedWitnessBoundedProgram d
          2 default operation).run
            ([left.val, right.val],
              pinnedRows) :=
      malTsevFilterProjectedWitnesses_subset
        default [right.val]
          [[(List.ofFn anchor)[right.val]?.getD
            default]] _ row hfiltered
    have hTyped : row ∈
        (malTsevProjectedWitnessBoundedProgram d
          2 default operation).run
            ([left.val, right.val],
              (malTsevTypedRows default n
                pinnedRows).map List.ofFn) := by
      simpa only [malTsevTypedRows_map_ofFn
        default pinnedRows hpinnedLength] using hBound
    obtain ⟨tuple, hsame, hpin⟩ :=
      boundedProjectedRows_sound default operation
        (MalTsevPinnedPrefix relation anchor left.val)
        (malTsevPinnedPrefix_preserves operation
          hmalTsev relation hpreserves anchor left.val)
        (malTsevTypedRows default n pinnedRows)
        hpinnedFrame.subset [left.val, right.val]
          row (by simpa using hTyped)
    exact ⟨tuple, hsame, hpin⟩
  apply adjacentSwapRowsProgram_sound
    default
      (MalTsevPinnedPrefix relation anchor left.val)
      oldRows hOldSound left right output
  simpa only [adjacentBinaryWitnessRowsProgram_run,
    hnext, oldRows] using houtput

/-- A unary group batch contains only related tuples in the swapped
source relation. -/
theorem adjacentUnaryWitnessRowsProgram_sound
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
    (output : List (Fin d))
    (houtput : output ∈
      (adjacentUnaryWitnessRowsProgram d default
        operation).run
          ((markers, rows),
            (left.val, List.ofFn anchor))) :
    ∃ tuple : Fin n → Fin d,
      output = List.ofFn tuple ∧
        SwappedRelation relation left right tuple := by
  obtain ⟨tuple, hrow, hpin⟩ :=
    adjacentUnaryWitnessRowsProgram_sound_pinned
      default operation hmalTsev relation
      hpreserves markers hlen rows hrows hframe
      left right hnext anchor output houtput
  exact ⟨tuple, hrow, hpin.1⟩

/-- A filtered binary group batch contains only related tuples in
the swapped source relation. -/
theorem adjacentBinaryWitnessRowsProgram_sound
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
    (output : List (Fin d))
    (houtput : output ∈
      (adjacentBinaryWitnessRowsProgram d default
        operation).run
          ((markers, rows),
            (left.val, List.ofFn anchor))) :
    ∃ tuple : Fin n → Fin d,
      output = List.ofFn tuple ∧
        SwappedRelation relation left right tuple := by
  obtain ⟨tuple, hrow, hpin⟩ :=
    adjacentBinaryWitnessRowsProgram_sound_pinned
      default operation hmalTsev relation
      hpreserves markers hlen rows hrows hframe
      left right hnext anchor output houtput
  exact ⟨tuple, hrow, hpin.1⟩

end SymPlGH.Problem.CaiChen
