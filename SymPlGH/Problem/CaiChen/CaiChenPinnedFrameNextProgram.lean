module

public import SymPlGH.Problem.CaiChen.CaiChenFrameNextValueProgram
public import SymPlGH.Complexity.Structured.MalTsevPrefixPinFoldCorrect
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Source-paid next values after a canonical prefix pin

The `ComputeType` input is a supported prefix. A complete extension
of that prefix gives a physical target row. The source-paid
prefix-pin fold constructs a frame for the pinned relation, and the
next-value scanner enumerates its possible value at the next index.
This module composes those standard TM2 programs. Producing the
complete extension and recursively processing child types remain
separate operations.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity
open SymPlGH.Core

abbrev F_caiChenPinnedFrameNextProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPinnedFrameNextProgram (d : ℕ) := listBitEncoding (F_caiChenPinnedFrameNextProgram d)
abbrev Rows_caiChenPinnedFrameNextProgram (d : ℕ) := listBitEncoding (Row_caiChenPinnedFrameNextProgram d)
abbrev Markers_caiChenPinnedFrameNextProgram := listBitEncoding unitBitEncoding
abbrev State_caiChenPinnedFrameNextProgram (d : ℕ) :=
  prodBitEncoding Markers_caiChenPinnedFrameNextProgram (Rows_caiChenPinnedFrameNextProgram d)
abbrev CaiChenPinnedFrameNextProgram.Request (d : ℕ) :=
  prodBitEncoding natBitEncoding (Row_caiChenPinnedFrameNextProgram d)
open CaiChenPinnedFrameNextProgram
abbrev Input_caiChenPinnedFrameNextProgram (d : ℕ) :=
  prodBitEncoding (State_caiChenPinnedFrameNextProgram d) (Request d)
abbrev Pin_caiChenPinnedFrameNextProgram (d : ℕ) :=
  prodBitEncoding natBitEncoding (F_caiChenPinnedFrameNextProgram d)
abbrev CaiChenPinnedFrameNextProgram.Pins (d : ℕ) :=
  listBitEncoding (Pin_caiChenPinnedFrameNextProgram d)

/-- Pin the first `k` coordinates to a supplied physical target row,
then enumerate the next-coordinate values of the pinned frame. The
program is total for malformed counts, targets, or frame rows. -/
noncomputable def pinnedFrameNextValuesProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        (ℕ × List (Fin d)))
      (List (Fin d))
      (Input_caiChenPinnedFrameNextProgram d) (Row_caiChenPinnedFrameNextProgram d) := by
  let In := Input_caiChenPinnedFrameNextProgram d
  let state : Program _
      (List Unit × List (List (Fin d)))
      In (State_caiChenPinnedFrameNextProgram d) :=
    projectFirst (State_caiChenPinnedFrameNextProgram d) (Request d)
  let request : Program _ (ℕ × List (Fin d))
      In (Request d) :=
    projectSecond (State_caiChenPinnedFrameNextProgram d) (Request d)
  let length : Program _ ℕ In natBitEncoding :=
    (projectFirst natBitEncoding (Row_caiChenPinnedFrameNextProgram d)).comp
      request
  let target : Program _ (List (Fin d)) In
      (Row_caiChenPinnedFrameNextProgram d) :=
    (projectSecond natBitEncoding (Row_caiChenPinnedFrameNextProgram d)).comp
      request
  let indexed : Program _ (List (ℕ × Fin d))
      In (Pins d) :=
    (enumerateFramedList (F_caiChenPinnedFrameNextProgram d)).comp target
  let pins : Program _ (List (ℕ × Fin d))
      In (Pins d) :=
    (takeFramedList (Pin_caiChenPinnedFrameNextProgram d)).comp
      (length.fanout indexed)
  let folded : Program _
      (List Unit × List (List (Fin d)))
      In (State_caiChenPinnedFrameNextProgram d) :=
    (malTsevPrefixPinFoldProgram d default
      operation).comp (state.fanout pins)
  let rows : Program _ (List (List (Fin d)))
      In (Rows_caiChenPinnedFrameNextProgram d) :=
    (projectSecond Markers_caiChenPinnedFrameNextProgram (Rows_caiChenPinnedFrameNextProgram d)).comp
      folded
  exact (frameNextValuesProgram d).comp
    (length.fanout rows)

/-- The next values program computes the next values of a pinned frame. -/
@[simp] theorem pinnedFrameNextValuesProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (length : ℕ) (target : List (Fin d)) :
    (pinnedFrameNextValuesProgram d default
      operation).run
        ((markers, rows), (length, target)) =
      (frameNextValuesProgram d).run
        (length,
          ((malTsevPrefixPinFoldProgram d default
            operation).run
              ((markers, rows),
                ((target.mapIdx fun index value =>
                  (index, value)).take length))).2) := by
  simp [pinnedFrameNextValuesProgram]

/-- For a certified source frame, the compound machine prints
exactly the next values attainable after pinning to a supported
prefix of the supplied complete extension. -/
theorem pinnedFrameNextValuesProgram_exact
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (target : Fin n → Fin d)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (index : Fin n) (value : Fin d) :
    value ∈ (pinnedFrameNextValuesProgram d
        default operation).run
          ((markers, rows),
            (index.val, List.ofFn target)) ↔
      ∃ tuple : Fin n → Fin d,
        MalTsevPinnedPrefix relation target
          index.val tuple ∧
        tuple index = value := by
  let pins := ((List.ofFn target).mapIdx
      fun position entry =>
        (position, entry)).take index.val
  let pinnedRows :=
    ((malTsevPrefixPinFoldProgram d default
      operation).run
        ((markers, rows), pins)).2
  have hrowLength : ∀ row ∈ pinnedRows,
      row.length = n :=
    malTsevPrefixPinFoldProgram_row_length
      default operation target markers hlen
      rows hrows index.val (by omega)
  have hpinned : MalTsevFrame
      (MalTsevPinnedPrefix relation target
        index.val)
      (fun tuple => List.ofFn tuple ∈
        pinnedRows) :=
    malTsevPrefixPinFoldProgram_isFrame
      default operation hmalTsev
      relation hpreserves target markers
      hlen rows hrows hframe index.val
        (by omega)
  have hnext := frameNextValuesProgram_exact_of_rawFrame
    default
    (MalTsevPinnedPrefix relation target
      index.val)
    pinnedRows hrowLength hpinned index value
  simpa only [pinnedFrameNextValuesProgram_run]
    using hnext

end SymPlGH.Problem.CaiChen
