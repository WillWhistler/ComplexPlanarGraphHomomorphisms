module

public import SymPlGH.Complexity.Structured.MalTsevFrameRowsBridge

/-!
# Indexed pinning with immediate small-frame compression

This is the polynomially reusable prefix step. The indexed pin
prints a frame, then deterministic normalization reduces it to at
most n*d full rows before another pin is attempted. Both stages
are standard-TM2 programs with physical list sources.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

abbrev MalTsevIndexedPinCompressedProgram.F (d : ℕ) := finBitEncoding d
open MalTsevIndexedPinCompressedProgram
abbrev MalTsevIndexedPinCompressedProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevIndexedPinCompressedProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevIndexedPinCompressedProgram.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevIndexedPinCompressedProgram.Pin (d : ℕ) :=
  prodBitEncoding natBitEncoding (F d)
abbrev MalTsevIndexedPinCompressedProgram.Input (d : ℕ) :=
  prodBitEncoding (Pin d)
    (prodBitEncoding Markers (Rows d))

/-- The compressed frame rows after pinning an index to a value. -/
noncomputable def malTsevIndexedPinCompressedRows
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (pinIndex : ℕ) (value : Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    List (List (Fin d)) :=
  malTsevCompressedFrameRows d operation markers
    (malTsevIndexedPinRows default operation
      pinIndex value markers rows)

/-- The polynomial-time program sending `((pinIndex, value), (markers, rows))` to
    `malTsevIndexedPinCompressedRows default operation pinIndex value markers rows`. -/
noncomputable def malTsevIndexedPinCompressedProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((ℕ × Fin d) ×
        (List Unit × List (List (Fin d))))
      (List (List (Fin d)))
      (Input d) (Rows d) := by
  let P := Pin d
  let M := Markers
  let Rs := Rows d
  let In := Input d
  let payload : Program _
      (List Unit × List (List (Fin d))) In
      (prodBitEncoding M Rs) :=
    projectSecond P (prodBitEncoding M Rs)
  let markers : Program _ (List Unit) In M :=
    (projectFirst M Rs).comp payload
  let pinned : Program _
      (List (List (Fin d))) In Rs :=
    malTsevIndexedPinProgram d default operation
  exact (malTsevCompressedFrameProgram d operation).comp
    (markers.fanout pinned)

/-- The program computes the compressed indexed-pin rows. -/
@[simp] theorem malTsevIndexedPinCompressedProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (pinIndex : ℕ) (value : Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    (malTsevIndexedPinCompressedProgram d default
      operation).run
        ((pinIndex, value), (markers, rows)) =
      malTsevIndexedPinCompressedRows default
        operation pinIndex value markers rows := by
  simp [malTsevIndexedPinCompressedProgram,
    malTsevIndexedPinCompressedRows]

/-- For a Mal'tsev operation, the compressed indexed pin of a frame is a frame of the relation with
    the coordinate pinned. -/
theorem malTsevIndexedPinCompressedProgram_isFrame
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (markers : List Unit) (hlen : markers.length = n)
    (pinIndex : Fin n) (value : Fin d)
    (hconstant : ∀ first second,
      relation first → relation second →
      ∀ j : Fin n, j.val < pinIndex.val →
        first j = second j) :
    MalTsevFrame
      (fun tuple => relation tuple ∧
        tuple pinIndex = value)
      (fun tuple => List.ofFn tuple ∈
        (malTsevIndexedPinCompressedProgram d
          default operation).run
            ((pinIndex.val, value),
              (markers, rows))) := by
  rw [malTsevIndexedPinCompressedProgram_run]
  let pinned := malTsevIndexedPinRows default operation
    pinIndex.val value markers rows
  have hpinnedFrame : MalTsevFrame
      (fun tuple => relation tuple ∧
        tuple pinIndex = value)
      (fun tuple => List.ofFn tuple ∈ pinned) := by
    simpa only [malTsevIndexedPinProgram_run,
      pinned] using
      (malTsevIndexedPinProgram_isFrame_onRows
      default operation hmalTsev relation hpreserves
        rows hrows hframe markers hlen pinIndex
          value hconstant)
  have hpinnedLength : ∀ row ∈ pinned,
      row.length = n := by
    intro row hrow
    have hprogram : row ∈
        (malTsevIndexedPinProgram d default
          operation).run
            ((pinIndex.val, value),
              (markers, rows)) := by
      simpa only [malTsevIndexedPinProgram_run,
        pinned] using hrow
    exact malTsevIndexedPinProgram_row_length
      default operation relation hpreserves
        rows hrows hframe markers pinIndex value
          row hprogram
  have hpinPreserves : SymPlGH.PreservesRelation
      operation (fun tuple =>
        relation tuple ∧ tuple pinIndex = value) := by
    intro first second third hfirst hsecond hthird
    refine ⟨hpreserves first second third
      hfirst.1 hsecond.1 hthird.1, ?_⟩
    change operation (first pinIndex) (second pinIndex)
      (third pinIndex) = value
    rw [hfirst.2, hsecond.2, hthird.2,
      hmalTsev.1]
  have hresult :=
    malTsevCompressedFrameProgram_isFrame_onRows
    default operation hmalTsev
      (fun tuple => relation tuple ∧
        tuple pinIndex = value)
      hpinPreserves pinned hpinnedLength
        hpinnedFrame markers hlen
          (Nat.zero_lt_of_lt pinIndex.isLt)
  rw [malTsevCompressedFrameProgram_run] at hresult
  exact hresult

/-- The compressed indexed pin has at most `n * d` rows, where `n` is the number of markers. -/
theorem malTsevIndexedPinCompressedProgram_rowCount_le
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (pinIndex : ℕ) (value : Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    ((malTsevIndexedPinCompressedProgram d default
      operation).run
        ((pinIndex, value), (markers, rows))).length ≤
      markers.length * d := by
  rw [malTsevIndexedPinCompressedProgram_run]
  exact malTsevCompressedFrameRows_card_le d operation
    markers _

/-- Every row of the compressed indexed pin has length the number of markers. -/
theorem malTsevIndexedPinCompressedProgram_row_length
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (pinIndex : ℕ) (value : Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (row : List (Fin d))
    (hrow : row ∈
      (malTsevIndexedPinCompressedProgram d default
        operation).run
          ((pinIndex, value), (markers, rows))) :
    row.length = markers.length := by
  rw [malTsevIndexedPinCompressedProgram_run] at hrow
  exact malTsevCompressedFrameRows_row_length
    d operation markers _ row hrow

end SymPlGH.Complexity.Structured
