module

public import SymPlGH.Complexity.Structured.MalTsevIndexedPinSemantic

/-!
# A source-paid indexed frame pin

The pin index and value are input data. The program composes
two-coordinate full-witness closure with one ternary round and
pin filter. Given a relation whose earlier coordinates agree, a
supplied frame, and Mal'tsev preservation, its exact printed
output is a frame for the additional indexed pin.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

abbrev MalTsevIndexedPinProgram.F (d : ℕ) := finBitEncoding d
open MalTsevIndexedPinProgram
abbrev MalTsevIndexedPinProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevIndexedPinProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevIndexedPinProgram.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevIndexedPinProgram.Pin (d : ℕ) :=
  prodBitEncoding natBitEncoding (F d)
abbrev MalTsevIndexedPinProgram.Input (d : ℕ) :=
  prodBitEncoding (Pin d)
    (prodBitEncoding Markers (Rows d))

/-- The frame rows after pinning an index to a value. -/
noncomputable def malTsevIndexedPinRows
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (pinIndex : ℕ) (value : Fin d)
    (markers : List Unit)
    (frames : List (List (Fin d))) :
    List (List (Fin d)) :=
  malTsevIndexedPinRoundRows default operation
    pinIndex value markers frames
    (malTsevIndexedPinAvailableRows default
      operation pinIndex value frames markers)

/-- The polynomial-time program sending `((pinIndex, value), (markers, frames))` to
    `malTsevIndexedPinRows default operation pinIndex value markers frames`. -/
noncomputable def malTsevIndexedPinProgram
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
  let pin : Program _ (ℕ × Fin d) In P :=
    projectFirst P (prodBitEncoding M Rs)
  let payload : Program _
      (List Unit × List (List (Fin d)))
      In (prodBitEncoding M Rs) :=
    projectSecond P (prodBitEncoding M Rs)
  let markers : Program _ (List Unit) In M :=
    (projectFirst M Rs).comp payload
  let frames : Program _ (List (List (Fin d))) In Rs :=
    (projectSecond M Rs).comp payload
  let available : Program _ (List (List (Fin d))) In Rs :=
    malTsevIndexedPinAvailableProgram d
      default operation
  exact (malTsevIndexedPinRoundProgram d default
    operation).comp
      (pin.fanout
        (markers.fanout (frames.fanout available)))

/-- The program computes the indexed pin rows. -/
@[simp] theorem malTsevIndexedPinProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (pinIndex : ℕ) (value : Fin d)
    (markers : List Unit)
    (frames : List (List (Fin d))) :
    (malTsevIndexedPinProgram d default
      operation).run
        ((pinIndex, value), (markers, frames)) =
      malTsevIndexedPinRows default operation
        pinIndex value markers frames := by
  simp [malTsevIndexedPinProgram,
    malTsevIndexedPinRows]

/-- For a Mal'tsev operation and a relation whose earlier coordinates are determined, the indexed
    pin of a frame is a frame of the relation with the coordinate pinned. -/
theorem malTsevIndexedPinProgram_isFrame
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation
      (fun tuple => tuple ∈ frames))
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
        (malTsevIndexedPinProgram d default
          operation).run
            ((pinIndex.val, value),
              (markers, frames.map List.ofFn))) := by
  rw [malTsevIndexedPinProgram_run]
  exact malTsevIndexedPinPhysicalRows_isFrame
    default operation hmalTsev relation hpreserves
      frames hframe markers hlen pinIndex value
        hconstant

end SymPlGH.Complexity.Structured
