module

public import SymPlGH.Bridge.FieldPivotRowFoldCorrect
public import SymPlGH.Statement.FieldFirstNonzeroIndexProgram
public import SymPlGH.Complexity.Structured.FinitePiGet
public import SymPlGH.Complexity.Structured.FinitePiPermutation
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# A costed pivot pass for record messages

One coordinate scan selects a nonzero residual and copies its original
labelled row. Exact cancellation changes only the residuals. If the
column is zero, the optional selection is empty and division by zero
gives the identity update.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Statement SymPlGH.Bridge

/-- The original witness and exact original message. -/
abbrev WitnessMessage (K W : Type) (width : ℕ) := W × (Fin width → K)

/-- A working record pairs the original message with its current residual. -/
abbrev ResidualMessage (K W : Type) (width : ℕ) :=
  WitnessMessage K W width × (Fin width → K)

/-- The retained original witnesses and the complete residual list. -/
abbrev MessagePivotState (K W : Type) (width : ℕ) :=
  List (WitnessMessage K W width) × List (ResidualMessage K W width)

/-- The bit encoding of `MessagePivotState P.K W width`. -/
abbrev messagePivotStateBits {d : ℕ} (P : Presentation d) {W : Type}
    (witnessBits : BitEncoding W) (width : ℕ) : BitEncoding (MessagePivotState P.K W width) :=
  let vector := homogeneousFinitePiEncoding P.bitEncoding width
  let original := prodBitEncoding witnessBits vector
  prodBitEncoding (listBitEncoding original) (listBitEncoding (prodBitEncoding original vector))

/-- The target message with the multiple of the source that cancels its entry at the coordinate. -/
def cancelMessageAt {K : Type} [Field K] {width : ℕ}
    (coordinate : Fin width) (target source : Fin width → K) : Fin width → K :=
  target - (target coordinate / source coordinate) • source

variable {d : ℕ} (P : Presentation d) {W : Type} {width : ℕ}

/-- Equality on `P.K` is decidable. -/
local instance recordPivotFieldDecidableEq : DecidableEq P.K :=
  Classical.decEq _

/-- Use the framed numeric pivot operation on the literal
coordinate words of the two finite messages. -/
def cancelMessageProgram (coordinate : Fin width) :
    Program ((Fin width → P.K) × (Fin width → P.K)) (Fin width → P.K)
      (prodBitEncoding (homogeneousFinitePiEncoding P.bitEncoding width)
        (homogeneousFinitePiEncoding P.bitEncoding width))
      (homogeneousFinitePiEncoding P.bitEncoding width) := by
  let vector := homogeneousFinitePiEncoding P.bitEncoding width
  let row := listBitEncoding P.bitEncoding
  let rows := prodBitEncoding row row
  let index := constant rows natBitEncoding coordinate.val
  let raw := P.fieldStoredPivotCancelProgram.comp
    ((projectFirst row row).fanout (index.fanout (projectSecond row row)))
  exact Program.ofPolytime (prodBitEncoding vector vector) vector
    (fun input => cancelMessageAt coordinate input.1 input.2)
    (PolytimeComputable.transport_encoding
      (fun input => (List.ofFn input.1, List.ofFn input.2)) _
      (by
        rintro ⟨target, source⟩
        have left : vector.encode target = row.encode (List.ofFn target) :=
          homogeneousFinitePi_encode_eq_list P.bitEncoding target
        have right : vector.encode source = row.encode (List.ofFn source) :=
          homogeneousFinitePi_encode_eq_list P.bitEncoding source
        simp only [prodBitEncoding_encode, left, right])
      (by
        rintro ⟨target, source⟩
        simp only [raw, Program.comp_run, Program.fanout_run, projectFirst_run,
          projectSecond_run, index, constant_run]
        have exactRow := SymPlGH.Bridge.Presentation.fieldStoredPivotCancel_ofFn
          P (target : Fin width → P.K) (source : Fin width → P.K) coordinate
        exact (congrArg row.encode exactRow).trans
          (homogeneousFinitePi_encode_eq_list P.bitEncoding
            (cancelMessageAt coordinate target source)).symm)
      raw.polytime)

@[simp] theorem cancelMessageProgram_run (coordinate : Fin width)
    (target source : Fin width → P.K) :
    (cancelMessageProgram P coordinate).run (target, source) =
      cancelMessageAt coordinate target source := rfl

def messagePivotColumn (coordinate : Fin width) (rows : List (ResidualMessage P.K W width)) :
    List P.K :=
  rows.map fun row => row.2 coordinate

/-- The index of the first message with a nonzero entry at the coordinate. -/
def messagePivotIndex (coordinate : Fin width) (rows : List (ResidualMessage P.K W width)) : ℕ :=
  P.fieldFirstNonzeroIndexProgram.run (messagePivotColumn P coordinate rows)

/-- The first message with a nonzero entry at the coordinate, if any. -/
def messagePivotAt (coordinate : Fin width) (rows : List (ResidualMessage P.K W width)) :
    Option (ResidualMessage P.K W width) :=
  rows[messagePivotIndex P coordinate rows]?

/-- A selected residual is a real input row and is nonzero in the tested column. -/
theorem messagePivotAt_eq_some (coordinate : Fin width) (rows : List (ResidualMessage P.K W width))
    {row : ResidualMessage P.K W width} (selected : messagePivotAt P coordinate rows = some row) :
    row ∈ rows ∧ row.2 coordinate ≠ 0 := by
  obtain ⟨hin, hrow⟩ := List.getElem?_eq_some_iff.mp selected
  subst row
  refine ⟨List.getElem_mem hin, ?_⟩
  have inColumn : messagePivotIndex P coordinate rows < (messagePivotColumn P coordinate rows).length := by
    rw [messagePivotColumn, List.length_map]
    exact hin
  have hnonzero := P.fieldFirstNonzeroIndex_get_ne_zero
    (messagePivotColumn P coordinate rows) inColumn
  simpa only [messagePivotIndex, messagePivotColumn, List.getElem_map] using hnonzero

/-- An absent pivot means that the whole tested residual column is zero. -/
theorem messagePivotAt_eq_none (coordinate : Fin width) (rows : List (ResidualMessage P.K W width))
    (selected : messagePivotAt P coordinate rows = none) : ∀ row ∈ rows, row.2 coordinate = 0 := by
  intro row member
  by_contra nonzero
  have inBounds := (P.fieldFirstNonzeroIndex_lt_iff (messagePivotColumn P coordinate rows)).mpr
      ⟨row.2 coordinate, List.mem_map.mpr ⟨row, member, rfl⟩, nonzero⟩
  rw [messagePivotColumn, List.length_map] at inBounds
  have inRows : messagePivotIndex P coordinate rows < rows.length := by
    exact inBounds
  simp only [messagePivotAt, List.getElem?_eq_getElem inRows, reduceCtorEq] at selected

variable (witnessBits : BitEncoding W)

/-- Scan one column, add at most one original witness and cancel the
chosen pivot in the full residual list. -/
def messagePivotStepProgram (coordinate : Fin width) :
    Program (MessagePivotState P.K W width) (MessagePivotState P.K W width)
      (messagePivotStateBits P witnessBits width) (messagePivotStateBits P witnessBits width) := by
  let V := homogeneousFinitePiEncoding P.bitEncoding width
  let O := prodBitEncoding witnessBits V
  let R := prodBitEncoding O V
  let OL := listBitEncoding O
  let RL := listBitEncoding R
  let I := messagePivotStateBits P witnessBits width
  let kept := projectFirst OL RL
  let rows := projectSecond OL RL
  let residuals := (mapFramedList (projectSecond O V)).comp rows
  let originals := (mapFramedList (projectFirst O V)).comp rows
  let col := (mapFramedList ((finitePiGet (fun _ => P.bitEncoding) coordinate).comp
    (projectSecond O V))).comp rows
  let pivotIndex := P.fieldFirstNonzeroIndexProgram.comp col
  let source := (selectFramedListGetD V 0).comp (pivotIndex.fanout residuals)
  let drop := (dropVariableFramedList O).comp (pivotIndex.fanout originals)
  let original := (takeFramedList O).comp ((constant I natBitEncoding 1).fanout drop)
  let keptNext := (appendFramedList O).comp (kept.fanout original)
  let old := projectSecond V R
  let pivot := projectFirst V R
  let update := (cancelMessageProgram P coordinate).comp
    (((projectSecond O V).comp old).fanout pivot)
  let client := ((projectFirst O V).comp old).fanout update
  exact keptNext.fanout ((retainedWordRow client).comp (source.fanout rows))

/-- One pivot step records the pivot row at the coordinate, if any, and cancels that coordinate in
    every row using the pivot's message. -/
theorem messagePivotStepProgram_run (coordinate : Fin width) (state : MessagePivotState P.K W width) :
    (messagePivotStepProgram P witnessBits coordinate).run state =
      let pivot := messagePivotAt P coordinate state.2
      let source := (pivot.map Prod.snd).getD 0
      (state.1 ++ (pivot.map Prod.fst).toList,
        state.2.map fun row => (row.1, cancelMessageAt coordinate row.2 source)) := by
  simp only [messagePivotStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, retainedWordRow_run, mapFramedList_run,
    selectFramedListGetD_run, dropVariableFramedList_run, takeFramedList_run, appendFramedList_run,
    constant_run, cancelMessageProgram_run, List.take_one, List.head?_drop,
    List.getElem?_map, messagePivotAt, messagePivotIndex]
  rfl

end SymPlGH.Record
