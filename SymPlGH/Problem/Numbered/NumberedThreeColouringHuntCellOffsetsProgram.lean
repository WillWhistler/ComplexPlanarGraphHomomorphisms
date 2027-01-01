module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntCellOffsets
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import Mathlib.Tactic

/-!
# Source-paid variable offsets for the Hunt cell forest

The offset of cell `i` is `64*i + 2*(number of marked cells before i)`.
The program scans the actual prefixProgram, filters its marked requests, and
counts both framed lists. The list program retains the whole source
schedule while visiting its physically numbered entries.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram

open SymPlGH.Problem
open SymPlGH.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule

abbrev N_numberedThreeColouringHuntCellOffsetsProgram := natBitEncoding
abbrev NumberedThreeColouringHuntCellOffsetsProgram.Cell := prodBitEncoding N_numberedThreeColouringHuntCellOffsetsProgram N_numberedThreeColouringHuntCellOffsetsProgram
open NumberedThreeColouringHuntCellOffsetsProgram
abbrev Mark_numberedThreeColouringHuntCellOffsetsProgram := prodBitEncoding Cell boolBitEncoding
abbrev Marks_numberedThreeColouringHuntCellOffsetsProgram := listBitEncoding Mark_numberedThreeColouringHuntCellOffsetsProgram
abbrev IndexedMark := prodBitEncoding N_numberedThreeColouringHuntCellOffsetsProgram Mark_numberedThreeColouringHuntCellOffsetsProgram
abbrev IndexedMarks := listBitEncoding IndexedMark
abbrev OffsetInput := prodBitEncoding N_numberedThreeColouringHuntCellOffsetsProgram Marks_numberedThreeColouringHuntCellOffsetsProgram
abbrev RetainedInput := prodBitEncoding Marks_numberedThreeColouringHuntCellOffsetsProgram IndexedMark

noncomputable def markedRequestPredicate :
    Program ((ℕ × ℕ) × Bool) Bool Mark_numberedThreeColouringHuntCellOffsetsProgram boolBitEncoding :=
  projectSecond Cell boolBitEncoding

/-- The polynomial-time program sending `(index, requests)` to `huntCellBlockOffset requests
    index`. -/
noncomputable def huntCellBlockOffsetProgram :
    Program (ℕ × List ((ℕ × ℕ) × Bool)) ℕ
      OffsetInput N_numberedThreeColouringHuntCellOffsetsProgram := by
  let prefixProgram : Program _ _ OffsetInput Marks_numberedThreeColouringHuntCellOffsetsProgram := takeFramedList Mark_numberedThreeColouringHuntCellOffsetsProgram
  let countPrefix : Program _ _ OffsetInput N_numberedThreeColouringHuntCellOffsetsProgram :=
    (lengthFramedList Mark_numberedThreeColouringHuntCellOffsetsProgram).comp prefixProgram
  let countMarked : Program _ _ OffsetInput N_numberedThreeColouringHuntCellOffsetsProgram :=
    (lengthFramedList Mark_numberedThreeColouringHuntCellOffsetsProgram).comp
      ((filterFramedList markedRequestPredicate).comp prefixProgram)
  let base : Program _ _ OffsetInput N_numberedThreeColouringHuntCellOffsetsProgram :=
    multiplication.comp
      ((constant OffsetInput N_numberedThreeColouringHuntCellOffsetsProgram 64).fanout countPrefix)
  let extra : Program _ _ OffsetInput N_numberedThreeColouringHuntCellOffsetsProgram :=
    multiplication.comp
      ((constant OffsetInput N_numberedThreeColouringHuntCellOffsetsProgram 2).fanout countMarked)
  exact (add.comp (base.fanout extra)).transport
    (fun input => huntCellBlockOffset input.2 input.1)
    (by
      rintro ⟨index, requests⟩
      have hformula := huntCellBlockOffset_formula requests index
      have hmark : markedRequestPredicate.run =
          (fun request : (ℕ × ℕ) × Bool => request.2) := rfl
      simpa [base, extra, countPrefix, countMarked,
        prefixProgram, hmark] using hformula.symm)

/-- Running `huntCellBlockOffsetProgram` on `(index, requests)` returns `huntCellBlockOffset
    requests index`. -/
@[simp] theorem huntCellBlockOffsetProgram_run
    (index : ℕ) (requests : List ((ℕ × ℕ) × Bool)) :
    huntCellBlockOffsetProgram.run (index, requests) =
      huntCellBlockOffset requests index := rfl

noncomputable def huntCellIndexedOffsetProgram :
    Program
      (List ((ℕ × ℕ) × Bool) × (ℕ × ((ℕ × ℕ) × Bool)))
      ℕ RetainedInput N_numberedThreeColouringHuntCellOffsetsProgram := by
  let retained : Program _ _ RetainedInput Marks_numberedThreeColouringHuntCellOffsetsProgram :=
    projectFirst Marks_numberedThreeColouringHuntCellOffsetsProgram IndexedMark
  let indexed : Program _ _ RetainedInput IndexedMark :=
    projectSecond Marks_numberedThreeColouringHuntCellOffsetsProgram IndexedMark
  let index : Program _ _ RetainedInput N_numberedThreeColouringHuntCellOffsetsProgram :=
    (projectFirst N_numberedThreeColouringHuntCellOffsetsProgram Mark_numberedThreeColouringHuntCellOffsetsProgram).comp indexed
  exact huntCellBlockOffsetProgram.comp (index.fanout retained)

theorem map_mapIdx
    {α β γ : Type*}
    (entries : List α) (f : ℕ → α → β) (g : β → γ) :
    (entries.mapIdx f).map g =
      entries.mapIdx (fun index entry => g (f index entry)) := by
  induction entries generalizing f with
  | nil => rfl
  | cons entry rest ih =>
      simp only [List.mapIdx_cons, List.map_cons]
      exact congrArg (List.cons (g (f 0 entry)))
        (ih (fun index item => f (index + 1) item))

/-- The polynomial-time program sending `requests` to `requests.mapIdx fun index _ =>
    huntCellBlockOffset requests index`. -/
noncomputable def huntCellBlockOffsetsProgram :
    Program (List ((ℕ × ℕ) × Bool)) (List ℕ)
      Marks_numberedThreeColouringHuntCellOffsetsProgram (listBitEncoding N_numberedThreeColouringHuntCellOffsetsProgram) := by
  let numbered : Program _ _ Marks_numberedThreeColouringHuntCellOffsetsProgram IndexedMarks :=
    enumerateFramedList Mark_numberedThreeColouringHuntCellOffsetsProgram
  let input : Program _ _ Marks_numberedThreeColouringHuntCellOffsetsProgram
      (prodBitEncoding Marks_numberedThreeColouringHuntCellOffsetsProgram IndexedMarks) :=
    (Program.identity Marks_numberedThreeColouringHuntCellOffsetsProgram).fanout numbered
  exact ((retainedWordRow huntCellIndexedOffsetProgram).comp input).transport
    (fun requests =>
      requests.mapIdx fun index _ => huntCellBlockOffset requests index)
    (by
      intro requests
      simp [input, numbered, huntCellIndexedOffsetProgram,
        huntCellBlockOffsetProgram, map_mapIdx])

/-- Running `huntCellBlockOffsetsProgram` on `requests` returns `requests.mapIdx fun index _ =>
    huntCellBlockOffset requests index`. -/
@[simp] theorem huntCellBlockOffsetsProgram_run
    (requests : List ((ℕ × ℕ) × Bool)) :
    huntCellBlockOffsetsProgram.run requests =
      requests.mapIdx fun index _ =>
        huntCellBlockOffset requests index := rfl

/-- The program printing the dart offsets of the Hunt cells of a graph. -/
noncomputable def graphHuntCellBlockOffsetsProgram :
    Program NumberedThreeColouringGraph (List ℕ)
      numberedThreeColouringBitEncoding (listBitEncoding N_numberedThreeColouringHuntCellOffsetsProgram) :=
  huntCellBlockOffsetsProgram.comp graphHalfMatrixScheduleProgram

/-- The cell block offsets program returns, for each scheduled cell, the dart offset of its Hunt
    cell block. -/
@[simp] theorem graphHuntCellBlockOffsetsProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntCellBlockOffsetsProgram.run graph =
      (graphHalfMatrixScheduleProgram.run graph).mapIdx
        fun index _ => huntCellBlockOffset
          (graphHalfMatrixScheduleProgram.run graph) index := by
  simp [graphHuntCellBlockOffsetsProgram]

end SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram
