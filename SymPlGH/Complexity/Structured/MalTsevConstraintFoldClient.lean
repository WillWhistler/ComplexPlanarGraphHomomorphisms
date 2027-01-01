module

public import SymPlGH.Complexity.Structured.MalTsevConstraintFrameCompressedProgram
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Source-paid client for repeated fixed-arity constraints

The marker list stays fixed. Each physically framed constraint
replaces the current rows with one inserted-and-compressed frame.
Every nonempty prefix therefore has at most `n*d` complete rows,
even on malformed constraint streams.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev MalTsevConstraintFoldClient.F (d : ℕ) := finBitEncoding d
open MalTsevConstraintFoldClient
abbrev MalTsevConstraintFoldClient.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevConstraintFoldClient.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevConstraintFoldClient.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevConstraintFoldClient.Indices := listBitEncoding natBitEncoding
abbrev MalTsevConstraintFoldClient.State (d : ℕ) :=
  prodBitEncoding Markers (Rows d)
abbrev MalTsevConstraintFoldClient.Constraint (d : ℕ) :=
  prodBitEncoding Indices (Rows d)
abbrev MalTsevConstraintFoldClient.Input (d : ℕ) :=
  prodBitEncoding (State d) (Constraint d)

/-- One step of the constraint fold: insert the next constraint into the frame. -/
noncomputable def malTsevConstraintFoldStep
    {d : ℕ} (constraintArity : ℕ)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (state : List Unit × List (List (Fin d)))
    (constraint : List ℕ × List (List (Fin d))) :
    List Unit × List (List (Fin d)) :=
  (state.1,
    (malTsevConstraintFrameCompressedProgram d
      constraintArity default operation).run
        (state, constraint))

/-- The polynomial-time program sending `(state, constraint)` to `malTsevConstraintFoldStep
    constraintArity default operation state constraint`. -/
noncomputable def malTsevConstraintFoldClient
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        (List ℕ × List (List (Fin d))))
      (List Unit × List (List (Fin d)))
      (Input d) (State d) := by
  let M := Markers
  let Rs := Rows d
  let S := State d
  let C := Constraint d
  let In := Input d
  let old : Program _
      (List Unit × List (List (Fin d))) In S :=
    projectFirst S C
  let markers : Program _ (List Unit) In M :=
    (projectFirst M Rs).comp old
  let printed : Program _
      (List (List (Fin d))) In Rs :=
    malTsevConstraintFrameCompressedProgram d
      constraintArity default operation
  exact markers.fanout printed

/-- The client performs one constraint insertion step. -/
@[simp] theorem malTsevConstraintFoldClient_run
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (state : List Unit × List (List (Fin d)))
    (constraint : List ℕ × List (List (Fin d))) :
    (malTsevConstraintFoldClient d constraintArity
      default operation).run (state, constraint) =
      malTsevConstraintFoldStep constraintArity
        default operation state constraint := by
  simp [malTsevConstraintFoldClient,
    malTsevConstraintFoldStep]

/-- Folding constraint insertions leaves the marker list unchanged. -/
theorem malTsevConstraintFold_stateAfter_markers
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (initial : List Unit × List (List (Fin d)))
    (consumed : List (List ℕ × List (List (Fin d)))) :
    (stateAfter
      (malTsevConstraintFoldClient d constraintArity
        default operation).run initial consumed).1 =
      initial.1 := by
  induction consumed generalizing initial with
  | nil => rfl
  | cons entry rest ih =>
      change
        (stateAfter
          (malTsevConstraintFoldClient d
            constraintArity default operation).run
          ((malTsevConstraintFoldClient d
            constraintArity default operation).run
              (initial, entry)) rest).1 = initial.1
      rw [ih]
      simp [malTsevConstraintFoldStep]

/-- After at least one constraint insertion, the frame has at most `n * d` rows, where `n` is the
    number of markers. -/
theorem malTsevConstraintFold_stateAfter_rowCount
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (initial : List Unit × List (List (Fin d)))
    (consumed : List (List ℕ × List (List (Fin d))))
    (hne : consumed ≠ []) :
    (stateAfter
      (malTsevConstraintFoldClient d constraintArity
        default operation).run initial consumed).2.length ≤
      initial.1.length * d := by
  induction consumed generalizing initial with
  | nil => contradiction
  | cons entry rest ih =>
      let next :=
        (malTsevConstraintFoldClient d constraintArity
          default operation).run (initial, entry)
      change
        (stateAfter
          (malTsevConstraintFoldClient d
            constraintArity default operation).run
          next rest).2.length ≤
            initial.1.length * d
      by_cases hrest : rest = []
      · subst rest
        change next.2.length ≤ initial.1.length * d
        change
          ((malTsevConstraintFrameCompressedProgram d
            constraintArity default operation).run
              (initial, entry)).length ≤
            initial.1.length * d
        exact
          malTsevConstraintFrameCompressedProgram_rowCount_le
            d constraintArity default operation
              initial.1 initial.2 entry.1 entry.2
      · have htail := ih next hrest
        have hnextMarkers : next.1 = initial.1 := by
          simp [next, malTsevConstraintFoldStep]
        rw [hnextMarkers] at htail
        exact htail

/-- After at least one constraint insertion, every frame row has length the number of markers. -/
theorem malTsevConstraintFold_stateAfter_rowLength
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (initial : List Unit × List (List (Fin d)))
    (consumed : List (List ℕ × List (List (Fin d))))
    (hne : consumed ≠ [])
    (row : List (Fin d))
    (hrow : row ∈
      (stateAfter
        (malTsevConstraintFoldClient d constraintArity
          default operation).run initial consumed).2) :
    row.length = initial.1.length := by
  induction consumed generalizing initial with
  | nil => contradiction
  | cons entry rest ih =>
      let next :=
        (malTsevConstraintFoldClient d constraintArity
          default operation).run (initial, entry)
      change row ∈
        (stateAfter
          (malTsevConstraintFoldClient d
            constraintArity default operation).run
          next rest).2 at hrow
      by_cases hrest : rest = []
      · subst rest
        change row ∈ next.2 at hrow
        change row.length = initial.1.length
        exact
          malTsevConstraintFrameCompressedProgram_row_length
            constraintArity default operation
              initial.1 initial.2 entry.1 entry.2
                row hrow
      · have htail := ih next hrest hrow
        have hmarkers : next.1 = initial.1 := by
          simp [next, malTsevConstraintFoldStep]
        rw [hmarkers] at htail
        exact htail

end SymPlGH.Complexity.Structured
