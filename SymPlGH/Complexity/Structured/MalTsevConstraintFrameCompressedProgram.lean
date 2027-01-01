module

public import SymPlGH.Complexity.Structured.MalTsevConstraintFrameProgramCorrect

/-!
# Compressing one inserted constraint frame

For a positive number of variables, immediate frame normalization
keeps at most `n*d` complete rows after each constraint insertion.
The exact program is total on arbitrary encodings; the frame theorem
states the positive-arity and preservation hypotheses explicitly.
The zero-variable fold needs a separate singleton/empty branch.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

abbrev MalTsevConstraintFrameCompressedProgram.F (d : ℕ) := finBitEncoding d
open MalTsevConstraintFrameCompressedProgram
abbrev MalTsevConstraintFrameCompressedProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevConstraintFrameCompressedProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevConstraintFrameCompressedProgram.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevConstraintFrameCompressedProgram.Indices := listBitEncoding natBitEncoding
abbrev MalTsevConstraintFrameCompressedProgram.State (d : ℕ) :=
  prodBitEncoding Markers (Rows d)
abbrev MalTsevConstraintFrameCompressedProgram.Constraint (d : ℕ) :=
  prodBitEncoding Indices (Rows d)
abbrev MalTsevConstraintFrameCompressedProgram.Input (d : ℕ) :=
  prodBitEncoding (State d) (Constraint d)

/-- The program inserting one constraint into a frame and compressing the result. -/
noncomputable def malTsevConstraintFrameCompressedProgram
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        (List ℕ × List (List (Fin d))))
      (List (List (Fin d)))
      (Input d) (Rows d) := by
  let M := Markers
  let Rs := Rows d
  let S := State d
  let C := Constraint d
  let In := Input d
  let state : Program _
      (List Unit × List (List (Fin d))) In S :=
    projectFirst S C
  let markers : Program _ (List Unit) In M :=
    (projectFirst M Rs).comp state
  let printed : Program _
      (List (List (Fin d))) In Rs :=
    malTsevConstraintFrameProgram d constraintArity
      default operation
  exact (malTsevCompressedFrameProgram d
    operation).comp (markers.fanout printed)

/-- The program compresses the inserted constraint frame. -/
@[simp] theorem malTsevConstraintFrameCompressedProgram_run
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (indices : List ℕ)
    (allowed : List (List (Fin d))) :
    (malTsevConstraintFrameCompressedProgram d
      constraintArity default operation).run
        ((markers, rows), (indices, allowed)) =
      malTsevCompressedFrameRows d operation markers
        ((malTsevConstraintFrameProgram d
          constraintArity default operation).run
            ((markers, rows), (indices, allowed))) := by
  simp [malTsevConstraintFrameCompressedProgram]

/-- The compressed constraint frame has at most `n * d` rows, where `n` is the number of markers. -/
theorem malTsevConstraintFrameCompressedProgram_rowCount_le
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (indices : List ℕ)
    (allowed : List (List (Fin d))) :
    ((malTsevConstraintFrameCompressedProgram d
      constraintArity default operation).run
        ((markers, rows), (indices, allowed))).length ≤
      markers.length * d := by
  rw [malTsevConstraintFrameCompressedProgram_run]
  exact malTsevCompressedFrameRows_card_le d
    operation markers _

/-- Every row of the compressed constraint frame has length the number of markers. -/
theorem malTsevConstraintFrameCompressedProgram_row_length
    {d : ℕ} (constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (indices : List ℕ)
    (allowed : List (List (Fin d)))
    (row : List (Fin d))
    (hrow : row ∈
      (malTsevConstraintFrameCompressedProgram d
        constraintArity default operation).run
          ((markers, rows), (indices, allowed))) :
    row.length = markers.length := by
  rw [malTsevConstraintFrameCompressedProgram_run]
    at hrow
  exact malTsevCompressedFrameRows_row_length d
    operation markers _ row hrow

/-- For a Mal'tsev operation and a positive number `n` of markers, the compressed constraint frame
    is a frame of the relation restricted by the constraint. -/
theorem malTsevConstraintFrameCompressedProgram_isFrame
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (hn : 0 < n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (indices : List ℕ)
    (hindices : ∀ index ∈ indices, index < n)
    (allowed : List (List (Fin d)))
    (hupdatedPreserves : SymPlGH.PreservesRelation
      operation
        (fun tuple : Fin n → Fin d =>
          relation tuple ∧
          malTsevProjectedKey default indices
            (List.ofFn tuple) ∈ allowed)) :
    MalTsevFrame
      (fun tuple : Fin n → Fin d =>
        relation tuple ∧
        malTsevProjectedKey default indices
          (List.ofFn tuple) ∈ allowed)
      (fun tuple => List.ofFn tuple ∈
        (malTsevConstraintFrameCompressedProgram d
          indices.length default operation).run
            ((markers, rows), (indices, allowed))) := by
  rw [malTsevConstraintFrameCompressedProgram_run]
  have hprinted : MalTsevFrame
      (fun tuple : Fin n → Fin d =>
        relation tuple ∧
        malTsevProjectedKey default indices
          (List.ofFn tuple) ∈ allowed)
      (fun tuple => List.ofFn tuple ∈
        (malTsevConstraintFrameProgram d
          indices.length default operation).run
            ((markers, rows), (indices, allowed))) :=
    malTsevConstraintFrameProgram_isFrame
      default operation hmalTsev relation hpreserves
      markers hlen rows hrows hframe indices
        hindices allowed hupdatedPreserves
  have hprintedRows : ∀ row ∈
      (malTsevConstraintFrameProgram d
        indices.length default operation).run
          ((markers, rows), (indices, allowed)),
        row.length = n := by
    intro row hrow
    exact malTsevConstraintFrameProgram_row_length
      default operation hmalTsev relation hpreserves
        markers hlen rows hrows hframe indices
          allowed row hrow
  simpa only [malTsevCompressedFrameProgram_run]
    using
      (malTsevCompressedFrameProgram_isFrame_onRows
        default operation hmalTsev
        (fun tuple : Fin n → Fin d =>
          relation tuple ∧
          malTsevProjectedKey default indices
            (List.ofFn tuple) ∈ allowed)
        hupdatedPreserves _ hprintedRows hprinted
          markers hlen hn)

end SymPlGH.Complexity.Structured
