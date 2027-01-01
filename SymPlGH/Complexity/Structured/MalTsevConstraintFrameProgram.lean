module

public import SymPlGH.Complexity.Structured.MalTsevConstraintCoordinateClasses
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Source-paid outer router for one constraint insertion

The base witness list handles arity zero. The indexed retained-row
host visits every physical variable marker and invokes the checked
coordinate class program. Its nested output is flattened and appended
to the base list. No decoded number controls an outer loop.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevConstraintFrameProgram.F (d : ℕ) := finBitEncoding d
open MalTsevConstraintFrameProgram
abbrev MalTsevConstraintFrameProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevConstraintFrameProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevConstraintFrameProgram.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevConstraintFrameProgram.Indices := listBitEncoding natBitEncoding
abbrev MalTsevConstraintFrameProgram.State (d : ℕ) :=
  prodBitEncoding Markers (Rows d)
abbrev MalTsevConstraintFrameProgram.Constraint (d : ℕ) :=
  prodBitEncoding Indices (Rows d)
abbrev MalTsevConstraintFrameProgram.Context (d : ℕ) :=
  prodBitEncoding (State d) (Constraint d)

/-- The program inserting one constraint into a frame. -/
noncomputable def malTsevConstraintFrameProgram
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        (List ℕ × List (List (Fin d))))
      (List (List (Fin d)))
      (Context d) (Rows d) := by
  let M := Markers
  let Rs := Rows d
  let S := State d
  let C := Constraint d
  let In := Context d
  let state : Program _
      (List Unit × List (List (Fin d))) In S :=
    projectFirst S C
  let constraint : Program _
      (List ℕ × List (List (Fin d))) In C :=
    projectSecond S C
  let markers : Program _ (List Unit) In M :=
    (projectFirst M Rs).comp state
  let rows : Program _
      (List (List (Fin d))) In Rs :=
    (projectSecond M Rs).comp state
  let base : Program _
      (List (List (Fin d))) In Rs :=
    (malTsevConstraintProjectedWitnessProgram d
      constraintArity default operation).comp
        (constraint.fanout rows)
  let blocks : Program _
      (List (List (List (Fin d)))) In
      (listBitEncoding Rs) :=
    (indexedRetainedWordRow
      (malTsevConstraintCoordinateClassesProgram d
        constraintArity default operation)).comp
          ((Program.identity In).fanout markers)
  let classes : Program _
      (List (List (Fin d))) In Rs :=
    (flattenFramedList (Row d)).comp blocks
  exact (appendFramedList (Row d)).comp
    (base.fanout classes)

/-- The constraint frame program prints the base witness rows followed by the coordinate classes
    for every marker. -/
@[simp] theorem malTsevConstraintFrameProgram_run
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (indices : List ℕ)
    (allowed : List (List (Fin d))) :
    (malTsevConstraintFrameProgram d constraintArity
      default operation).run
        ((markers, rows), (indices, allowed)) =
      (malTsevConstraintProjectedWitnessProgram d
        constraintArity default operation).run
          ((indices, allowed), rows) ++
      (markers.mapIdx fun coordinate marker =>
        (malTsevConstraintCoordinateClassesProgram d
          constraintArity default operation).run
            (((markers, rows), (indices, allowed)),
              (coordinate, marker))).flatten := by
  simp [malTsevConstraintFrameProgram]

end SymPlGH.Complexity.Structured
