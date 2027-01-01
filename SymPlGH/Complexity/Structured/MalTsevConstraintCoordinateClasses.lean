module

public import SymPlGH.Complexity.Structured.MalTsevConstraintClassClient
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid class list for one coordinate

The projected `U_i` printer reads the original frame. The retained
row host then applies the pinned-class client to every physically
printed `U_i` row, and flattening concatenates the results. The
coordinate is a physical number; semantic use restricts it to a
marker-generated index.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevConstraintCoordinateClasses.F (d : ℕ) := finBitEncoding d
open MalTsevConstraintCoordinateClasses
abbrev MalTsevConstraintCoordinateClasses.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevConstraintCoordinateClasses.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevConstraintCoordinateClasses.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevConstraintCoordinateClasses.Indices := listBitEncoding natBitEncoding
abbrev MalTsevConstraintCoordinateClasses.State (d : ℕ) :=
  prodBitEncoding Markers (Rows d)
abbrev MalTsevConstraintCoordinateClasses.Constraint (d : ℕ) :=
  prodBitEncoding Indices (Rows d)
abbrev MalTsevConstraintCoordinateClasses.Context (d : ℕ) :=
  prodBitEncoding (State d) (Constraint d)
abbrev MalTsevConstraintCoordinateClasses.IndexedMarker :=
  prodBitEncoding natBitEncoding unitBitEncoding
abbrev MalTsevConstraintCoordinateClasses.Input (d : ℕ) :=
  prodBitEncoding (Context d) IndexedMarker
abbrev MalTsevConstraintCoordinateClasses.Retained (d : ℕ) :=
  prodBitEncoding (Context d) natBitEncoding

/-- The program printing the class list for one coordinate of a constraint. -/
noncomputable def malTsevConstraintCoordinateClassesProgram
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (((List Unit × List (List (Fin d))) ×
          (List ℕ × List (List (Fin d)))) ×
        (ℕ × Unit))
      (List (List (Fin d)))
      (Input d) (Rows d) := by
  let Rs := Rows d
  let S := State d
  let C := Constraint d
  let X := Context d
  let M := IndexedMarker
  let In := Input d
  let context : Program _
      ((List Unit × List (List (Fin d))) ×
        (List ℕ × List (List (Fin d)))) In X :=
    projectFirst X M
  let marker : Program _ (ℕ × Unit) In M :=
    projectSecond X M
  let coordinate : Program _ ℕ In natBitEncoding :=
    (projectFirst natBitEncoding unitBitEncoding).comp
      marker
  let state : Program _
      (List Unit × List (List (Fin d))) In S :=
    (projectFirst S C).comp context
  let rows : Program _
      (List (List (Fin d))) In Rs :=
    (projectSecond Markers Rs).comp state
  let constraint : Program _
      (List ℕ × List (List (Fin d))) In C :=
    (projectSecond S C).comp context
  let available : Program _
      (List (List (Fin d))) In Rs :=
    (malTsevConstraintCoordinateWitnessProgram d
      constraintArity default operation).comp
        (constraint.fanout
          (coordinate.fanout rows))
  let retained : Program _
      (((List Unit × List (List (Fin d))) ×
        (List ℕ × List (List (Fin d)))) × ℕ)
      In (Retained d) :=
    context.fanout coordinate
  let blocks : Program _
      (List (List (List (Fin d)))) In
      (listBitEncoding Rs) :=
    (retainedWordRow
      (malTsevConstraintClassClient d
        constraintArity default operation)).comp
          (retained.fanout available)
  exact (flattenFramedList (Row d)).comp blocks

/-- The program concatenates the pinned constraint classes over all projected rows at the given
    coordinate. -/
@[simp] theorem malTsevConstraintCoordinateClassesProgram_run
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (indices : List ℕ)
    (allowed : List (List (Fin d)))
    (coordinate : ℕ) (marker : Unit) :
    (malTsevConstraintCoordinateClassesProgram d
      constraintArity default operation).run
        (((markers, rows), (indices, allowed)),
          (coordinate, marker)) =
      ((malTsevConstraintCoordinateWitnessProgram d
        constraintArity default operation).run
          ((indices, allowed),
            (coordinate, rows))).flatMap fun anchorRow =>
        (malTsevConstraintClassClient d
          constraintArity default operation).run
            ((((markers, rows), (indices, allowed)),
              coordinate), anchorRow) := by
  simp [malTsevConstraintCoordinateClassesProgram,
    List.flatMap_def]

end SymPlGH.Complexity.Structured
