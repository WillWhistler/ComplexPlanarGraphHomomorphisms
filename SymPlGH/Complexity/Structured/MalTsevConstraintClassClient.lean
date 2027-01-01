module

public import SymPlGH.Complexity.Structured.MalTsevConstraintFrameAssembly
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Source-paid client for one pinned constraint class

The context carries the original frame, marker list, constraint
indices and support table. A physical coordinate and full anchor row
select the prefix. Enumeration and `take` read only the anchor's
framed entries; the costed prefix fold prints a pinned
frame, and the coordinate-witness machine prints the class rows.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevConstraintClassClient.F (d : ℕ) := finBitEncoding d
open MalTsevConstraintClassClient
abbrev MalTsevConstraintClassClient.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevConstraintClassClient.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevConstraintClassClient.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevConstraintClassClient.Indices := listBitEncoding natBitEncoding
abbrev MalTsevConstraintClassClient.State (d : ℕ) :=
  prodBitEncoding Markers (Rows d)
abbrev MalTsevConstraintClassClient.Constraint (d : ℕ) :=
  prodBitEncoding Indices (Rows d)
abbrev MalTsevConstraintClassClient.Context (d : ℕ) :=
  prodBitEncoding (State d) (Constraint d)
abbrev MalTsevConstraintClassClient.Retained (d : ℕ) :=
  prodBitEncoding (Context d) natBitEncoding
abbrev MalTsevConstraintClassClient.Input (d : ℕ) :=
  prodBitEncoding (Retained d) (Row d)
abbrev MalTsevConstraintClassClient.Pin (d : ℕ) :=
  prodBitEncoding natBitEncoding (F d)

/-- A source-paid client for one physical anchor row. It is total on
short rows and out-of-range coordinates; semantic correctness is
asserted only for full rows and valid coordinates. -/
noncomputable def malTsevConstraintClassClient
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((((List Unit × List (List (Fin d))) ×
          (List ℕ × List (List (Fin d)))) × ℕ) ×
        List (Fin d))
      (List (List (Fin d)))
      (Input d) (Rows d) := by
  let M := Markers
  let Rs := Rows d
  let S := State d
  let C := Constraint d
  let X := Context d
  let T := Retained d
  let R := Row d
  let In := Input d
  let retained : Program _
      (((List Unit × List (List (Fin d))) ×
        (List ℕ × List (List (Fin d)))) × ℕ)
      In T :=
    projectFirst T R
  let anchor : Program _ (List (Fin d)) In R :=
    projectSecond T R
  let context : Program _
      ((List Unit × List (List (Fin d))) ×
        (List ℕ × List (List (Fin d))))
      In X :=
    (projectFirst X natBitEncoding).comp retained
  let coordinate : Program _ ℕ In natBitEncoding :=
    (projectSecond X natBitEncoding).comp retained
  let state : Program _
      (List Unit × List (List (Fin d))) In S :=
    (projectFirst S C).comp context
  let constraint : Program _
      (List ℕ × List (List (Fin d))) In C :=
    (projectSecond S C).comp context
  let entries : Program _
      (List (ℕ × Fin d)) In
      (listBitEncoding (Pin d)) :=
    (enumerateFramedList (F d)).comp anchor
  let pins : Program _
      (List (ℕ × Fin d)) In
      (listBitEncoding (Pin d)) :=
    (takeFramedList (Pin d)).comp
      (coordinate.fanout entries)
  let pinnedState : Program _
      (List Unit × List (List (Fin d))) In S :=
    (malTsevPrefixPinFoldProgram d default
      operation).comp (state.fanout pins)
  let pinnedRows : Program _
      (List (List (Fin d))) In Rs :=
    (projectSecond M Rs).comp pinnedState
  exact (malTsevConstraintCoordinateWitnessProgram d
    constraintArity default operation).comp
      (constraint.fanout
        (coordinate.fanout pinnedRows))

/-- The class client computes the pinned constraint class at the given coordinate and anchor row. -/
@[simp] theorem malTsevConstraintClassClient_run
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (indices : List ℕ)
    (allowed : List (List (Fin d)))
    (coordinate : ℕ)
    (anchorRow : List (Fin d)) :
    (malTsevConstraintClassClient d constraintArity
      default operation).run
        ((((markers, rows), (indices, allowed)),
          coordinate), anchorRow) =
      (malTsevConstraintCoordinateWitnessProgram d
        constraintArity default operation).run
          ((indices, allowed),
            (coordinate,
              ((malTsevPrefixPinFoldProgram d default
                operation).run
                  ((markers, rows),
                    (anchorRow.mapIdx fun index value =>
                      (index, value)).take coordinate)).2)) := by
  simp [malTsevConstraintClassClient]

end SymPlGH.Complexity.Structured
