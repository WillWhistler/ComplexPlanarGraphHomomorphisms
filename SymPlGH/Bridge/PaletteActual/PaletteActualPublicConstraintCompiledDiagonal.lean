module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicConstraintScheduleProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualIdentificationSchedule
public import SymPlGH.Problem.CSPFirstScopeProgram
/-!
# The compiled repeated-scope transcript as a physical diagonal

The public standard-TM2 program prints a finite routed-identification
transcript. Here a typed schedule is chosen with exactly that printed
transcript, and the actual-gadget fold is applied to it.
Each actual route inverse and inverse curl is still supplied through
`ActualDiagonalIdentificationResources`; the numeric compiler alone
does not produce those palette-dependent physical codes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem.CSP
open SymPlGH.Complexity

variable {F : Type} [Field F] {d : ℕ}

/-- A typed interpretation of the exact standard-TM2 transcript of
one public repeated-scope constraint. -/
noncomputable def publicCompiledIdentificationSchedule
    (item : RawConstraint) :
    DiagonalIdentificationSchedule
      item.scope.length item.firstScope.length :=
  Classical.choose (exists_publicConstraintIdentificationSchedule
    (F := F) (d := d) item)

/-- The compiled identification schedule of a constraint applied to a table reads the table at the
    assignment composed with `occurrenceToFirst`. -/
theorem publicCompiledIdentificationSchedule_table
    (item : RawConstraint)
    (table : (Fin item.scope.length → Domain d) → F) :
    (publicCompiledIdentificationSchedule (F := F) (d := d)
      item).applyTable table =
      fun assignment => table
        (assignment ∘ item.occurrenceToFirst) :=
  (Classical.choose_spec (exists_publicConstraintIdentificationSchedule
    (F := F) (d := d) item)).1 table

/-- The compiled identification schedule is the printed schedule. -/
theorem publicCompiledIdentificationSchedule_printed
    (item : RawConstraint) :
    publicConstraintIdentificationScheduleProgram.run item =
      ((item.firstScope.length,
        (publicCompiledIdentificationSchedule (F := F) (d := d)
          item).terminalRow),
        (publicCompiledIdentificationSchedule (F := F) (d := d)
          item).stepRouteRows) :=
  (Classical.choose_spec (exists_publicConstraintIdentificationSchedule
    (F := F) (d := d) item)).2

end SymPlGH.Bridge
