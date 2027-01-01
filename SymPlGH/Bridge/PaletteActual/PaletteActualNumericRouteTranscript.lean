module

public import SymPlGH.Bridge.PaletteActual.PaletteActualNumericRouteRowTable
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Typed physical route transcript

Each public repeated-scope identification row is already the value
list of a concrete finite permutation in the typed schedule. The
certificates are erased, while the mapped table list uses a standard
framed-list TM2 and therefore retains the source-paid list costs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Keep each step's finite permutation certificate with its numeric
row, without adding bytes to the row encoding. -/
noncomputable def DiagonalIdentificationSchedule.certifiedStepRouteRows
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) :
    List CertifiedNumericRouteRow :=
  match schedule with
  | .done _ => []
  | .relabel _ _ => []
  | .step permutation tail =>
      (⟨List.ofFn (fun port => (permutation port).val),
        ⟨_, permutation, rfl⟩⟩ : CertifiedNumericRouteRow) ::
        tail.certifiedStepRouteRows

/-- The values of the certified route rows of an identification step are its route rows. -/
@[simp] theorem DiagonalIdentificationSchedule.certifiedStepRouteRows_val
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) :
    schedule.certifiedStepRouteRows.map Subtype.val =
      schedule.stepRouteRows := by
  induction schedule with
  | done _ => rfl
  | relabel _ _ => rfl
  | step permutation tail ih =>
      simp only [certifiedStepRouteRows, List.map_cons,
        stepRouteRows, ih]

/-- Direct typed route tables of the identification steps, retaining
the exact permutation chosen by the schedule. -/
def DiagonalIdentificationSchedule.stepRouteTables
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) :
    List FinitePermutationTable :=
  match schedule with
  | .done _ => []
  | .relabel _ _ => []
  | .step permutation tail =>
      ⟨_, (permutation : Fin _ → Fin _)⟩ ::
        tail.stepRouteTables

/-- The proof-erased numeric rows recover exactly the route tables
carried by the typed identification schedule. -/
theorem DiagonalIdentificationSchedule.certifiedStepRouteRows_tables
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) :
    schedule.certifiedStepRouteRows.map
        CertifiedNumericRouteRow.toFinitePermutationTable =
      schedule.stepRouteTables := by
  induction schedule with
  | done _ => rfl
  | relabel _ _ => rfl
  | step permutation tail ih =>
      rename_i left target
      simp only [certifiedStepRouteRows, List.map_cons,
        stepRouteTables, ih, List.cons.injEq, and_true]
      exact CertifiedNumericRouteRow.toFinitePermutationTable_eq
        ⟨List.ofFn (fun port => (permutation port).val),
          ⟨left + 1, permutation, rfl⟩⟩
        (left + 1) permutation rfl

/-- There is one physical route table per width-decreasing step. -/
theorem DiagonalIdentificationSchedule.stepRouteTables_length
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) :
    schedule.stepRouteTables.length =
      schedule.identificationCount := by
  induction schedule with
  | done _ => rfl
  | relabel _ _ => rfl
  | step permutation tail ih =>
      simp only [stepRouteTables, List.length_cons,
        identificationCount, ih]

/-- Standard TM2 conversion of each certified numeric row to the
fixed-width permutation-table type used by the physical writer. -/
noncomputable def certifiedNumericRouteTranscriptProgram :
    Program (List CertifiedNumericRouteRow)
      (List FinitePermutationTable)
      (listBitEncoding certifiedNumericRouteRowBitEncoding)
      (listBitEncoding finitePermutationTableBitEncoding) :=
  mapFramedList certifiedNumericRouteRowTableProgram

/-- The transcript program converts each certified route row to a permutation table. -/
@[simp] theorem certifiedNumericRouteTranscriptProgram_run
    (rows : List CertifiedNumericRouteRow) :
    certifiedNumericRouteTranscriptProgram.run rows =
      rows.map CertifiedNumericRouteRow.toFinitePermutationTable := by
  exact mapFramedList_run certifiedNumericRouteRowTableProgram rows

end SymPlGH.Bridge
