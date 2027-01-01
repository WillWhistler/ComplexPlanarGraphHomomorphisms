module

public import SymPlGH.Bridge.DiagonalIdentificationSourcePaidFold
public import SymPlGH.Problem.CSPFirstScopeProgram

/-!
# Public costed repeated-scope route schedule

The standard-TM2 source is one official numeric CSP constraint word.
The compiler extracts its physically framed scope, deduplicates in
first-occurrence order, computes the occurrence-to-distinct index row,
and runs the source-paid identification fold. The resulting transcript
matches a typed schedule whose pullback is the original public scope.

The module does not manufacture actual swap or inverse-curl gadgets;
those remain the separate physical resources recorded by
`ActualDiagonalIdentificationResources`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

abbrev N_paletteActualPublicConstraintScheduleProgram := natBitEncoding
abbrev L_paletteActualPublicConstraintScheduleProgram := listBitEncoding N_paletteActualPublicConstraintScheduleProgram
abbrev PaletteActualPublicConstraintScheduleProgram.LL := listBitEncoding L_paletteActualPublicConstraintScheduleProgram
open PaletteActualPublicConstraintScheduleProgram
abbrev PaletteActualPublicConstraintScheduleProgram.State := prodBitEncoding (prodBitEncoding N_paletteActualPublicConstraintScheduleProgram L_paletteActualPublicConstraintScheduleProgram) LL

/-- Complete numeric route transcript from one actual public raw
constraint word. -/
noncomputable def publicConstraintIdentificationScheduleProgram :
    Program RawConstraint
      ((ℕ × List ℕ) × List (List ℕ))
      RawConstraint.bitEncoding State :=
  numericIdentificationSourcePaidFoldProgram.comp
    RawConstraint.firstScopePacketProgram

/-- The schedule program computes the identification schedule of a constraint. -/
@[simp] theorem publicConstraintIdentificationScheduleProgram_run
    (item : RawConstraint) :
    publicConstraintIdentificationScheduleProgram.run item =
      numericIdentificationSourcePaidFoldProgram.run
        item.firstScopePacket := by
  change numericIdentificationSourcePaidFoldProgram.run
    (RawConstraint.firstScopePacketProgram.run item) = _
  rw [RawConstraint.firstScopePacketProgram_run]

/-- The public compiler prints exactly the tables of a typed schedule
that identifies the repeated positions of this constraint. -/
theorem exists_publicConstraintIdentificationSchedule
    {F : Type} [Field F] {d : ℕ}
    (item : RawConstraint) :
    ∃ schedule : DiagonalIdentificationSchedule
        item.scope.length item.firstScope.length,
      (∀ table : (Fin item.scope.length → Domain d) → F,
        schedule.applyTable table =
          fun assignment => table
            (assignment ∘ item.occurrenceToFirst)) ∧
      publicConstraintIdentificationScheduleProgram.run item =
        ((item.firstScope.length, schedule.terminalRow),
          schedule.stepRouteRows) := by
  obtain ⟨schedule, htable, hprint⟩ :=
    exists_numericIdentificationSourcePaidSchedule
      (F := F) (d := d)
      item.occurrenceToFirst
      item.occurrenceToFirst_surjective
  refine ⟨schedule, htable, ?_⟩
  rw [publicConstraintIdentificationScheduleProgram_run]
  simpa only [RawConstraint.firstScopePacket] using hprint

/-- A distinct machine-scope position denotes its original in-range
public variable ID. -/
noncomputable def publicFirstVariable
    (item : RawConstraint) (variableCount : ℕ)
    (hbound : ∀ value ∈ item.scope, value < variableCount)
    (position : Fin item.firstScope.length) :
    Fin variableCount :=
  ⟨item.firstScope.get position,
    hbound _ ((item.mem_firstScope_iff _).mp
      (List.get_mem item.firstScope position))⟩

/-- Each occurrence of a variable in a scope maps to its first occurrence. -/
theorem publicFirstVariable_occurrenceToFirst
    (item : RawConstraint) (variableCount : ℕ)
    (hbound : ∀ value ∈ item.scope, value < variableCount)
    (port : Fin item.scope.length) :
    publicFirstVariable item variableCount hbound
        (item.occurrenceToFirst port) =
      item.occurrenceVariable variableCount hbound port := by
  apply Fin.ext
  exact item.firstScope_get_occurrenceToFirst port

/-- The compiled schedule evaluates the same ordered public
constraint table after assigning one value per distinct variable. -/
theorem publicConstraintSchedule_table_on_globalAssignment
    {F : Type} [Field F] {d : ℕ}
    (item : RawConstraint) (variableCount : ℕ)
    (hbound : ∀ value ∈ item.scope, value < variableCount)
    (schedule : DiagonalIdentificationSchedule
      item.scope.length item.firstScope.length)
    (htable : ∀ table :
      (Fin item.scope.length → Domain d) → F,
      schedule.applyTable table =
        fun assignment => table
          (assignment ∘ item.occurrenceToFirst))
    (table : (Fin item.scope.length → Domain d) → F)
    (assignment : Fin variableCount → Domain d) :
    schedule.applyTable table
        (assignment ∘ publicFirstVariable item variableCount hbound) =
      table (assignment ∘ item.occurrenceVariable
        variableCount hbound) := by
  rw [htable]
  change table
      ((assignment ∘ publicFirstVariable item variableCount hbound) ∘
        item.occurrenceToFirst) =
    table (assignment ∘ item.occurrenceVariable
      variableCount hbound)
  congr 1
  funext port
  exact congrArg assignment
    (publicFirstVariable_occurrenceToFirst item
      variableCount hbound port)

end SymPlGH.Bridge
