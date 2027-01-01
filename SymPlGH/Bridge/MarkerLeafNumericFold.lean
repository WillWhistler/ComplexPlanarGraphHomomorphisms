module

public import SymPlGH.Bridge.MarkerLeafNumericSize
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# A costed fold for numbered marker-leaf surgery

The concrete control row records whether each new edge is attached or
isolated and, in the attached case, its current dart number. The physical
fold uses the same two-table step for either case. The unary cap bounds
every intermediate word even on malformed numeric controls.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev MarkerLeafNumericFold.N := natBitEncoding
open MarkerLeafNumericFold
abbrev MarkerLeafNumericFold.NL := listBitEncoding N
abbrev MarkerLeafNumericFold.Rows := prodBitEncoding NL NL
abbrev MarkerLeafNumericFold.Control := prodBitEncoding boolBitEncoding N
abbrev MarkerLeafNumericFold.Source := prodBitEncoding Rows (listBitEncoding Control)

/-- The marker step with table state before the source control row,
as required by the physical threaded-list fold. -/
noncomputable def markerLeafNumericThreadStep :
    Program ((List ℕ × List ℕ) × (Bool × ℕ))
      (List ℕ × List ℕ) (prodBitEncoding Rows Control) Rows :=
  markerLeafNumericStepProgram.comp (swapProduct Rows Control)

/-- The thread step performs one marker leaf step. -/
@[simp] theorem markerLeafNumericThreadStep_run
    (tables : List ℕ × List ℕ) (control : Bool × ℕ) :
    markerLeafNumericThreadStep.run (tables, control) =
      markerLeafNumericStepProgram.run (control, tables) := rfl

/-- The literal source control row of a counted marker schedule. Its
entry at step `i` is read from the already built map at that step. -/
noncomputable def markerLeafScheduleControls
    (schedule : MapCode.MarkerLeafSchedule)
    (base : MapCode) : (count : ℕ) → List (Bool × ℕ)
  | 0 => []
  | count + 1 =>
      markerLeafScheduleControls schedule base count ++
        [match schedule count (schedule.build count base) with
         | none => (false, 0)
         | some dart => (true, dart.val)]

/-- A marker leaf schedule run for `count` steps has `count` controls. -/
theorem markerLeafScheduleControls_length
    (schedule : MapCode.MarkerLeafSchedule)
    (base : MapCode) (count : ℕ) :
    (markerLeafScheduleControls schedule base count).length = count := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp [markerLeafScheduleControls, ih]

/-- A schedule's control list is its step-control function in the
natural order of the source frame. -/
theorem markerLeafScheduleControls_eq_ofFn
    (schedule : MapCode.MarkerLeafSchedule)
    (base : MapCode) (count : ℕ) :
    markerLeafScheduleControls schedule base count =
      List.ofFn fun index : Fin count =>
        match schedule index.val (schedule.build index.val base) with
        | none => (false, 0)
        | some dart => (true, dart.val) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [markerLeafScheduleControls, List.ofFn_succ', ih]
      simp only [List.concat_eq_append, Fin.val_castSucc, Fin.val_last]
      simp
      constructor
      · funext index
        cases hstep : schedule index.val
            (schedule.build index.val base) <;> simp [hstep]
      · cases hstep : schedule count
            (schedule.build count base) <;> simp [hstep]

/-- Every shorter schedule is exactly the initial segment of a longer
schedule, with the same evolving-map dart numbers. -/
theorem markerLeafScheduleControls_take
    (schedule : MapCode.MarkerLeafSchedule)
    (base : MapCode) {count short : ℕ}
    (hprefix : short ≤ count) :
    (markerLeafScheduleControls schedule base count).take short =
      markerLeafScheduleControls schedule base short := by
  induction count generalizing short with
  | zero =>
      have hp : short = 0 := by omega
      subst short
      rfl
  | succ count ih =>
      by_cases heq : short = count + 1
      · subst short
        simp [markerLeafScheduleControls_length]
      · have hshort : short ≤ count := by omega
        simp only [markerLeafScheduleControls]
        rw [List.take_append_of_le_length (by
          rw [markerLeafScheduleControls_length]
          exact hshort)]
        exact ih hshort

/-- The ordinary numeric fold is the complete table of the certified
scheduled map, including every isolated component. -/
theorem markerLeafScheduleControls_numericFold_correct
    (schedule : MapCode.MarkerLeafSchedule)
    (base : MapCode) (hplane : base.IsPlanar)
    (count : ℕ) :
    stateAfter markerLeafNumericThreadStep.run
        (markerMapNumericTables base)
        (markerLeafScheduleControls schedule base count) =
      markerMapNumericTables (schedule.build count base) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp only [markerLeafScheduleControls, stateAfter,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      change markerLeafNumericThreadStep.run
        (stateAfter markerLeafNumericThreadStep.run
          (markerMapNumericTables base)
          (markerLeafScheduleControls schedule base count),
          match schedule count (schedule.build count base) with
          | none => (false, 0)
          | some dart => (true, dart.val)) = _
      rw [ih]
      cases hsite : schedule count (schedule.build count base) with
      | none =>
          simp only [markerLeafNumericThreadStep_run]
          simpa only [MapCode.MarkerLeafSchedule.build, hsite] using
            markerLeafNumericStepProgram_isolated
              (schedule.build count base) 0
      | some dart =>
          simp only [markerLeafNumericThreadStep_run]
          simpa only [MapCode.MarkerLeafSchedule.build, hsite] using
            markerLeafNumericStepProgram_attached
              (schedule.build count base)
              ((schedule.build_isPlanar count base hplane).1) dart

/-- Every prefix of the true control row is a true intermediate map
table and therefore fits the source-paid quadratic cap. -/
theorem markerLeafScheduleControls_prefixBound
    (schedule : MapCode.MarkerLeafSchedule)
    (base : MapCode) (hplane : base.IsPlanar)
    (count : ℕ) :
    ∀ consumed remaining,
      markerLeafScheduleControls schedule base count =
        consumed ++ remaining →
      Rows.size (stateAfter markerLeafNumericThreadStep.run
        (markerMapNumericTables base) consumed) ≤
        60 * (Source.size
          (markerMapNumericTables base,
            markerLeafScheduleControls schedule base count) + 1) ^ 2 := by
  intro consumed remaining hsplit
  have hlength := congrArg List.length hsplit
  rw [markerLeafScheduleControls_length, List.length_append] at hlength
  have hk : consumed.length ≤ count := by omega
  have htake :
      (markerLeafScheduleControls schedule base count).take
        consumed.length = consumed := by
    rw [hsplit]
    simp
  have hcontrols : consumed =
      markerLeafScheduleControls schedule base consumed.length := by
    rw [← markerLeafScheduleControls_take schedule base hk]
    exact htake.symm
  rw [hcontrols, markerLeafScheduleControls_numericFold_correct
    schedule base hplane consumed.length]
  exact markerScheduleNumericPrefix_size_le_source schedule base
    (markerLeafScheduleControls schedule base count)
    consumed.length (by rw [markerLeafScheduleControls_length]; exact hk)

/-- A standard-TM2 polynomial-time fold with a physical unary cap.
Exactness on a given certified control row follows from the displayed
prefix bound, discharged by the quadratic map-size law. -/
noncomputable def markerLeafNumericCappedFold :
    Program ((ℕ × (List ℕ × List ℕ)) × List (Bool × ℕ))
      (ℕ × (List ℕ × List ℕ))
      (inputEncoding (cappedThreadStateEncoding Rows) Control)
      (cappedThreadStateEncoding Rows) :=
  cappedThreadFold Rows Control markerLeafNumericThreadStep ([], [])

/-- The capped marker leaf fold computes the marker leaf tables. -/
theorem markerLeafNumericCappedFold_exact
    (schedule : MapCode.MarkerLeafSchedule)
    (base : MapCode) (hplane : base.IsPlanar)
    (count cap : ℕ)
    (hprefix : ∀ consumed remaining,
      markerLeafScheduleControls schedule base count =
        consumed ++ remaining →
      Rows.size (stateAfter markerLeafNumericThreadStep.run
        (markerMapNumericTables base) consumed) ≤ cap) :
    markerLeafNumericCappedFold.run
        ((cap, markerMapNumericTables base),
          markerLeafScheduleControls schedule base count) =
      (cap, markerMapNumericTables (schedule.build count base)) := by
  change (cappedThreadFold Rows Control markerLeafNumericThreadStep
      ([], [])).run
        ((cap, markerMapNumericTables base),
          markerLeafScheduleControls schedule base count) = _
  rw [cappedThreadFold_run_of_prefixBound Rows Control
    markerLeafNumericThreadStep ([], [])
      (markerMapNumericTables base) cap
      (markerLeafScheduleControls schedule base count) hprefix]
  exact congrArg (fun rows => (cap, rows))
    (markerLeafScheduleControls_numericFold_correct
      schedule base hplane count)

/-- The physical cap computed from the complete source control word
is sufficient for every genuine marker schedule. -/
theorem markerLeafNumericCappedFold_sourceExact
    (schedule : MapCode.MarkerLeafSchedule)
    (base : MapCode) (hplane : base.IsPlanar)
    (count : ℕ) :
    markerLeafNumericCappedFold.run
      (((physicalMonomialBudget Source 60 2).run
          (markerMapNumericTables base,
            markerLeafScheduleControls schedule base count),
        markerMapNumericTables base),
        markerLeafScheduleControls schedule base count) =
      ((physicalMonomialBudget Source 60 2).run
          (markerMapNumericTables base,
            markerLeafScheduleControls schedule base count),
        markerMapNumericTables (schedule.build count base)) := by
  apply markerLeafNumericCappedFold_exact schedule base hplane count
  intro consumed remaining hsplit
  rw [physicalMonomialBudget_run]
  exact markerLeafScheduleControls_prefixBound
    schedule base hplane count consumed remaining hsplit

/-- Print the final numeric map tables directly from the initial tables
and the full framed control row. The cap is computed from those input
bytes, so callers supply no trusted time or size budget. -/
noncomputable def markerLeafNumericSourceProgram :
    Program ((List ℕ × List ℕ) × List (Bool × ℕ))
      (List ℕ × List ℕ) Source Rows := by
  let sourceRows := projectFirst Rows (listBitEncoding Control)
  let sourceControls := projectSecond Rows (listBitEncoding Control)
  let cap := physicalMonomialBudget Source 60 2
  let initial := cap.fanout sourceRows
  let folded := markerLeafNumericCappedFold.comp
    (initial.fanout sourceControls)
  exact (projectSecond unaryNatBitEncoding Rows).comp folded

/-- On the true scheduled controls, the source-paid machine prints
exactly the two tables of the built planar map. -/
theorem markerLeafNumericSourceProgram_correct
    (schedule : MapCode.MarkerLeafSchedule)
    (base : MapCode) (hplane : base.IsPlanar)
    (count : ℕ) :
    markerLeafNumericSourceProgram.run
        (markerMapNumericTables base,
          markerLeafScheduleControls schedule base count) =
      markerMapNumericTables (schedule.build count base) := by
  change (markerLeafNumericCappedFold.run
    (((physicalMonomialBudget Source 60 2).run
          (markerMapNumericTables base,
            markerLeafScheduleControls schedule base count),
        markerMapNumericTables base),
        markerLeafScheduleControls schedule base count)).2 = _
  rw [markerLeafNumericCappedFold_sourceExact
    schedule base hplane count]

end SymPlGH.Bridge
