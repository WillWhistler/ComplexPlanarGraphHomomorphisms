module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerTargetRightRows
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerControlProgram
public import SymPlGH.Bridge.MarkerLeafNumericFold

/-!
# Right-dart invariants of numeric marker surgery

The marker control always selects an even dart. Its pendant-table
operation changes that selected left rotation entry and appends two
new entries. Thus every pre-existing odd rotation entry is unchanged.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.Potts
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP

/-- A marker leaf step adds two entries to the rotation table. -/
theorem markerLeafNumericStep_rotationLength
    (tables : List ℕ × List ℕ)
    (attached : Bool) (site : ℕ) :
    (markerLeafNumericStepProgram.run
      ((attached, site), tables)).1.length = tables.1.length + 2 := by
  cases attached <;>
    simp [markerLeafNumericStepProgram_run, pendantNumericTables]

/-- A marker leaf step with attachment at an even site keeps the odd entry of every old edge. -/
theorem markerLeafNumericStep_oldOdd
    (tables : List ℕ × List ℕ)
    (edge site : ℕ)
    (hindex : 2 * edge + 1 < tables.1.length) :
    (markerLeafNumericStepProgram.run
      ((true, 2 * site), tables)).1[2 * edge + 1]? =
      tables.1[2 * edge + 1]? := by
  rw [markerLeafNumericStepProgram_run]
  simp only [pendantNumericTables]
  have hneq : 2 * edge + 1 ≠ 2 * site := by omega
  have hneq' : 2 * site ≠ 2 * edge + 1 := Ne.symm hneq
  simp [List.getElem?_append, hindex, hneq']

/-- A marker leaf step without attachment keeps the odd entries of old edges. -/
theorem markerLeafNumericStep_isolated_oldOdd
    (tables : List ℕ × List ℕ)
    (edge site : ℕ)
    (hindex : 2 * edge + 1 < tables.1.length) :
    (markerLeafNumericStepProgram.run
      ((false, site), tables)).1[2 * edge + 1]? =
      tables.1[2 * edge + 1]? := by
  rw [markerLeafNumericStepProgram_run]
  simp [List.getElem?_append, hindex]

/-- The new right dart is a singleton rotation vertex, whether the
marker edge is attached or isolated. -/
theorem markerLeafNumericStep_newRight
    (tables : List ℕ × List ℕ)
    (attached : Bool) (site : ℕ) :
    (markerLeafNumericStepProgram.run
      ((attached, site), tables)).1[tables.1.length + 1]? =
      some (tables.1.length + 1) := by
  cases attached <;>
    simp [markerLeafNumericStepProgram_run, pendantNumericTables]

/-- Every right dart present before one even-site marker step keeps
its rotation successor. -/
theorem markerLeafNumericStep_oldRight
    (tables : List ℕ × List ℕ)
    (attached : Bool) (site edge : ℕ)
    (hindex : 2 * edge + 1 < tables.1.length) :
    (markerLeafNumericStepProgram.run
      ((attached, 2 * site), tables)).1[2 * edge + 1]? =
      tables.1[2 * edge + 1]? := by
  cases attached with
  | false => exact markerLeafNumericStep_isolated_oldOdd tables edge _ hindex
  | true => exact markerLeafNumericStep_oldOdd tables edge site hindex

/-- Each attached control has an even physical site. Isolated controls
ignore the site field. -/
def MarkerControlsEven (controls : List (Bool × ℕ)) : Prop :=
  ∀ control ∈ controls,
    control.1 = false ∨ ∃ site, control.2 = 2 * site

/-- Every old right-dart rotation entry survives an arbitrary sequence
of even-site marker steps, including isolated-marker steps. -/
theorem markerLeafNumericFold_oldRight
    (tables : List ℕ × List ℕ)
    (controls : List (Bool × ℕ))
    (heven : MarkerControlsEven controls)
    (edge : ℕ)
    (hindex : 2 * edge + 1 < tables.1.length) :
    (stateAfter markerLeafNumericThreadStep.run
      tables controls).1[2 * edge + 1]? =
      tables.1[2 * edge + 1]? := by
  induction controls generalizing tables with
  | nil => rfl
  | cons control rest ih =>
      let next := markerLeafNumericThreadStep.run (tables, control)
      have hfirst : next.1[2 * edge + 1]? =
          tables.1[2 * edge + 1]? := by
        rcases control with ⟨attached, site⟩
        cases attached with
        | false =>
          change (markerLeafNumericStepProgram.run
            ((false, site), tables)).1[2 * edge + 1]? = _
          exact markerLeafNumericStep_isolated_oldOdd
            tables edge site hindex
        | true =>
          rcases heven (true, site) (by simp) with
            hzero | ⟨half, hsite⟩
          · cases hzero
          · change (markerLeafNumericStepProgram.run
              ((true, site), tables)).1[2 * edge + 1]? = _
            change site = 2 * half at hsite
            rw [hsite]
            exact markerLeafNumericStep_oldRight
              tables true half edge hindex
      have hnext : 2 * edge + 1 < next.1.length := by
        change 2 * edge + 1 <
          (markerLeafNumericStepProgram.run
            (control, tables)).1.length
        rw [markerLeafNumericStep_rotationLength]
        omega
      have hrest : MarkerControlsEven rest := by
        intro control hmem
        exact heven control (by simp [hmem])
      change (stateAfter markerLeafNumericThreadStep.run
        next rest).1[2 * edge + 1]? = _
      exact (ih next hrest hnext).trans hfirst

/-- The right dart created at a chosen step remains a singleton after
all later even-site marker steps. The input rotation table has two
entries per old edge. -/
theorem markerLeafNumericFold_newRightAt
    (tables : List ℕ × List ℕ)
    (oldEdgeCount : ℕ)
    (hbase : tables.1.length = 2 * oldEdgeCount)
    (controls : List (Bool × ℕ))
    (heven : MarkerControlsEven controls)
    (step : ℕ) (hstep : step < controls.length) :
    (stateAfter markerLeafNumericThreadStep.run
      tables controls).1[2 * (oldEdgeCount + step) + 1]? =
      some (2 * (oldEdgeCount + step) + 1) := by
  induction controls generalizing tables oldEdgeCount step with
  | nil => simp at hstep
  | cons control rest ih =>
      let next := markerLeafNumericThreadStep.run (tables, control)
      have hrest : MarkerControlsEven rest := by
        intro entry hmem
        exact heven entry (by simp [hmem])
      have hnext : next.1.length = 2 * (oldEdgeCount + 1) := by
        change (markerLeafNumericStepProgram.run
          (control, tables)).1.length = _
        rw [markerLeafNumericStep_rotationLength, hbase]
        omega
      cases step with
      | zero =>
          have hcreated : next.1[2 * oldEdgeCount + 1]? =
              some (2 * oldEdgeCount + 1) := by
            change (markerLeafNumericStepProgram.run
              (control, tables)).1[2 * oldEdgeCount + 1]? = _
            rw [← hbase]
            exact markerLeafNumericStep_newRight
              tables control.1 control.2
          have hwithin : 2 * oldEdgeCount + 1 < next.1.length := by
            rw [hnext]
            omega
          change (stateAfter markerLeafNumericThreadStep.run
            next rest).1[2 * (oldEdgeCount + 0) + 1]? = _
          simpa only [add_zero] using
            (markerLeafNumericFold_oldRight next rest hrest
              oldEdgeCount hwithin).trans hcreated
      | succ later =>
          have hlater : later < rest.length := by
            simpa using hstep
          change (stateAfter markerLeafNumericThreadStep.run
            next rest).1[2 * (oldEdgeCount + (later + 1)) + 1]? = _
          have hindex : 2 * (oldEdgeCount + (later + 1)) + 1 =
              2 * ((oldEdgeCount + 1) + later) + 1 := by omega
          rw [hindex]
          exact ih next (oldEdgeCount + 1) hnext hrest later hlater

/-- The public raw-code control scanner always emits even attachment
sites; its isolated controls are unconstrained because their site is
ignored. -/
theorem raw_code_marker_controls_even (code : RawCode) :
    MarkerControlsEven (rawCodeMarkerControlProgram.run code) := by
  rw [rawCodeMarkerControlProgram_run]
  intro control hmem
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp hmem
  right
  exact ⟨((row.ports.map Fin.val).reverse[0]?.getD 0), rfl⟩

/-- The canonical schedule of a numbered CSP has exactly those
physically printed even controls. -/
theorem BooleanCSPIncidenceCodeOrder.marker_schedule_controls_even
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem) :
    MarkerControlsEven
      (markerLeafScheduleControls (numbering.markerSchedule problem)
        (toMapCode (numbering.rawCode problem)
          (canonicalRotation (numbering.rawCode problem)
            (numbering.leftIncidence problem)
            (numbering.rightIncidence problem)))
        (Fintype.card problem.Variable)) := by
  rw [← numbering.markerControlProgram_eq_schedule problem]
  exact raw_code_marker_controls_even (numbering.rawCode problem)

/-- On a supplied planar CSP incidence embedding, the scheduled
numeric map leaves every old right-dart rotation entry unchanged. -/
theorem BooleanCSPPlanarIncidenceInput.markerSchedule_oldRight
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (edge : Fin (Fintype.card (BooleanOccurrencePort problem))) :
    let numbering := embedding.numbering
    let base := toMapCode (numbering.rawCode problem)
      (canonicalRotation (numbering.rawCode problem)
        (numbering.leftIncidence problem)
        (numbering.rightIncidence problem))
    (markerMapNumericTables
      ((numbering.markerSchedule problem).build
        (Fintype.card problem.Variable) base)).1[2 * edge.val + 1]? =
      (markerMapNumericTables base).1[2 * edge.val + 1]? := by
  dsimp only
  let numbering := embedding.numbering
  let base := toMapCode (numbering.rawCode problem)
    (canonicalRotation (numbering.rawCode problem)
      (numbering.leftIncidence problem)
      (numbering.rightIncidence problem))
  let controls := markerLeafScheduleControls
    (numbering.markerSchedule problem) base
    (Fintype.card problem.Variable)
  have hfold := markerLeafScheduleControls_numericFold_correct
    (numbering.markerSchedule problem) base embedding.baseMapPlane
    (Fintype.card problem.Variable)
  have hindex : 2 * edge.val + 1 <
      (markerMapNumericTables base).1.length := by
    simp only [markerMapNumericTables, List.length_ofFn]
    change 2 * edge.val + 1 <
      Fintype.card (BooleanOccurrencePort problem) * 2
    omega
  change (markerMapNumericTables
      ((numbering.markerSchedule problem).build
        (Fintype.card problem.Variable) base)).1[2 * edge.val + 1]? = _
  rw [← hfold]
  exact markerLeafNumericFold_oldRight
    (markerMapNumericTables base) controls
    (numbering.marker_schedule_controls_even problem) edge.val hindex

/-- The scheduled map's new marker right dart is a singleton, even
when that variable had no old occurrence edge. -/
theorem BooleanCSPPlanarIncidenceInput.markerSchedule_newRight
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (row : Fin (Fintype.card problem.Variable)) :
    let numbering := embedding.numbering
    let base := toMapCode (numbering.rawCode problem)
      (canonicalRotation (numbering.rawCode problem)
        (numbering.leftIncidence problem)
        (numbering.rightIncidence problem))
    (markerMapNumericTables
      ((numbering.markerSchedule problem).build
        (Fintype.card problem.Variable) base)).1[
          2 * (Fintype.card (BooleanOccurrencePort problem) + row.val) + 1]? =
      some (2 * (Fintype.card (BooleanOccurrencePort problem) + row.val) + 1) := by
  dsimp only
  let numbering := embedding.numbering
  let base := toMapCode (numbering.rawCode problem)
    (canonicalRotation (numbering.rawCode problem)
      (numbering.leftIncidence problem)
      (numbering.rightIncidence problem))
  let controls := markerLeafScheduleControls
    (numbering.markerSchedule problem) base
    (Fintype.card problem.Variable)
  have hfold := markerLeafScheduleControls_numericFold_correct
    (numbering.markerSchedule problem) base embedding.baseMapPlane
    (Fintype.card problem.Variable)
  have hbase : (markerMapNumericTables base).1.length =
      2 * Fintype.card (BooleanOccurrencePort problem) := by
    simp only [markerMapNumericTables, List.length_ofFn]
    change Fintype.card (BooleanOccurrencePort problem) * 2 =
      2 * Fintype.card (BooleanOccurrencePort problem)
    omega
  change (markerMapNumericTables
      ((numbering.markerSchedule problem).build
        (Fintype.card problem.Variable) base)).1[_]? = _
  rw [← hfold]
  have hlen : controls.length = Fintype.card problem.Variable :=
    markerLeafScheduleControls_length _ _ _
  exact markerLeafNumericFold_newRightAt
    (markerMapNumericTables base)
    (Fintype.card (BooleanOccurrencePort problem)) hbase
    controls (numbering.marker_schedule_controls_even problem)
    row.val (by omega)

end SymPlGH.Bridge
