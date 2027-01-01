module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerControlDistinct
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIncidencePlanarInput
public import SymPlGH.Bridge.MarkerLeafNumericOldRotation

/-!
# Selected left-dart rotation in the Boolean CSP marker schedule

At a positive-degree variable, the source-paid marker control attaches
after its final old left dart. Other variable controls select distinct
old darts. The complete numeric fold therefore sends that last old
dart to this variable's new marker dart.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The marker fold keeps the rotation at the selected anchor. -/
theorem BooleanCSPIncidenceCodeOrder.markerFold_selectedAnchor
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (tables : List ℕ × List ℕ)
    (hlen : tables.1.length =
      2 * Fintype.card (BooleanOccurrencePort problem))
    (row : Fin (Fintype.card problem.Variable))
    (hpositive : 0 < numbering.variableArity problem row) :
    ((stateAfter markerLeafNumericThreadStep.run tables
      (rawCodeMarkerControlProgram.run
        (numbering.rawCode problem))).1)[numbering.markerAnchorNat problem
        (numbering.variableIndex.symm row) hpositive]? =
      some (tables.1.length + 2 * row.val) := by
  let controls := rawCodeMarkerControlProgram.run
    (numbering.rawCode problem)
  let anchor := numbering.markerAnchorNat problem
    (numbering.variableIndex.symm row) hpositive
  have hlength : controls.length = Fintype.card problem.Variable := by
    simp [controls, BooleanCSPIncidenceCodeOrder.rawCode]
  let selected : Fin controls.length :=
    ⟨row.val, by rw [hlength]; exact row.isLt⟩
  have hcontrol : controls.get selected = (true, anchor) := by
    have hrun := congrArg
      (fun values : List (Bool × ℕ) => values[row.val]?)
      (numbering.markerControlProgram_run problem)
    have hright :
        (List.ofFn fun current : Fin (Fintype.card problem.Variable) =>
          if h : 0 < numbering.variableArity problem current then
            (true, numbering.markerAnchorNat problem
              (numbering.variableIndex.symm current) h)
          else (false, 0))[row.val]? = some (true, anchor) := by
      simp [row.isLt, hpositive, anchor]
    have hopt : controls[row.val]? = some (true, anchor) :=
      hrun.trans hright
    rw [List.getElem?_eq_getElem selected.isLt] at hopt
    exact Option.some.inj hopt
  have hpair := numbering.markerControls_attached_pairwise problem
  have hlater : MarkerControlsAvoid
      (controls.drop (row.val + 1)) anchor := by
    have h := markerControlsAvoid_drop_succ controls
      (by simpa [controls] using hpair) selected
      (by
        rw [hcontrol])
    have hcomponent := congrArg Prod.snd hcontrol
    change (controls.get selected).2 = anchor at hcomponent
    rw [hcomponent] at h
    exact h
  have hanchor : anchor < tables.1.length := by
    have hbase := numbering.markerAnchorNat_lt_base
      problem (numbering.variableIndex.symm row) hpositive
    change anchor <
      Fintype.card (BooleanOccurrencePort problem) * 2 at hbase
    omega
  have hsplit : controls =
      controls.take row.val ++ (true, anchor) ::
        controls.drop (row.val + 1) := by
    have hfront := List.take_append_getElem selected.isLt
    have hwhole := List.take_append_drop (row.val + 1) controls
    change controls.take row.val ++ [controls[row.val]] =
      controls.take (row.val + 1) at hfront
    rw [← hfront] at hwhole
    change controls[row.val] = (true, anchor) at hcontrol
    simpa [List.append_assoc, hcontrol] using hwhole.symm
  change (stateAfter markerLeafNumericThreadStep.run
    tables controls).1[anchor]? = _
  rw [hsplit]
  have hresult := markerLeafNumericFold_selectedLast tables
    (controls.take row.val) (controls.drop (row.val + 1))
    anchor hanchor hlater
  simpa [List.length_take, hlength, row.isLt] using hresult

/-- In the actual planar marker schedule, the final old occurrence
dart of a nonempty variable row rotates to that row's new marker dart. -/
theorem BooleanCSPPlanarIncidenceInput.markerSchedule_selectedAnchor
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (row : Fin (Fintype.card problem.Variable))
    (hpositive : 0 < embedding.numbering.variableArity problem row) :
    let numbering := embedding.numbering
    let base := toMapCode (numbering.rawCode problem)
      (canonicalRotation (numbering.rawCode problem)
        (numbering.leftIncidence problem)
        (numbering.rightIncidence problem))
    let built := (numbering.markerSchedule problem).build
      (Fintype.card problem.Variable) base
    ((markerMapNumericTables built).1)[numbering.markerAnchorNat problem
        (numbering.variableIndex.symm row) hpositive]? =
      some (base.dartCount + 2 * row.val) := by
  let numbering := embedding.numbering
  let base := toMapCode (numbering.rawCode problem)
    (canonicalRotation (numbering.rawCode problem)
      (numbering.leftIncidence problem)
      (numbering.rightIncidence problem))
  let built := (numbering.markerSchedule problem).build
    (Fintype.card problem.Variable) base
  have hfold := numbering.markerFold_selectedAnchor problem
    (markerMapNumericTables base)
    (by
      simp [markerMapNumericTables, base,
        BooleanCSPIncidenceCodeOrder.rawCode]
      omega)
    row hpositive
  have hcontrols := numbering.markerControlProgram_eq_schedule problem
  rw [hcontrols] at hfold
  have hcorrect := markerLeafScheduleControls_numericFold_correct
    (numbering.markerSchedule problem) base
    embedding.baseMapPlane (Fintype.card problem.Variable)
  rw [hcorrect] at hfold
  have hbaselen : (markerMapNumericTables base).1.length =
      base.dartCount := by simp [markerMapNumericTables]
  rw [hbaselen] at hfold
  exact hfold

end SymPlGH.Bridge
