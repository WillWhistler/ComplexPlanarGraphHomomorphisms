module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerLeftRotationOther

/-!
# New left marker darts in the Boolean CSP marker schedule

A positive-degree marker inherits the successor of the selected old
left dart. An isolated marker is a singleton rotation vertex. Later
controls select only old darts, so both new entries persist.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.TM2ThreadedListFold

/-- A positive-degree variable's new left marker dart follows the
base successor of its final old occurrence. -/
theorem BooleanCSPIncidenceCodeOrder.markerFold_newNear_positive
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
        (numbering.rawCode problem))).1)[tables.1.length + 2 * row.val]? =
      tables.1[numbering.markerAnchorNat problem
        (numbering.variableIndex.symm row) hpositive]? := by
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
  have hearlier : MarkerControlsAvoid
      (controls.take row.val) anchor := by
    have h := markerControlsAvoid_take controls
      (by simpa [controls] using hpair) selected
      (by rw [hcontrol])
    have hcomponent := congrArg Prod.snd hcontrol
    change (controls.get selected).2 = anchor at hcomponent
    rw [hcomponent] at h
    exact h
  have hlater : MarkerControlsAvoid
      (controls.drop (row.val + 1))
      (tables.1.length + 2 * (controls.take row.val).length) := by
    have h := numbering.markerControls_laterAvoidNew problem row
    have htake : (controls.take row.val).length = row.val := by
      simp [List.length_take, hlength]
    rw [hlen, htake]
    exact h
  have hanchor : anchor < tables.1.length := by
    have hbase := numbering.markerAnchorNat_lt_base problem
      (numbering.variableIndex.symm row) hpositive
    change anchor <
      Fintype.card (BooleanOccurrencePort problem) * 2 at hbase
    omega
  have hfront := List.take_append_getElem selected.isLt
  have hwhole := List.take_append_drop (row.val + 1) controls
  have hsplit : controls =
      controls.take row.val ++ (true, anchor) ::
        controls.drop (row.val + 1) := by
    change controls.take row.val ++ [controls[row.val]] =
      controls.take (row.val + 1) at hfront
    rw [← hfront] at hwhole
    change controls[row.val] = (true, anchor) at hcontrol
    simpa [List.append_assoc, hcontrol] using hwhole.symm
  change (stateAfter markerLeafNumericThreadStep.run
    tables controls).1[tables.1.length + 2 * row.val]? = _
  rw [hsplit]
  have hresult := markerLeafNumericFold_newNear_attached
    tables (controls.take row.val) (controls.drop (row.val + 1))
    anchor hanchor hearlier hlater
  simpa [List.length_take, hlength, row.isLt] using hresult

/-- At an isolated variable, the new left marker dart stays a
singleton rotation vertex throughout the complete schedule. -/
theorem BooleanCSPIncidenceCodeOrder.markerFold_newNear_isolated
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (tables : List ℕ × List ℕ)
    (hlen : tables.1.length =
      2 * Fintype.card (BooleanOccurrencePort problem))
    (row : Fin (Fintype.card problem.Variable))
    (hzero : numbering.variableArity problem row = 0) :
    ((stateAfter markerLeafNumericThreadStep.run tables
      (rawCodeMarkerControlProgram.run
        (numbering.rawCode problem))).1)[tables.1.length + 2 * row.val]? =
      some (tables.1.length + 2 * row.val) := by
  let controls := rawCodeMarkerControlProgram.run
    (numbering.rawCode problem)
  have hlength : controls.length = Fintype.card problem.Variable := by
    simp [controls, BooleanCSPIncidenceCodeOrder.rawCode]
  let selected : Fin controls.length :=
    ⟨row.val, by rw [hlength]; exact row.isLt⟩
  have hcontrol : controls.get selected = (false, 0) := by
    have hrun := congrArg
      (fun values : List (Bool × ℕ) => values[row.val]?)
      (numbering.markerControlProgram_run problem)
    have hright :
        (List.ofFn fun current : Fin (Fintype.card problem.Variable) =>
          if h : 0 < numbering.variableArity problem current then
            (true, numbering.markerAnchorNat problem
              (numbering.variableIndex.symm current) h)
          else (false, 0))[row.val]? = some (false, 0) := by
      simp [row.isLt, hzero]
    have hopt : controls[row.val]? = some (false, 0) :=
      hrun.trans hright
    rw [List.getElem?_eq_getElem selected.isLt] at hopt
    exact Option.some.inj hopt
  have hlater : MarkerControlsAvoid
      (controls.drop (row.val + 1))
      (tables.1.length + 2 * (controls.take row.val).length) := by
    have h := numbering.markerControls_laterAvoidNew problem row
    have htake : (controls.take row.val).length = row.val := by
      simp [List.length_take, hlength]
    rw [hlen, htake]
    exact h
  have hfront := List.take_append_getElem selected.isLt
  have hwhole := List.take_append_drop (row.val + 1) controls
  have hsplit : controls =
      controls.take row.val ++ (false, 0) ::
        controls.drop (row.val + 1) := by
    change controls.take row.val ++ [controls[row.val]] =
      controls.take (row.val + 1) at hfront
    rw [← hfront] at hwhole
    change controls[row.val] = (false, 0) at hcontrol
    simpa [List.append_assoc, hcontrol] using hwhole.symm
  change (stateAfter markerLeafNumericThreadStep.run
    tables controls).1[tables.1.length + 2 * row.val]? = _
  rw [hsplit]
  have hresult := markerLeafNumericFold_newNear_isolated
    tables (controls.take row.val) (controls.drop (row.val + 1))
    0 hlater
  simpa [List.length_take, hlength, row.isLt] using hresult

/-- The scheduled map's new left dart at a nonempty row inherits the
base map's old successor at the chosen last-occurrence anchor. -/
theorem BooleanCSPPlanarIncidenceInput.markerSchedule_newNear_positive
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
    ((markerMapNumericTables built).1)[base.dartCount + 2 * row.val]? =
      ((markerMapNumericTables base).1)[numbering.markerAnchorNat problem
        (numbering.variableIndex.symm row) hpositive]? := by
  let numbering := embedding.numbering
  let base := toMapCode (numbering.rawCode problem)
    (canonicalRotation (numbering.rawCode problem)
      (numbering.leftIncidence problem)
      (numbering.rightIncidence problem))
  let built := (numbering.markerSchedule problem).build
    (Fintype.card problem.Variable) base
  have hfold := numbering.markerFold_newNear_positive problem
    (markerMapNumericTables base)
    (by
      simp [markerMapNumericTables, base,
        BooleanCSPIncidenceCodeOrder.rawCode]
      omega)
    row hpositive
  rw [numbering.markerControlProgram_eq_schedule problem] at hfold
  rw [markerLeafScheduleControls_numericFold_correct
    (numbering.markerSchedule problem) base
    embedding.baseMapPlane (Fintype.card problem.Variable)] at hfold
  have hbaselen : (markerMapNumericTables base).1.length =
      base.dartCount := by simp [markerMapNumericTables]
  rw [hbaselen] at hfold
  exact hfold

/-- The scheduled map's new left dart at an isolated row remains a
singleton fixed point of the rotation. -/
theorem BooleanCSPPlanarIncidenceInput.markerSchedule_newNear_isolated
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (row : Fin (Fintype.card problem.Variable))
    (hzero : embedding.numbering.variableArity problem row = 0) :
    let numbering := embedding.numbering
    let base := toMapCode (numbering.rawCode problem)
      (canonicalRotation (numbering.rawCode problem)
        (numbering.leftIncidence problem)
        (numbering.rightIncidence problem))
    let built := (numbering.markerSchedule problem).build
      (Fintype.card problem.Variable) base
    ((markerMapNumericTables built).1)[base.dartCount + 2 * row.val]? =
      some (base.dartCount + 2 * row.val) := by
  let numbering := embedding.numbering
  let base := toMapCode (numbering.rawCode problem)
    (canonicalRotation (numbering.rawCode problem)
      (numbering.leftIncidence problem)
      (numbering.rightIncidence problem))
  let built := (numbering.markerSchedule problem).build
    (Fintype.card problem.Variable) base
  have hfold := numbering.markerFold_newNear_isolated problem
    (markerMapNumericTables base)
    (by
      simp [markerMapNumericTables, base,
        BooleanCSPIncidenceCodeOrder.rawCode]
      omega)
    row hzero
  rw [numbering.markerControlProgram_eq_schedule problem] at hfold
  rw [markerLeafScheduleControls_numericFold_correct
    (numbering.markerSchedule problem) base
    embedding.baseMapPlane (Fintype.card problem.Variable)] at hfold
  have hbaselen : (markerMapNumericTables base).1.length =
      base.dartCount := by simp [markerMapNumericTables]
  rw [hbaselen] at hfold
  exact hfold

end SymPlGH.Bridge
