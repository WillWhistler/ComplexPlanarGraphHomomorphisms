module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandUnselectedFold

/-!
# Final near-dart readouts in a signed-NAND unary fold

The near dart created at an attached step inherits the selected site's
old successor. If no later step selects that new dart, the value
survives to the final map. An isolated first unary instead starts a
singleton rotation vertex.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.TM2ThreadedListFold
open PlanarHom.Complexity
open SymPlGH.GHStatement

/-- A fresh attached near dart inherits the selected site's successor
at the exact preceding fold state. Earlier controls may have changed
the selected site's value; no assumption about old-base sites is made. -/
theorem markerLeafNumericFold_newNearAt
    (tables : List ℕ × List ℕ)
    (controls : List (Bool × ℕ))
    (index : Fin controls.length) (site : ℕ)
    (hcontrol : controls.get index = (true, site))
    (hbound : site < tables.1.length + 2 * index.val)
    (hlater : MarkerControlsAvoid
      (controls.drop (index.val + 1))
      (tables.1.length + 2 * index.val)) :
    (stateAfter markerLeafNumericThreadStep.run
      tables controls).1[tables.1.length + 2 * index.val]? =
    (stateAfter markerLeafNumericThreadStep.run
      tables (controls.take index.val)).1[site]? := by
  let earlier := controls.take index.val
  let later := controls.drop (index.val + 1)
  let before := stateAfter markerLeafNumericThreadStep.run
    tables earlier
  have hearlierLength : earlier.length = index.val := by
    simp [earlier, List.length_take, index.isLt.le]
  have hbeforeLength : before.1.length =
      tables.1.length + 2 * index.val := by
    rw [markerLeafNumericFold_oldRotationLength]
    exact congrArg (fun count => tables.1.length + 2 * count)
      hearlierLength
  have hbeforeBound : site < before.1.length := by omega
  let selected := markerLeafNumericThreadStep.run
    (before, (true, site))
  have hnew : selected.1[before.1.length]? = before.1[site]? := by
    change (markerLeafNumericStepProgram.run
      ((true, site), before)).1[before.1.length]? = _
    exact markerLeafNumericStep_newNear before site hbeforeBound
  have hnewBound : before.1.length < selected.1.length := by
    change before.1.length < (markerLeafNumericStepProgram.run
      ((true, site), before)).1.length
    rw [markerLeafNumericStep_oldRotationLength]
    omega
  have hfront := List.take_append_getElem index.isLt
  have hwhole := List.take_append_drop (index.val + 1) controls
  have hsplit : controls = earlier ++ (true, site) :: later := by
    change earlier ++ [controls[index.val]] =
      controls.take (index.val + 1) at hfront
    rw [← hfront] at hwhole
    change controls[index.val] = (true, site) at hcontrol
    simpa only [List.append_assoc, List.singleton_append,
      hcontrol] using hwhole.symm
  calc
    (stateAfter markerLeafNumericThreadStep.run
      tables controls).1[tables.1.length + 2 * index.val]? =
        (stateAfter markerLeafNumericThreadStep.run
          tables (earlier ++ (true, site) :: later)).1[
            tables.1.length + 2 * index.val]? :=
      congrArg (fun current =>
        (stateAfter markerLeafNumericThreadStep.run
          tables current).1[tables.1.length + 2 * index.val]?) hsplit
    _ = before.1[site]? := by
      rw [stateAfter_append]
      change (stateAfter markerLeafNumericThreadStep.run
        selected later).1[tables.1.length + 2 * index.val]? = _
      rw [← hbeforeLength]
      rw [markerLeafNumericFold_oldOther selected later
        before.1.length hnewBound (by
          simpa only [hbeforeLength] using hlater)]
      exact hnew

/-- A fresh isolated near dart is still a singleton after a fold if
later controls do not choose it as an attachment site. -/
theorem markerLeafNumericFold_isolatedNearAt
    (tables : List ℕ × List ℕ)
    (controls : List (Bool × ℕ))
    (index : Fin controls.length)
    (hcontrol : controls.get index = (false, 0))
    (hlater : MarkerControlsAvoid
      (controls.drop (index.val + 1))
      (tables.1.length + 2 * index.val)) :
    (stateAfter markerLeafNumericThreadStep.run
      tables controls).1[tables.1.length + 2 * index.val]? =
      some (tables.1.length + 2 * index.val) := by
  let earlier := controls.take index.val
  let later := controls.drop (index.val + 1)
  have hearlierLength : earlier.length = index.val := by
    simp [earlier, List.length_take, index.isLt.le]
  have hfront := List.take_append_getElem index.isLt
  have hwhole := List.take_append_drop (index.val + 1) controls
  have hsplit : controls = earlier ++ (false, 0) :: later := by
    change earlier ++ [controls[index.val]] =
      controls.take (index.val + 1) at hfront
    rw [← hfront] at hwhole
    change controls[index.val] = (false, 0) at hcontrol
    simpa only [List.append_assoc, List.singleton_append,
      hcontrol] using hwhole.symm
  have hresult := markerLeafNumericFold_newNear_isolated
    tables earlier later 0 (by
      simpa only [hearlierLength] using hlater)
  have hresult' :
      (stateAfter markerLeafNumericThreadStep.run
        tables (earlier ++ (false, 0) :: later)).1[
          tables.1.length + 2 * index.val]? =
        some (tables.1.length + 2 * index.val) := by
    simpa only [hearlierLength] using hresult
  exact (congrArg (fun current =>
    (stateAfter markerLeafNumericThreadStep.run
      tables current).1[tables.1.length + 2 * index.val]?)
        hsplit).trans hresult'

/-- If a unary is the last one at its original source variable, no
later physical control can select its fresh near dart. A later control
with that site would name the same flattened unary scope occurrence
and hence the same variable. -/
theorem caiFuSignedNandUnaryControls_laterAvoidFinal
    (g : MixedCode) (hg : g.Valid 1 1)
    (index : Fin g.unaries.length)
    (hlast : ∀ later : Fin g.unaries.length,
      index.val < later.val →
        g.unaries[later.val].1 ≠ g.unaries[index.val].1) :
    MarkerControlsAvoid
      ((List.ofFn fun current : Fin g.unaries.length =>
        match caiFuSignedNandUnaryLeafSite g hg current with
        | none => (false, 0)
        | some site => (true, 2 * site)).drop
          (index.val + 1))
      (2 * (2 * g.edges.length + index.val)) := by
  let controls : List (Bool × ℕ) :=
    List.ofFn fun current : Fin g.unaries.length =>
      match caiFuSignedNandUnaryLeafSite g hg current with
      | none => (false, 0)
      | some site => (true, 2 * site)
  intro control hmem
  obtain ⟨offset, hoffset, hread⟩ :=
    List.mem_iff_getElem.mp hmem
  have hfull : index.val + 1 + offset < g.unaries.length := by
    simp only [List.length_drop, List.length_ofFn] at hoffset
    omega
  let later : Fin g.unaries.length :=
    ⟨index.val + 1 + offset, hfull⟩
  have hcontrolsLength : controls.length =
      g.unaries.length := by simp [controls]
  have hcontrol : control =
      controls[later.val]'(by
        rw [hcontrolsLength]
        exact later.isLt) := by
    have hdrop :
        (controls.drop (index.val + 1))[offset] =
          controls[index.val + 1 + offset]'(by
            rw [hcontrolsLength]
            exact hfull) := by
      exact List.getElem_drop
    exact hread.symm.trans hdrop
  rw [hcontrol]
  simp only [controls, List.getElem_ofFn]
  change
    (match caiFuSignedNandUnaryLeafSite g hg later with
      | none => (false, 0)
      | some site => (true, 2 * site)).1 = false ∨
    (match caiFuSignedNandUnaryLeafSite g hg later with
      | none => (false, 0)
      | some site => (true, 2 * site)).2 ≠
        2 * (2 * g.edges.length + index.val)
  cases hsite : caiFuSignedNandUnaryLeafSite g hg later with
  | none => exact Or.inl rfl
  | some site =>
      right
      change 2 * site ≠
        2 * (2 * g.edges.length + index.val)
      intro heq
      have hsiteEq : site =
          2 * g.edges.length + index.val := by omega
      have hsourceLater :=
        (caiFuSignedNandUnaryLeafSite_source
          g hg later site hsite).2
      have hsourceIndex := caiFuSignedNand_unaryScopeID g index
      rw [hsiteEq] at hsourceLater
      have hsame :
          g.unaries[later.val].1 =
            g.unaries[index.val].1 :=
        Option.some.inj
          (hsourceLater.symm.trans hsourceIndex)
      exact hlast later (by dsimp [later]; omega) hsame

/-- A last unary at an isolated variable contributes a singleton
near-dart cycle to the final certified planar map. -/
theorem caiFuSignedNandBinarySchedule_finalIsolatedNear
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.unaries.length)
    (hsite : caiFuSignedNandUnaryLeafSite
      input.val input.property.1 index = none)
    (hlast : ∀ later : Fin input.val.unaries.length,
      index.val < later.val →
        input.val.unaries[later.val].1 ≠
          input.val.unaries[index.val].1) :
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).1[
              2 * (2 * input.val.edges.length + index.val)]? =
      some (2 * (2 * input.val.edges.length + index.val)) := by
  let g := input.val
  let base := binaryLRComputedIncidenceMap g input.property.1
  let controls : List (Bool × ℕ) :=
    List.ofFn fun current : Fin g.unaries.length =>
      match caiFuSignedNandUnaryLeafSite g input.property.1 current with
      | none => (false, 0)
      | some site => (true, 2 * site)
  let selected : Fin controls.length :=
    ⟨index.val, by simp [controls, g, index.isLt]⟩
  have hselectedVal : selected.val = index.val := rfl
  have hcontrol : controls.get selected = (false, 0) := by
    simp [controls, selected, g, hsite]
  have hbaseLength :
      (markerMapNumericTables base).1.length =
        4 * g.edges.length := by
    simp [markerMapNumericTables, base]
  have hlater : MarkerControlsAvoid
      (controls.drop (selected.val + 1))
      ((markerMapNumericTables base).1.length +
        2 * selected.val) := by
    have h := caiFuSignedNandUnaryControls_laterAvoidFinal
      g input.property.1 index hlast
    have harith :
        (markerMapNumericTables base).1.length +
          2 * selected.val =
            2 * (2 * g.edges.length + index.val) := by
      rw [hbaseLength, hselectedVal]
      omega
    simpa only [controls, selected, harith] using h
  have hresult := markerLeafNumericFold_isolatedNearAt
    (markerMapNumericTables base) controls selected
      hcontrol hlater
  have hfold := caiFuSignedNandUnaryLeafSchedule_numericFold
    g input.property.1 base
      (binaryLRComputedIncidenceMap_dartCount g input.property.1)
      (binaryLRComputedIncidenceMap_isPlanar g input.property)
  have hfoldRead := congrArg
    (fun tables : List ℕ × List ℕ =>
      tables.1[(markerMapNumericTables base).1.length +
        2 * selected.val]?) hfold
  have hfinal := hfoldRead.symm.trans hresult
  have harith :
      (markerMapNumericTables base).1.length +
        2 * selected.val =
          2 * (2 * g.edges.length + index.val) := by
    rw [hbaseLength, hselectedVal]
    omega
  simpa only [harith] using hfinal

/-- A last attached unary's final near dart inherits the selected
site's successor in the actual map immediately before insertion.
The source condition excludes only later unaries at this variable. -/
theorem caiFuSignedNandBinarySchedule_finalAttachedNear
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.unaries.length)
    (site : ℕ)
    (hsite : caiFuSignedNandUnaryLeafSite
      input.val input.property.1 index = some site)
    (hlast : ∀ later : Fin input.val.unaries.length,
      index.val < later.val →
        input.val.unaries[later.val].1 ≠
          input.val.unaries[index.val].1) :
    let base := binaryLRComputedIncidenceMap
      input.val input.property.1
    let schedule := caiFuSignedNandUnaryLeafSchedule
      input.val input.property.1
    (markerMapNumericTables
      (schedule.build input.val.unaries.length base)).1[
        2 * (2 * input.val.edges.length + index.val)]? =
    (markerMapNumericTables
      (schedule.build index.val base)).1[2 * site]? := by
  dsimp
  let g := input.val
  let base := binaryLRComputedIncidenceMap g input.property.1
  let schedule := caiFuSignedNandUnaryLeafSchedule
    g input.property.1
  let controls : List (Bool × ℕ) :=
    List.ofFn fun current : Fin g.unaries.length =>
      match caiFuSignedNandUnaryLeafSite g input.property.1 current with
      | none => (false, 0)
      | some selectedSite => (true, 2 * selectedSite)
  let selected : Fin controls.length :=
    ⟨index.val, by simp [controls, g, index.isLt]⟩
  have hselectedVal : selected.val = index.val := rfl
  have hcontrol : controls.get selected = (true, 2 * site) := by
    simp [controls, selected, g, hsite]
  have hbaseLength :
      (markerMapNumericTables base).1.length =
        4 * g.edges.length := by
    simp [markerMapNumericTables, base]
  have hsiteSmall :=
    (caiFuSignedNandUnaryLeafSite_source
      g input.property.1 index site hsite).1
  have hbound : 2 * site <
      (markerMapNumericTables base).1.length +
        2 * selected.val := by
    rw [hbaseLength, hselectedVal]
    omega
  have hlater : MarkerControlsAvoid
      (controls.drop (selected.val + 1))
      ((markerMapNumericTables base).1.length +
        2 * selected.val) := by
    have h := caiFuSignedNandUnaryControls_laterAvoidFinal
      g input.property.1 index hlast
    have harith :
        (markerMapNumericTables base).1.length +
          2 * selected.val =
            2 * (2 * g.edges.length + index.val) := by
      rw [hbaseLength, hselectedVal]
      omega
    simpa only [controls, selected, harith] using h
  have hresult := markerLeafNumericFold_newNearAt
    (markerMapNumericTables base) controls selected
      (2 * site) hcontrol hbound hlater
  have hfullFold := caiFuSignedNandUnaryLeafSchedule_numericFold
    g input.property.1 base
      (binaryLRComputedIncidenceMap_dartCount g input.property.1)
      (binaryLRComputedIncidenceMap_isPlanar g input.property)
  have hcontrols :
      markerLeafScheduleControls schedule base
        g.unaries.length = controls :=
    caiFuSignedNandUnaryLeafSchedule_controls
      g input.property.1 base
        (binaryLRComputedIncidenceMap_dartCount
          g input.property.1)
  have hprefix : controls.take index.val =
      markerLeafScheduleControls schedule base index.val := by
    rw [← hcontrols]
    exact markerLeafScheduleControls_take
      schedule base (Nat.le_of_lt index.isLt)
  have hprefixFold :=
    markerLeafScheduleControls_numericFold_correct
      schedule base
      (binaryLRComputedIncidenceMap_isPlanar g input.property)
      index.val
  have hfullRead := congrArg
    (fun tables : List ℕ × List ℕ =>
      tables.1[(markerMapNumericTables base).1.length +
        2 * selected.val]?) hfullFold
  have hprefixRead := congrArg
    (fun tables : List ℕ × List ℕ => tables.1[2 * site]?)
      hprefixFold
  have hresult' :
      (markerMapNumericTables
        (schedule.build g.unaries.length base)).1[
          (markerMapNumericTables base).1.length +
            2 * selected.val]? =
      (markerMapNumericTables
        (schedule.build index.val base)).1[2 * site]? := by
    calc
      _ = (stateAfter markerLeafNumericThreadStep.run
          (markerMapNumericTables base) controls).1[
            (markerMapNumericTables base).1.length +
              2 * selected.val]? := hfullRead.symm
      _ = (stateAfter markerLeafNumericThreadStep.run
          (markerMapNumericTables base)
            (controls.take index.val)).1[2 * site]? := hresult
      _ = (stateAfter markerLeafNumericThreadStep.run
          (markerMapNumericTables base)
            (markerLeafScheduleControls schedule base
              index.val)).1[2 * site]? := by rw [hprefix]
      _ = _ := hprefixRead
  have harith :
      (markerMapNumericTables base).1.length +
        2 * selected.val =
          2 * (2 * g.edges.length + index.val) := by
    rw [hbaseLength, hselectedVal]
    omega
  simpa only [harith] using hresult'

end SymPlGH.Bridge
