module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandSiteOrder
public import SymPlGH.Bridge.MarkerLeafNumericOldRotation

/-!
# Selected left-dart rotation in the signed-NAND unary schedule

An attachment site can be a newly inserted unary dart, so an old-base
readout is insufficient. The generic fold lemma below reads a site at
the moment it is selected and uses distinctness of later selections to
show that its final successor is exactly the new unary dart.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Complexity.TM2ThreadedListFold
open PlanarHom.Complexity

/-- Read an attached marker's selected site after an arbitrary numeric
fold. The site may have been created by an earlier step; only its
bound at the selected step is required. -/
theorem markerLeafNumericFold_selectedAt
    (tables : List ℕ × List ℕ)
    (controls : List (Bool × ℕ))
    (hpair : controls.Pairwise
      (fun first second =>
        first.1 = false ∨ second.1 = false ∨ first.2 ≠ second.2))
    (index : Fin controls.length) (site : ℕ)
    (hcontrol : controls.get index = (true, site))
    (hbound : site < tables.1.length + 2 * index.val) :
    (stateAfter markerLeafNumericThreadStep.run
      tables controls).1[site]? =
        some (tables.1.length + 2 * index.val) := by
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
  have hbeforeBound : site < before.1.length := by
    omega
  let selected := markerLeafNumericThreadStep.run
    (before, (true, site))
  have hselected : selected.1[site]? =
      some before.1.length := by
    change (markerLeafNumericStepProgram.run
      ((true, site), before)).1[site]? = _
    exact markerLeafNumericStep_selected before site hbeforeBound
  have hselectedBound : site < selected.1.length := by
    change site < (markerLeafNumericStepProgram.run
      ((true, site), before)).1.length
    rw [markerLeafNumericStep_oldRotationLength]
    omega
  have hlater : MarkerControlsAvoid later site := by
    have h := markerControlsAvoid_drop_succ controls hpair
      index (by rw [hcontrol])
    change MarkerControlsAvoid later
      (controls.get index).2 at h
    rw [hcontrol] at h
    exact h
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
      tables controls).1[site]? =
        (stateAfter markerLeafNumericThreadStep.run
          tables (earlier ++ (true, site) :: later)).1[site]? :=
      congrArg (fun current =>
        (stateAfter markerLeafNumericThreadStep.run
          tables current).1[site]?) hsplit
    _ = some (tables.1.length + 2 * index.val) := by
      rw [stateAfter_append]
      change (stateAfter markerLeafNumericThreadStep.run
        selected later).1[site]? = _
      rw [markerLeafNumericFold_oldOther
        selected later site hselectedBound hlater]
      rw [hselected, hbeforeLength]

/-- In the physical signed-NAND incidence map, every attached site
finally points to exactly the unary near dart inserted after it.
This includes sites that were themselves newly created unary ports. -/
theorem caiFuSignedNandBinarySchedule_selectedSite
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.unaries.length)
    (site : ℕ)
    (hsite : caiFuSignedNandUnaryLeafSite
      input.val input.property.1 index = some site) :
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).1[2 * site]? =
      some (2 * (2 * input.val.edges.length + index.val)) := by
  let g := input.val
  let base := binaryLRComputedIncidenceMap g input.property.1
  let controls : List (Bool × ℕ) :=
    List.ofFn fun current : Fin g.unaries.length =>
      match caiFuSignedNandUnaryLeafSite g input.property.1 current with
      | none => (false, 0)
      | some selected => (true, 2 * selected)
  have hpair : controls.Pairwise
      (fun first second =>
        first.1 = false ∨ second.1 = false ∨
          first.2 ≠ second.2) :=
    caiFuSignedNandUnaryControls_pairwise g input.property.1
  let selected : Fin controls.length :=
    ⟨index.val, by simp [controls, g, index.isLt]⟩
  have hselectedVal : selected.val = index.val := rfl
  have hcontrol : controls.get selected = (true, 2 * site) := by
    simp [controls, selected, g, hsite]
  have hbaseLength :
      (markerMapNumericTables base).1.length =
        4 * g.edges.length := by
    simp [markerMapNumericTables, base]
  have hsiteBound :=
    (caiFuSignedNandUnaryLeafSite_source
      g input.property.1 index site hsite).1
  have hbound : 2 * site <
      (markerMapNumericTables base).1.length +
        2 * selected.val := by
    rw [hbaseLength, hselectedVal]
    omega
  have hfold := caiFuSignedNandUnaryLeafSchedule_numericFold
    g input.property.1 base
      (binaryLRComputedIncidenceMap_dartCount
        g input.property.1)
      (binaryLRComputedIncidenceMap_isPlanar g input.property)
  have hselected := markerLeafNumericFold_selectedAt
    (markerMapNumericTables base) controls hpair selected
      (2 * site) hcontrol hbound
  have hfoldRead := congrArg
    (fun tables : List ℕ × List ℕ => tables.1[2 * site]?) hfold
  have hresult := hfoldRead.symm.trans hselected
  rw [hbaseLength, hselectedVal] at hresult
  have harith :
      4 * g.edges.length + 2 * index.val =
        2 * (2 * g.edges.length + index.val) := by omega
  exact hresult.trans (congrArg some harith)

end SymPlGH.Bridge
