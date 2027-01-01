module

public import SymPlGH.Bridge.MarkerLeafNumericFold

/-!
# Old-dart rotation through a numeric marker fold

An attached leaf changes exactly its selected old rotation entry. A
control list that avoids an old dart preserves that entry; a single
selected occurrence changes it to the dart number of the new marker.
The statements use the literal numeric table fold and cover isolated
steps as well.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.Potts
open SymPlGH.Complexity.TM2ThreadedListFold

/-- An attached marker changes its selected old entry to the new
near-marker dart. -/
theorem markerLeafNumericStep_selected
    (tables : List ℕ × List ℕ) (site : ℕ)
    (hsite : site < tables.1.length) :
    (markerLeafNumericStepProgram.run
      ((true, site), tables)).1[site]? =
        some tables.1.length := by
  rw [markerLeafNumericStepProgram_run]
  simp [pendantNumericTables, List.getElem?_append, hsite]

/-- The new near-marker dart follows the selected old successor. -/
theorem markerLeafNumericStep_newNear
    (tables : List ℕ × List ℕ) (site : ℕ)
    (hsite : site < tables.1.length) :
    (markerLeafNumericStepProgram.run
      ((true, site), tables)).1[tables.1.length]? =
        tables.1[site]? := by
  rw [markerLeafNumericStepProgram_run]
  simp [pendantNumericTables, hsite]

/-- An isolated new near-marker dart is its own rotation successor. -/
theorem markerLeafNumericStep_isolatedNear
    (tables : List ℕ × List ℕ) (site : ℕ) :
    (markerLeafNumericStepProgram.run
      ((false, site), tables)).1[tables.1.length]? =
        some tables.1.length := by
  rw [markerLeafNumericStepProgram_run]
  simp

/-- Every other old rotation entry survives one marker step. -/
theorem markerLeafNumericStep_oldOther
    (tables : List ℕ × List ℕ) (control : Bool × ℕ)
    (index : ℕ) (hindex : index < tables.1.length)
    (havoid : control.1 = false ∨ control.2 ≠ index) :
    (markerLeafNumericStepProgram.run
      (control, tables)).1[index]? = tables.1[index]? := by
  rcases control with ⟨attached, site⟩
  cases attached with
  | false =>
      simp [markerLeafNumericStepProgram_run,
        List.getElem?_append, hindex]
  | true =>
      rcases havoid with hfalse | hne
      · cases hfalse
      · rw [markerLeafNumericStepProgram_run]
        change site ≠ index at hne
        change (tables.1.set site tables.1.length ++
          [tables.1[site]?.getD 0, tables.1.length + 1])[index]? =
            tables.1[index]?
        rw [List.getElem?_append_left (by simpa using hindex)]
        rw [List.getElem?_set_of_lt _ _ hindex]
        simp [hne]

/-- Attaching one marker leaf adds two darts to the rotation table. -/
theorem markerLeafNumericStep_oldRotationLength
    (tables : List ℕ × List ℕ) (control : Bool × ℕ) :
    (markerLeafNumericStepProgram.run
      (control, tables)).1.length = tables.1.length + 2 := by
  rcases control with ⟨attached, site⟩
  cases attached <;>
    simp [markerLeafNumericStepProgram_run, pendantNumericTables]

/-- Every control in the row either adds an isolated edge or selects
an old dart other than `index`. -/
def MarkerControlsAvoid (controls : List (Bool × ℕ))
    (index : ℕ) : Prop :=
  ∀ control ∈ controls,
    control.1 = false ∨ control.2 ≠ index

/-- Pairwise distinct attached sites make every control after an
attached entry avoid its site. -/
theorem markerControlsAvoid_drop_succ
    (controls : List (Bool × ℕ))
    (hpair : controls.Pairwise
      (fun first second =>
        first.1 = false ∨ second.1 = false ∨ first.2 ≠ second.2))
    (selected : Fin controls.length)
    (hselected : (controls.get selected).1 = true) :
    MarkerControlsAvoid
      (controls.drop (selected.val + 1))
      (controls.get selected).2 := by
  intro other hmem
  obtain ⟨index, hindex, hget⟩ :=
    List.mem_iff_getElem.mp hmem
  have hfull : selected.val + 1 + index < controls.length := by
    simp only [List.length_drop] at hindex
    omega
  have hother : controls[selected.val + 1 + index] = other := by
    simpa only [List.getElem_drop] using hget
  have hrel := (List.pairwise_iff_getElem.mp hpair)
    selected.val (selected.val + 1 + index)
    selected.isLt hfull (by omega)
  rw [hother] at hrel
  rcases hrel with hfirst | hsecond | hne
  · change controls[selected.val].1 = true at hselected
    rw [hselected] at hfirst
    cases hfirst
  · exact Or.inl hsecond
  · exact Or.inr hne.symm

/-- Pairwise distinct attached sites also make every preceding
control avoid an attached entry's site. -/
theorem markerControlsAvoid_take
    (controls : List (Bool × ℕ))
    (hpair : controls.Pairwise
      (fun first second =>
        first.1 = false ∨ second.1 = false ∨ first.2 ≠ second.2))
    (selected : Fin controls.length)
    (hselected : (controls.get selected).1 = true) :
    MarkerControlsAvoid
      (controls.take selected.val)
      (controls.get selected).2 := by
  intro other hmem
  obtain ⟨index, hindex, hget⟩ :=
    List.mem_iff_getElem.mp hmem
  have hbefore : index < selected.val := by
    simpa only [List.length_take, Nat.min_eq_left selected.isLt.le] using hindex
  have hfull : index < controls.length := by omega
  have hother : controls[index] = other := by
    simpa only [List.getElem_take] using hget
  have hrel := (List.pairwise_iff_getElem.mp hpair)
    index selected.val hfull selected.isLt hbefore
  rw [hother] at hrel
  rcases hrel with hfirst | hsecond | hne
  · exact Or.inl hfirst
  · change controls[selected.val].1 = true at hselected
    rw [hselected] at hsecond
    cases hsecond
  · exact Or.inr hne

/-- A marker fold preserves an old rotation entry when every attached
control avoids that dart. -/
theorem markerLeafNumericFold_oldOther
    (tables : List ℕ × List ℕ)
    (controls : List (Bool × ℕ)) (index : ℕ)
    (hindex : index < tables.1.length)
    (havoid : MarkerControlsAvoid controls index) :
    (stateAfter markerLeafNumericThreadStep.run
      tables controls).1[index]? = tables.1[index]? := by
  induction controls generalizing tables with
  | nil => rfl
  | cons control rest ih =>
      let next := markerLeafNumericThreadStep.run (tables, control)
      have hfirst : next.1[index]? = tables.1[index]? := by
        change (markerLeafNumericStepProgram.run
          (control, tables)).1[index]? = _
        exact markerLeafNumericStep_oldOther tables control index
          hindex (havoid control (by simp))
      have hnext : index < next.1.length := by
        change index < (markerLeafNumericStepProgram.run
          (control, tables)).1.length
        rw [markerLeafNumericStep_oldRotationLength]
        omega
      have hrest : MarkerControlsAvoid rest index := by
        intro other hmem
        exact havoid other (by simp [hmem])
      change (stateAfter markerLeafNumericThreadStep.run
        next rest).1[index]? = _
      exact (ih next hnext hrest).trans hfirst

/-- Each control appends two rotation entries, independently of its
attachment choice. -/
theorem markerLeafNumericFold_oldRotationLength
    (tables : List ℕ × List ℕ)
    (controls : List (Bool × ℕ)) :
    (stateAfter markerLeafNumericThreadStep.run
      tables controls).1.length =
        tables.1.length + 2 * controls.length := by
  induction controls generalizing tables with
  | nil => rfl
  | cons control rest ih =>
      change (stateAfter markerLeafNumericThreadStep.run
        (markerLeafNumericThreadStep.run (tables, control)) rest).1.length = _
      rw [ih]
      change (markerLeafNumericStepProgram.run
        (control, tables)).1.length + 2 * rest.length = _
      rw [markerLeafNumericStep_oldRotationLength]
      simp
      omega

/-- If one control attaches at an old site and all later controls
avoid it, the final old rotation entry points at precisely the new
marker dart created at that control. Earlier controls may also have
selected that site: the displayed attachment overwrites their value. -/
theorem markerLeafNumericFold_selectedLast
    (tables : List ℕ × List ℕ)
    (earlier later : List (Bool × ℕ))
    (site : ℕ) (hsite : site < tables.1.length)
    (hlater : MarkerControlsAvoid later site) :
    (stateAfter markerLeafNumericThreadStep.run
      tables (earlier ++ (true, site) :: later)).1[site]? =
        some (tables.1.length + 2 * earlier.length) := by
  let before := stateAfter markerLeafNumericThreadStep.run
    tables earlier
  have hbefore : site < before.1.length := by
    rw [show before.1.length = tables.1.length + 2 * earlier.length from
      markerLeafNumericFold_oldRotationLength tables earlier]
    omega
  let selected := markerLeafNumericThreadStep.run
    (before, (true, site))
  have hselected : selected.1[site]? = some before.1.length := by
    change (markerLeafNumericStepProgram.run
      ((true, site), before)).1[site]? = _
    exact markerLeafNumericStep_selected before site hbefore
  have hselectedBound : site < selected.1.length := by
    change site < (markerLeafNumericStepProgram.run
      ((true, site), before)).1.length
    rw [markerLeafNumericStep_oldRotationLength]
    omega
  rw [stateAfter_append]
  change (stateAfter markerLeafNumericThreadStep.run
    selected later).1[site]? = _
  rw [markerLeafNumericFold_oldOther selected later site
    hselectedBound hlater]
  rw [hselected]
  exact congrArg some
    (markerLeafNumericFold_oldRotationLength tables earlier)

/-- A new attached near-marker dart inherits the old selected
successor, provided preceding controls leave the selected old entry
alone and later controls leave this fresh dart alone. -/
theorem markerLeafNumericFold_newNear_attached
    (tables : List ℕ × List ℕ)
    (earlier later : List (Bool × ℕ))
    (site : ℕ) (hsite : site < tables.1.length)
    (hearlier : MarkerControlsAvoid earlier site)
    (hlater : MarkerControlsAvoid later
      (tables.1.length + 2 * earlier.length)) :
    ((stateAfter markerLeafNumericThreadStep.run
      tables (earlier ++ (true, site) :: later)).1)[tables.1.length +
        2 * earlier.length]? =
      tables.1[site]? := by
  let before := stateAfter markerLeafNumericThreadStep.run
    tables earlier
  have hbeforeLen : before.1.length =
      tables.1.length + 2 * earlier.length :=
    markerLeafNumericFold_oldRotationLength tables earlier
  have hbeforeSite : site < before.1.length := by omega
  have hbeforeValue : before.1[site]? = tables.1[site]? :=
    markerLeafNumericFold_oldOther tables earlier site
      hsite hearlier
  let selected := markerLeafNumericThreadStep.run
    (before, (true, site))
  have hnew : selected.1[before.1.length]? = before.1[site]? := by
    change (markerLeafNumericStepProgram.run
      ((true, site), before)).1[before.1.length]? = _
    exact markerLeafNumericStep_newNear before site hbeforeSite
  have hnewBound : before.1.length < selected.1.length := by
    change before.1.length < (markerLeafNumericStepProgram.run
      ((true, site), before)).1.length
    rw [markerLeafNumericStep_oldRotationLength]
    omega
  rw [stateAfter_append]
  change (stateAfter markerLeafNumericThreadStep.run
    selected later).1[tables.1.length + 2 * earlier.length]? = _
  rw [← hbeforeLen]
  rw [markerLeafNumericFold_oldOther selected later
    before.1.length hnewBound (by simpa [hbeforeLen] using hlater)]
  exact hnew.trans hbeforeValue

/-- An isolated new near-marker dart is a singleton in the final
rotation when later controls leave that fresh dart alone. -/
theorem markerLeafNumericFold_newNear_isolated
    (tables : List ℕ × List ℕ)
    (earlier later : List (Bool × ℕ))
    (site : ℕ)
    (hlater : MarkerControlsAvoid later
      (tables.1.length + 2 * earlier.length)) :
    ((stateAfter markerLeafNumericThreadStep.run
      tables (earlier ++ (false, site) :: later)).1)[tables.1.length +
        2 * earlier.length]? =
      some (tables.1.length + 2 * earlier.length) := by
  let before := stateAfter markerLeafNumericThreadStep.run
    tables earlier
  have hbeforeLen : before.1.length =
      tables.1.length + 2 * earlier.length :=
    markerLeafNumericFold_oldRotationLength tables earlier
  let selected := markerLeafNumericThreadStep.run
    (before, (false, site))
  have hnew : selected.1[before.1.length]? =
      some before.1.length := by
    change (markerLeafNumericStepProgram.run
      ((false, site), before)).1[before.1.length]? = _
    exact markerLeafNumericStep_isolatedNear before site
  have hnewBound : before.1.length < selected.1.length := by
    change before.1.length < (markerLeafNumericStepProgram.run
      ((false, site), before)).1.length
    rw [markerLeafNumericStep_oldRotationLength]
    omega
  rw [stateAfter_append]
  change (stateAfter markerLeafNumericThreadStep.run
    selected later).1[tables.1.length + 2 * earlier.length]? = _
  rw [← hbeforeLen]
  rw [markerLeafNumericFold_oldOther selected later
    before.1.length hnewBound (by simpa [hbeforeLen] using hlater)]
  exact hnew

end SymPlGH.Bridge
