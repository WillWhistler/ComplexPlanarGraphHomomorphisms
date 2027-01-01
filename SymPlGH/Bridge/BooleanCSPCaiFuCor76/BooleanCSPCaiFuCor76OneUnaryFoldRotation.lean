module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryRightRotation
public import SymPlGH.Bridge.MarkerLeafNumericOldRotation

/-!
# Left-dart numeric fold for repeated unary sites

When several leaves attach at one old dart, each new near dart inherits
the successor of that site immediately before its insertion. Later
old-site controls cannot change an already appended near dart. The
following lemma removes the distinct-site premise from the generic
single-leaf readout.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.TM2ThreadedListFold

/-- One attached-marker control for each requested old incidence
edge, in source site-list order. Repetition is permitted. -/
def caiFuRepeatedSiteControls {edgeCount : ℕ}
    (sites : List (Fin edgeCount)) : List (Bool × ℕ) :=
  sites.map fun edge => (true, 2 * edge.val)

/-- The repeated site controls list, for each site, the pair `(true, 2 * site)`. -/
theorem caiFuRepeatedSiteControls_eq_ofFn {edgeCount : ℕ}
    (sites : List (Fin edgeCount)) :
    caiFuRepeatedSiteControls sites =
      List.ofFn fun index : Fin sites.length =>
        (true, 2 * sites[index.val].val) := by
  apply List.ext_getElem
  · simp [caiFuRepeatedSiteControls]
  · intro index hleft hright
    simp [caiFuRepeatedSiteControls]

/-- The near dart made at the selected step inherits the site's
current successor. Earlier steps may have attached at that same site;
only later steps must avoid the fresh near dart. -/
theorem markerLeafNumericFold_newNear_current
    (tables : List ℕ × List ℕ)
    (earlier later : List (Bool × ℕ))
    (site : ℕ) (hsite : site < tables.1.length)
    (hlater : MarkerControlsAvoid later
      (tables.1.length + 2 * earlier.length)) :
    ((stateAfter markerLeafNumericThreadStep.run
      tables (earlier ++ (true, site) :: later)).1)[
        tables.1.length + 2 * earlier.length]? =
      (stateAfter markerLeafNumericThreadStep.run
        tables earlier).1[site]? := by
  let before := stateAfter markerLeafNumericThreadStep.run
    tables earlier
  have hbeforeLen : before.1.length =
      tables.1.length + 2 * earlier.length :=
    markerLeafNumericFold_oldRotationLength tables earlier
  have hbeforeSite : site < before.1.length := by omega
  let selected := markerLeafNumericThreadStep.run
    (before, (true, site))
  have hnew : selected.1[before.1.length]? =
      before.1[site]? := by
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
    selected later).1[
      tables.1.length + 2 * earlier.length]? = _
  rw [← hbeforeLen]
  rw [markerLeafNumericFold_oldOther selected later
    before.1.length hnewBound
      (by simpa [hbeforeLen] using hlater)]
  exact hnew

private theorem caiFuRepeatedControls_avoid_old
    {edgeCount : ℕ}
    (sites : List (Fin edgeCount))
    (edge : Fin edgeCount)
    (habsent : edge ∉ sites) :
    MarkerControlsAvoid
      (caiFuRepeatedSiteControls sites) (2 * edge.val) := by
  intro control hcontrol
  obtain ⟨site, hsite, rfl⟩ :=
    List.mem_map.mp hcontrol
  right
  have hne : site ≠ edge := by
    intro heq
    exact habsent (heq ▸ hsite)
  have hval : site.val ≠ edge.val :=
    fun heq => hne (Fin.ext heq)
  omega

private theorem caiFuRepeatedControls_avoid_fresh
    {edgeCount : ℕ}
    (sites : List (Fin edgeCount))
    (prefixLength : ℕ) :
    MarkerControlsAvoid
      (caiFuRepeatedSiteControls sites)
      (2 * edgeCount + 2 * prefixLength) := by
  intro control hcontrol
  obtain ⟨site, _, rfl⟩ :=
    List.mem_map.mp hcontrol
  right
  have hbound := site.isLt
  omega

/-- If a source dart is absent from the site list, every marker step
leaves its old rotation successor unchanged. -/
theorem caiFuRepeatedFold_old_absent
    {edgeCount : ℕ}
    (tables : List ℕ × List ℕ)
    (hbase : tables.1.length = 2 * edgeCount)
    (sites : List (Fin edgeCount))
    (edge : Fin edgeCount)
    (habsent : edge ∉ sites) :
    (stateAfter markerLeafNumericThreadStep.run
      tables (caiFuRepeatedSiteControls sites)).1[
        2 * edge.val]? = tables.1[2 * edge.val]? := by
  apply markerLeafNumericFold_oldOther
    tables (caiFuRepeatedSiteControls sites)
      (2 * edge.val)
  · rw [hbase]
    omega
  · exact caiFuRepeatedControls_avoid_old
      sites edge habsent

/-- When `edge` occurs last after `earlier`, its old dart points to
the leaf created at that last occurrence. -/
theorem caiFuRepeatedFold_old_last
    {edgeCount : ℕ}
    (tables : List ℕ × List ℕ)
    (hbase : tables.1.length = 2 * edgeCount)
    (earlier later : List (Fin edgeCount))
    (edge : Fin edgeCount)
    (hlater : edge ∉ later) :
    (stateAfter markerLeafNumericThreadStep.run
      tables (caiFuRepeatedSiteControls
        (earlier ++ edge :: later))).1[2 * edge.val]? =
      some (2 * (edgeCount + earlier.length)) := by
  simp only [caiFuRepeatedSiteControls,
    List.map_append, List.map_cons]
  have h := markerLeafNumericFold_selectedLast
    tables
    (earlier.map fun site => (true, 2 * site.val))
    (later.map fun site => (true, 2 * site.val))
    (2 * edge.val)
    (by rw [hbase]; omega)
    (caiFuRepeatedControls_avoid_old later edge hlater)
  simpa only [List.length_map, hbase, Nat.mul_add,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    using h

/-- The near dart created after `earlier` inherits the site's
successor after exactly those earlier attachments. This holds even
when the same site already occurred. -/
theorem caiFuRepeatedFold_new_current
    {edgeCount : ℕ}
    (tables : List ℕ × List ℕ)
    (hbase : tables.1.length = 2 * edgeCount)
    (earlier later : List (Fin edgeCount))
    (edge : Fin edgeCount) :
    (stateAfter markerLeafNumericThreadStep.run
      tables (caiFuRepeatedSiteControls
        (earlier ++ edge :: later))).1[
          2 * (edgeCount + earlier.length)]? =
      (stateAfter markerLeafNumericThreadStep.run
        tables (caiFuRepeatedSiteControls earlier)).1[
          2 * edge.val]? := by
  simp only [caiFuRepeatedSiteControls,
    List.map_append, List.map_cons]
  have h := markerLeafNumericFold_newNear_current
    tables
    (earlier.map fun site => (true, 2 * site.val))
    (later.map fun site => (true, 2 * site.val))
    (2 * edge.val)
    (by rw [hbase]; omega)
    (by
      simpa only [caiFuRepeatedSiteControls,
        List.length_map, hbase,
        Nat.mul_add, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using
          (caiFuRepeatedControls_avoid_fresh
            later earlier.length))
  simpa only [List.length_map, hbase,
    Nat.mul_add, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm] using h

/-- The earliest leaf at a site points to that old dart's original
successor. -/
theorem caiFuRepeatedFold_new_first
    {edgeCount : ℕ}
    (tables : List ℕ × List ℕ)
    (hbase : tables.1.length = 2 * edgeCount)
    (earlier later : List (Fin edgeCount))
    (edge : Fin edgeCount)
    (hfirst : edge ∉ earlier) :
    (stateAfter markerLeafNumericThreadStep.run
      tables (caiFuRepeatedSiteControls
        (earlier ++ edge :: later))).1[
          2 * (edgeCount + earlier.length)]? =
      tables.1[2 * edge.val]? := by
  rw [caiFuRepeatedFold_new_current
    tables hbase earlier later edge]
  exact caiFuRepeatedFold_old_absent
    tables hbase earlier edge hfirst

/-- A later leaf at a repeated site points to the leaf inserted at
the previous occurrence of that same old site. -/
theorem caiFuRepeatedFold_new_previous
    {edgeCount : ℕ}
    (tables : List ℕ × List ℕ)
    (hbase : tables.1.length = 2 * edgeCount)
    (before between later : List (Fin edgeCount))
    (edge : Fin edgeCount)
    (hbetween : edge ∉ between) :
    (stateAfter markerLeafNumericThreadStep.run
      tables (caiFuRepeatedSiteControls
        ((before ++ edge :: between) ++ edge :: later))).1[
          2 * (edgeCount + (before ++ edge :: between).length)]? =
      some (2 * (edgeCount + before.length)) := by
  rw [caiFuRepeatedFold_new_current
    tables hbase (before ++ edge :: between) later edge]
  exact caiFuRepeatedFold_old_last
    tables hbase before between edge hbetween

end SymPlGH.Bridge
