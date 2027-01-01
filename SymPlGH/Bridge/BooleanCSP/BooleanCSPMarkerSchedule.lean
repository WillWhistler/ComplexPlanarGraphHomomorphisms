module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIncidenceBaseCode
public import SymPlGH.Source.Map.MapMarkerLeafAttachment

/-!
# Marker-leaf surgery schedule for a numbered Boolean CSP incidence map

The direct target appends one marker port after each variable's occurrence
ports. A positive-degree variable therefore receives its leaf after the
last old occurrence dart. An isolated variable receives a separate
one-edge component. The schedule records these anchors in the physical
`2 * edge + side` dart numbering.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Source

variable {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)

abbrev occurrenceCount (v : problem.Variable) : ℕ :=
  Fintype.card {port : BooleanOccurrencePort problem //
    port.variable problem = v}

/-- The edge of the last occurrence port in one positive-degree
variable's supplied cyclic order. -/
noncomputable def BooleanCSPIncidenceCodeOrder.lastOccurrenceEdge
    (v : problem.Variable) (hpositive : 0 < occurrenceCount problem v) :
    Fin (Fintype.card (BooleanOccurrencePort problem)) :=
  numbering.occurrenceIndex
    ((numbering.localIndex v).symm
      ⟨occurrenceCount problem v - 1, by
        change occurrenceCount problem v - 1 < occurrenceCount problem v
        omega⟩).1

/-- The physical left dart of that last old occurrence. -/
noncomputable def BooleanCSPIncidenceCodeOrder.markerAnchorNat
    (v : problem.Variable) (hpositive : 0 < occurrenceCount problem v) : ℕ :=
  2 * (numbering.lastOccurrenceEdge problem v hpositive).val

omit [CommSemiring R] in
/-- The marker anchor of a variable of positive degree is a dart of the base code: it is less than
    twice the edge count. -/
theorem BooleanCSPIncidenceCodeOrder.markerAnchorNat_lt_base
    (v : problem.Variable) (hpositive : 0 < occurrenceCount problem v) :
    numbering.markerAnchorNat problem v hpositive <
      (numbering.rawCode problem).edgeCount * 2 := by
  change 2 * (numbering.lastOccurrenceEdge problem v hpositive).val <
    Fintype.card (BooleanOccurrencePort problem) * 2
  have h := (numbering.lastOccurrenceEdge problem v hpositive).isLt
  omega

noncomputable def markerBaseMap : MapCode :=
  toMapCode (numbering.rawCode problem)
    (canonicalRotation (numbering.rawCode problem)
      (numbering.leftIncidence problem)
      (numbering.rightIncidence problem))

/-- At each numbered variable, attach the new marker after its final
old occurrence dart, or create an isolated marker edge. The arbitrary
map argument is bounds-checked so this remains a total schedule. -/
noncomputable def BooleanCSPIncidenceCodeOrder.markerSchedule :
    MapCode.MarkerLeafSchedule :=
  fun index map =>
    if hv : index < Fintype.card problem.Variable then
      let v := numbering.variableIndex.symm ⟨index, hv⟩
      if hpositive : 0 < occurrenceCount problem v then
        let anchor := numbering.markerAnchorNat problem v hpositive
        if hbound : anchor < map.dartCount then
          some ⟨anchor, hbound⟩
        else none
      else none
    else none

omit [CommSemiring R] in
/-- Every anchor chosen for a real positive-degree variable fits in
the map after any number of earlier marker insertions. -/
theorem BooleanCSPIncidenceCodeOrder.markerSchedule_positive
    (index : Fin (Fintype.card problem.Variable))
    (hpositive : 0 < occurrenceCount problem
      (numbering.variableIndex.symm index)) :
    numbering.markerSchedule problem index.val
        ((numbering.markerSchedule problem).build index.val
          (markerBaseMap problem numbering)) =
      some ⟨numbering.markerAnchorNat problem
          (numbering.variableIndex.symm index) hpositive, by
        have hbase := numbering.markerAnchorNat_lt_base problem
          (numbering.variableIndex.symm index) hpositive
        have hcount :=
          (numbering.markerSchedule problem).build_dartCount
            index.val (markerBaseMap problem numbering)
        change ((numbering.markerSchedule problem).build index.val
          (markerBaseMap problem numbering)).dartCount =
            (numbering.rawCode problem).edgeCount * 2 +
              2 * index.val at hcount
        omega⟩ := by
  have hbound : numbering.markerAnchorNat problem
      (numbering.variableIndex.symm index) hpositive <
      ((numbering.markerSchedule problem).build index.val
        (markerBaseMap problem numbering)).dartCount := by
    have hbase := numbering.markerAnchorNat_lt_base problem
      (numbering.variableIndex.symm index) hpositive
    have hcount :=
      (numbering.markerSchedule problem).build_dartCount
        index.val (markerBaseMap problem numbering)
    change ((numbering.markerSchedule problem).build index.val
      (markerBaseMap problem numbering)).dartCount =
        (numbering.rawCode problem).edgeCount * 2 +
          2 * index.val at hcount
    omega
  simp [BooleanCSPIncidenceCodeOrder.markerSchedule,
    index.isLt, hpositive, hbound]

omit [CommSemiring R] in
/-- The scheduled step for an isolated variable adds a disjoint marker
edge, with no fictitious old dart anchor. -/
theorem BooleanCSPIncidenceCodeOrder.markerSchedule_isolated
    (index : Fin (Fintype.card problem.Variable))
    (hzero : occurrenceCount problem
      (numbering.variableIndex.symm index) = 0)
    (map : MapCode) :
    numbering.markerSchedule problem index.val map = none := by
  simp [BooleanCSPIncidenceCodeOrder.markerSchedule,
    index.isLt, hzero]

end SymPlGH.Bridge
