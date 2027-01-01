module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerLeftRotationSelected

/-!
# Unselected old left darts in the Boolean CSP marker schedule

A nonlast port in a numbered variable row is never the selected last
port of any variable. Its old rotation entry therefore survives every
marker step. This includes repeated occurrences of the same source
variable in one constraint, since those are distinct numbered ports.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev BooleanCSPMarkerLeftRotationOther.localDegree {R : Type}
    (problem : WeightedInstance R 2) (v : problem.Variable) : ℕ :=
  Fintype.card {port : BooleanOccurrencePort problem //
    port.variable problem = v}
open BooleanCSPMarkerLeftRotationOther

/-- A nonlast occurrence in one variable row cannot be the last
occurrence selected by any variable row. -/
theorem BooleanCSPIncidenceCodeOrder.nonlastOccurrence_ne_lastEdge
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (v w : problem.Variable)
    (port : Fin (localDegree problem v))
    (hnext : port.val + 1 < localDegree problem v)
    (hpositive : 0 < localDegree problem w) :
    numbering.occurrenceIndex
        ((numbering.localIndex v).symm port).1 ≠
      numbering.lastOccurrenceEdge problem w hpositive := by
  intro hedge
  unfold BooleanCSPIncidenceCodeOrder.lastOccurrenceEdge at hedge
  have hports := numbering.occurrenceIndex.injective hedge
  have hvw : v = w := by
    calc
      v = (((numbering.localIndex v).symm port).1).variable problem :=
        (((numbering.localIndex v).symm port).2).symm
      _ = (((numbering.localIndex w).symm
          ⟨localDegree problem w - 1, by
            change localDegree problem w - 1 < localDegree problem w
            omega⟩).1).variable problem :=
        congrArg (fun occurrence : BooleanOccurrencePort problem =>
          occurrence.variable problem) hports
      _ = w := ((numbering.localIndex w).symm
          ⟨localDegree problem w - 1, by
            change localDegree problem w - 1 < localDegree problem w
            omega⟩).2
  subst w
  have hsubtype :
      (numbering.localIndex v).symm port =
        (numbering.localIndex v).symm
          ⟨localDegree problem v - 1, by
            change localDegree problem v - 1 < localDegree problem v
            omega⟩ := Subtype.ext hports
  have hindex := (numbering.localIndex v).symm.injective hsubtype
  have hvalue := congrArg Fin.val hindex
  change port.val = localDegree problem v - 1 at hvalue
  omega

/-- The old physical left dart at a nonlast local port is distinct
from every attached marker control's physical site. -/
theorem BooleanCSPIncidenceCodeOrder.nonlastOccurrence_ne_anchor
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (v w : problem.Variable)
    (port : Fin (localDegree problem v))
    (hnext : port.val + 1 < localDegree problem v)
    (hpositive : 0 < localDegree problem w) :
    2 * (numbering.occurrenceIndex
        ((numbering.localIndex v).symm port).1).val ≠
      numbering.markerAnchorNat problem w hpositive := by
  intro heq
  have hne := numbering.nonlastOccurrence_ne_lastEdge
    problem v w port hnext hpositive
  apply hne
  apply Fin.ext
  change 2 * (numbering.occurrenceIndex
      ((numbering.localIndex v).symm port).1).val =
    2 * (numbering.lastOccurrenceEdge problem w hpositive).val at heq
  omega

/-- No physical marker control selects a nonlast old occurrence dart. -/
theorem BooleanCSPIncidenceCodeOrder.markerControlsAvoid_nonlast
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (v : problem.Variable)
    (port : Fin (localDegree problem v))
    (hnext : port.val + 1 < localDegree problem v) :
    MarkerControlsAvoid
      (rawCodeMarkerControlProgram.run
        (numbering.rawCode problem))
      (2 * (numbering.occurrenceIndex
        ((numbering.localIndex v).symm port).1).val) := by
  intro control hmem
  rw [numbering.markerControlProgram_run] at hmem
  obtain ⟨row, hrow⟩ := List.mem_ofFn.mp hmem
  rw [← hrow]
  by_cases hpositive : 0 < numbering.variableArity problem row
  · right
    simp only [dite_eq_left hpositive]
    exact (numbering.nonlastOccurrence_ne_anchor
      problem v (numbering.variableIndex.symm row)
      port hnext hpositive).symm
  · left
    simp [hpositive]

/-- The complete marker fold leaves the rotation entry of a
nonlast old occurrence unchanged. -/
theorem BooleanCSPIncidenceCodeOrder.markerFold_nonlastOccurrence
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (tables : List ℕ × List ℕ)
    (hlen : tables.1.length =
      2 * Fintype.card (BooleanOccurrencePort problem))
    (v : problem.Variable)
    (port : Fin (localDegree problem v))
    (hnext : port.val + 1 < localDegree problem v) :
    ((stateAfter markerLeafNumericThreadStep.run tables
      (rawCodeMarkerControlProgram.run
        (numbering.rawCode problem))).1)[2 * (numbering.occurrenceIndex
            ((numbering.localIndex v).symm port).1).val]? =
      tables.1[2 * (numbering.occurrenceIndex
        ((numbering.localIndex v).symm port).1).val]? := by
  have hindex : 2 * (numbering.occurrenceIndex
      ((numbering.localIndex v).symm port).1).val < tables.1.length := by
    have hedge := (numbering.occurrenceIndex
      ((numbering.localIndex v).symm port).1).isLt
    omega
  exact markerLeafNumericFold_oldOther tables _ _ hindex
    (numbering.markerControlsAvoid_nonlast problem v port hnext)

/-- The actual planar schedule retains the base cyclic successor at
every nonlast old occurrence dart. -/
theorem BooleanCSPPlanarIncidenceInput.markerSchedule_nonlastOccurrence
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (v : problem.Variable)
    (port : Fin (localDegree problem v))
    (hnext : port.val + 1 < localDegree problem v) :
    let numbering := embedding.numbering
    let base := toMapCode (numbering.rawCode problem)
      (canonicalRotation (numbering.rawCode problem)
        (numbering.leftIncidence problem)
        (numbering.rightIncidence problem))
    let built := (numbering.markerSchedule problem).build
      (Fintype.card problem.Variable) base
    ((markerMapNumericTables built).1)[2 *
      (numbering.occurrenceIndex
        ((numbering.localIndex v).symm port).1).val]? =
    ((markerMapNumericTables base).1)[2 *
      (numbering.occurrenceIndex
        ((numbering.localIndex v).symm port).1).val]? := by
  let numbering := embedding.numbering
  let base := toMapCode (numbering.rawCode problem)
    (canonicalRotation (numbering.rawCode problem)
      (numbering.leftIncidence problem)
      (numbering.rightIncidence problem))
  let built := (numbering.markerSchedule problem).build
    (Fintype.card problem.Variable) base
  have hfold := numbering.markerFold_nonlastOccurrence problem
    (markerMapNumericTables base)
    (by
      simp [markerMapNumericTables, base,
        BooleanCSPIncidenceCodeOrder.rawCode]
      omega)
    v port hnext
  have hcontrols := numbering.markerControlProgram_eq_schedule problem
  rw [hcontrols] at hfold
  have hcorrect := markerLeafScheduleControls_numericFold_correct
    (numbering.markerSchedule problem) base
    embedding.baseMapPlane (Fintype.card problem.Variable)
  rw [hcorrect] at hfold
  exact hfold

end SymPlGH.Bridge
