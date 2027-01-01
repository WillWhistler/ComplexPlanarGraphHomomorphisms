module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerSchedule

/-!
# Distinct physical anchors of Boolean CSP marker leaves

Each positive-degree variable chooses its own last literal
occurrence, on the left dart of that edge. Different variables
therefore select different old darts; every selected anchor is even.
The facts apply at any marker-schedule prefix because old darts keep
their physical numbers.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP

variable {R : Type} [CommSemiring R]
variable (problem : WeightedInstance R 2)
variable (numbering : BooleanCSPIncidenceCodeOrder problem)

abbrev BooleanCSPMarkerAnchorDistinct.degree (v : problem.Variable) : ℕ :=
  Fintype.card {port : BooleanOccurrencePort problem //
    port.variable problem = v}
open BooleanCSPMarkerAnchorDistinct

omit [CommSemiring R] in
/-- The last ordered port is an occurrence of the named variable. -/
theorem BooleanCSPIncidenceCodeOrder.lastOccurrenceEdge_variable
    (v : problem.Variable) (hpositive : 0 < degree problem v) :
    (numbering.occurrenceIndex.symm
      (numbering.lastOccurrenceEdge problem v hpositive)).variable
        problem = v := by
  unfold BooleanCSPIncidenceCodeOrder.lastOccurrenceEdge
  rw [Equiv.symm_apply_apply]
  exact (fun p : {port : BooleanOccurrencePort problem //
    port.variable problem = v} => p.2) _

/-- Different positive-degree variable rows use different original
occurrence edges. -/
theorem BooleanCSPIncidenceCodeOrder.lastOccurrenceEdge_ne
    (first second : problem.Variable)
    (hfirst : 0 < degree problem first)
    (hsecond : 0 < degree problem second)
    (hne : first ≠ second) :
    numbering.lastOccurrenceEdge problem first hfirst ≠
      numbering.lastOccurrenceEdge problem second hsecond := by
  intro hedges
  have hvariables := congrArg
    (fun edge : Fin (Fintype.card (BooleanOccurrencePort problem)) =>
      (numbering.occurrenceIndex.symm edge).variable problem) hedges
  rw [numbering.lastOccurrenceEdge_variable problem first hfirst,
    numbering.lastOccurrenceEdge_variable problem second hsecond] at hvariables
  exact hne hvariables

/-- The physical left-dart anchors of different variables cannot
coincide, including after any earlier marker edges were appended. -/
theorem BooleanCSPIncidenceCodeOrder.markerAnchorNat_ne
    (first second : problem.Variable)
    (hfirst : 0 < degree problem first)
    (hsecond : 0 < degree problem second)
    (hne : first ≠ second) :
    numbering.markerAnchorNat problem first hfirst ≠
      numbering.markerAnchorNat problem second hsecond := by
  intro hanchors
  apply numbering.lastOccurrenceEdge_ne problem first second
    hfirst hsecond hne
  apply Fin.ext
  change 2 * (numbering.lastOccurrenceEdge problem first hfirst).val =
    2 * (numbering.lastOccurrenceEdge problem second hsecond).val at hanchors
  omega

end SymPlGH.Bridge
