module

public import SymPlGH.Problem.CSP

/-!
# Incidence semantics for Boolean counting CSP

Each ordered constraint port has its own edge state.  A variable also has
one marker edge, so an isolated variable still contributes its two choices.
The copy tensor at a variable equates every incident port state with its
marker state.  This is the value calculation for the standard bipartite
incidence construction, including repeated variables and nullary factors.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped BigOperators Classical

universe u

variable {R : Type u} [CommSemiring R]

/-- One edge for every literal occurrence port of a Boolean CSP. -/
abbrev BooleanOccurrencePort (problem : WeightedInstance R 2) :=
  Σ constraint : problem.Constraint, Fin (problem.arity constraint)

/-- `BooleanOccurrencePort problem` is finite. -/
instance BooleanOccurrencePort.instFintype
    (problem : WeightedInstance R 2) :
    Fintype (BooleanOccurrencePort problem) := by
  letI : Fintype problem.Constraint := problem.constraintFintype
  unfold BooleanOccurrencePort
  infer_instance

/-- The variable incident with a literal occurrence port. -/
def BooleanOccurrencePort.variable
    (problem : WeightedInstance R 2)
    (port : BooleanOccurrencePort problem) : problem.Variable :=
  problem.variableAt port.1 port.2

/-- The local copy condition at a variable, using its marker state. -/
def booleanCopyFactor
    (problem : WeightedInstance R 2)
    (marker : problem.Variable → Domain 2)
    (edge : BooleanOccurrencePort problem → Domain 2)
    (v : problem.Variable) : R :=
  if ∀ port : BooleanOccurrencePort problem,
      port.variable problem = v →
        edge port = marker v then 1 else 0

/-- Product of the original right-side constraint tensors, with one
independent state at every literal occurrence port. -/
def booleanOccurrenceWeight
    (problem : WeightedInstance R 2)
    (edge : BooleanOccurrencePort problem → Domain 2) : R :=
  ∏ constraint : problem.Constraint,
    problem.signature constraint (fun port => edge ⟨constraint, port⟩)

/-- Sum over marker edges and literal occurrence edges in the bipartite
incidence construction.  The right marker vertices have constant unary
tensor one. -/
noncomputable def booleanIncidencePartition
    (problem : WeightedInstance R 2) : R :=
  ∑ marker : problem.Variable → Domain 2,
    ∑ edge : BooleanOccurrencePort problem → Domain 2,
      (∏ v : problem.Variable,
        booleanCopyFactor problem marker edge v) *
        booleanOccurrenceWeight problem edge

/-- The copy factors are the indicator of equal values on each variable. -/
theorem booleanCopyFactors_eq_indicator
    (problem : WeightedInstance R 2)
    (marker : problem.Variable → Domain 2)
    (edge : BooleanOccurrencePort problem → Domain 2) :
    (∏ v : problem.Variable,
      booleanCopyFactor problem marker edge v) =
        if ∀ port : BooleanOccurrencePort problem,
          edge port = marker (port.variable problem) then 1 else 0 := by
  classical
  by_cases h : ∀ port : BooleanOccurrencePort problem,
      edge port = marker (port.variable problem)
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro v _
    unfold booleanCopyFactor
    rw [ite_eq_left]
    intro port hv
    simpa only [hv] using h port
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨port, hport⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ (port.variable problem))
    unfold booleanCopyFactor
    rw [ite_eq_right]
    intro hlocal
    exact hport (hlocal port rfl)

/-- For a fixed variable assignment the copy vertices permit exactly one
assignment to all literal occurrence edges. -/
theorem booleanIncidence_inner_eq_assignmentWeight
    (problem : WeightedInstance R 2)
    (marker : problem.Variable → Domain 2) :
    (∑ edge : BooleanOccurrencePort problem → Domain 2,
      (∏ v : problem.Variable,
        booleanCopyFactor problem marker edge v) *
        booleanOccurrenceWeight problem edge) =
      problem.assignmentWeight marker := by
  classical
  let selected : BooleanOccurrencePort problem → Domain 2 :=
    fun port => marker (port.variable problem)
  rw [Finset.sum_eq_single selected]
  · rw [booleanCopyFactors_eq_indicator, ite_eq_left]
    · simp only [one_mul]
      rfl
    · intro port
      rfl
  · intro edge _ hne
    rw [booleanCopyFactors_eq_indicator, ite_eq_right]
    · simp
    · intro hall
      apply hne
      funext port
      exact hall port
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ selected))

/-- The marker construction preserves the exact Boolean CSP partition
function even with repeated variables, nullary constraints, empty
constraint lists, and isolated variables. -/
theorem booleanIncidencePartition_eq_partitionFunction
    (problem : WeightedInstance R 2) :
    booleanIncidencePartition problem =
      problem.partitionFunction := by
  classical
  unfold booleanIncidencePartition WeightedInstance.partitionFunction
  apply Finset.sum_congr rfl
  intro marker _
  exact booleanIncidence_inner_eq_assignmentWeight problem marker

end SymPlGH.Problem.CSP
