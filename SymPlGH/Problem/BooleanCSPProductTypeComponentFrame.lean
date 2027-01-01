module

public import SymPlGH.Problem.BooleanCSPProductTypeSemantics

/-!
# Weighted parity components for product-type Boolean CSPs

For a consistent system of binary equality and disequality constraints,
each connected component has one free Boolean choice. A solution frame
packages the exact correspondence between component choices and
consistent assignments. The weighted partition function then becomes
one two-point sum per component.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped BigOperators Classical

variable {K : Type*} [CommSemiring K]
    (problem : WeightedInstance K 2)
    (data : ProductTypeFactorization problem)

/-- Flip a Boolean colour when the variable's parity potential is odd. -/
def parityFlipColour (odd : Bool) (colour : Fin 2) : Fin 2 :=
  if odd then (if colour = 0 then 1 else 0) else colour

/-- An explicit description of every solution by one bit per
component and a parity potential at each variable. It can be
constructed from a consistent graph of binary parity factors. -/
structure ProductTypeSolutionFrame where
  Component : Type
  [componentFintype : Fintype Component]
  [componentDecidableEq : DecidableEq Component]
  componentOf : problem.Variable → Component
  potential : problem.Variable → Bool
  solutions : (Component → Fin 2) ≃
    {assignment : problem.Variable → Fin 2 //
      data.Consistent problem assignment}
  solutions_apply : ∀ (choice : Component → Fin 2)
      (vertex : problem.Variable),
    (solutions choice).val vertex =
      parityFlipColour (potential vertex) (choice (componentOf vertex))

attribute [instance] ProductTypeSolutionFrame.componentFintype
  ProductTypeSolutionFrame.componentDecidableEq

/-- The product of unary weights in one parity component after its
free Boolean choice has been fixed. -/
def ProductTypeSolutionFrame.componentWeight
    (frame : ProductTypeSolutionFrame problem data)
    (component : frame.Component) (colour : Fin 2) : K :=
  ∏ vertex : problem.Variable,
    if frame.componentOf vertex = component then
      data.variableWeight problem vertex
        (parityFlipColour (frame.potential vertex) colour)
    else 1

/-- The full unary weight of one consistent assignment separates
across parity components. -/
theorem ProductTypeSolutionFrame.choiceWeight_eq
    (frame : ProductTypeSolutionFrame problem data)
    (choice : frame.Component → Fin 2) :
    (∏ vertex : problem.Variable,
      data.variableWeight problem vertex
        ((frame.solutions choice).val vertex)) =
      ∏ component : frame.Component,
        frame.componentWeight problem data component (choice component) := by
  classical
  simp_rw [frame.solutions_apply]
  unfold ProductTypeSolutionFrame.componentWeight
  conv_rhs => rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro vertex _
  simp

/-- With a supplied complete parity-component frame, the partition
function is a product of two weighted choices per component. This
includes isolated source variables and zero-arity constraints. -/
theorem ProductTypeSolutionFrame.partitionFunction_eq
    (frame : ProductTypeSolutionFrame problem data) :
    problem.partitionFunction =
      (∏ constraint : problem.Constraint, data.scalar constraint) *
        ∏ component : frame.Component,
          (frame.componentWeight problem data component 0 +
            frame.componentWeight problem data component 1) := by
  classical
  rw [data.partitionFunction_eq problem]
  congr 1
  calc
    (∑ assignment ∈ Finset.univ.filter (data.Consistent problem),
      ∏ vertex : problem.Variable,
        data.variableWeight problem vertex (assignment vertex)) =
        ∑ assignment : {assignment : problem.Variable → Fin 2 //
          data.Consistent problem assignment},
          ∏ vertex : problem.Variable,
            data.variableWeight problem vertex (assignment.val vertex) := by
          rw [← Finset.sum_subtype_eq_sum_filter]
          simp
    _ = ∑ choice : frame.Component → Fin 2,
          ∏ component : frame.Component,
            frame.componentWeight problem data component (choice component) := by
        apply Fintype.sum_equiv frame.solutions.symm
        intro assignment
        simpa only [Equiv.apply_symm_apply] using
          (frame.choiceWeight_eq problem data
            (frame.solutions.symm assignment))
    _ = ∏ component : frame.Component,
          (frame.componentWeight problem data component 0 +
            frame.componentWeight problem data component 1) := by
        calc
          (∑ choice : frame.Component → Fin 2,
            ∏ component : frame.Component,
              frame.componentWeight problem data component (choice component)) =
              ∏ component : frame.Component,
                ∑ colour : Fin 2,
                  frame.componentWeight problem data component colour := by
                rw [Fintype.prod_sum]
          _ = _ := by simp only [Fin.sum_univ_two]

/-- An inconsistent binary parity system has zero partition value,
independently of its unary factors. -/
theorem ProductTypeFactorization.partitionFunction_eq_zero_of_inconsistent
    (h : ∀ assignment : problem.Variable → Fin 2,
      ¬ data.Consistent problem assignment) :
    problem.partitionFunction = 0 := by
  classical
  simp [data.partitionFunction_eq problem, h]

end SymPlGH.Problem.CSP
