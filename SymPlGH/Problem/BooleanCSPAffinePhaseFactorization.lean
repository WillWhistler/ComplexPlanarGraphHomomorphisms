module

public import SymPlGH.Core.Boolean.BooleanModFourQuadraticAssembly
public import SymPlGH.Core.Boolean.BooleanModFourOrthogonalSum
public import SymPlGH.Problem.CSP

/-!
# Global quadratic phase of a Boolean CSP

Each local mod-four quadratic phase is pulled back along its ordered
constraint scope. Their sum is a quadratic phase on the full variable
space, even when a scope repeats a variable. Its fourth-root character
equals the product of the local phases.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Core
open LinearMap (BilinForm)
open scoped Classical BigOperators

variable {K : Type*} [CommRing K]

/-- Restrict a global Boolean vector to the ordered ports of one
constraint. A repeated variable simply appears at several ports. -/
noncomputable def WeightedInstance.localBitLinearMap
    (problem : WeightedInstance K 2) (c : problem.Constraint) :
    (problem.Variable → ZMod 2) →ₗ[ZMod 2]
      (Fin (problem.arity c) → ZMod 2) where
  toFun bits port := bits (problem.variableAt c port)
  map_add' left right := by funext port; rfl
  map_smul' scalar bits := by funext port; rfl

/-- Pull back every local phase and add it on the global Boolean
variable space. -/
noncomputable def WeightedInstance.globalAffinePhase
    (problem : WeightedInstance K 2)
    (C : (c : problem.Constraint) →
      BilinForm (ZMod 2) (Fin (problem.arity c) → ZMod 2))
    (Q : (c : problem.Constraint) → BooleanModFourQuadratic (C c)) :
    BooleanModFourQuadratic
      (∑ c : problem.Constraint,
        BooleanModFourQuadratic.pullbackPolar (C c)
          (problem.localBitLinearMap c)) := by
  classical
  exact BooleanModFourQuadratic.finsetSum Finset.univ
    (fun c => BooleanModFourQuadratic.pullbackPolar (C c)
      (problem.localBitLinearMap c))
    (fun c => (Q c).pullback (problem.localBitLinearMap c))

omit [CommRing K] in
/-- The global affine phase at an assignment is the sum over constraints of each local quadratic at
    the assignment's restriction to that constraint. -/
@[simp] theorem WeightedInstance.globalAffinePhase_apply
    (problem : WeightedInstance K 2)
    (C : (c : problem.Constraint) →
      BilinForm (ZMod 2) (Fin (problem.arity c) → ZMod 2))
    (Q : (c : problem.Constraint) → BooleanModFourQuadratic (C c))
    (bits : problem.Variable → ZMod 2) :
    problem.globalAffinePhase C Q bits =
      ∑ c : problem.Constraint,
        Q c (fun port => bits (problem.variableAt c port)) := by
  simp [WeightedInstance.globalAffinePhase,
    WeightedInstance.localBitLinearMap]

/-- The full assignment weight is the product of local scalars times
the global quadratic phase. -/
theorem WeightedInstance.assignmentWeight_affinePhase
    (problem : WeightedInstance K 2)
    (ι : K) (hι : ι ^ 2 = -1)
    (scalar : problem.Constraint → K)
    (C : (c : problem.Constraint) →
      BilinForm (ZMod 2) (Fin (problem.arity c) → ZMod 2))
    (Q : (c : problem.Constraint) → BooleanModFourQuadratic (C c))
    (hlocal : ∀ c (assignment : problem.Variable → Fin 2),
      problem.signature c (problem.localAssignment assignment c) =
        scalar c * fourthPhase ι
          (Q c (fun port =>
            if assignment (problem.variableAt c port) = 1 then 1 else 0)))
    (assignment : problem.Variable → Fin 2) :
    problem.assignmentWeight assignment =
      (∏ c : problem.Constraint, scalar c) *
        fourthPhase ι
          (problem.globalAffinePhase C Q
            (fun v => if assignment v = 1 then 1 else 0)) := by
  simp only [WeightedInstance.assignmentWeight, hlocal]
  rw [Finset.prod_mul_distrib]
  rw [WeightedInstance.globalAffinePhase_apply]
  rw [fourthPhase_sum ι hι]

/-- The partition function is one global quadratic exponential sum,
including nullary constraints and isolated variables. -/
theorem WeightedInstance.partitionFunction_affinePhase
    (problem : WeightedInstance K 2)
    (ι : K) (hι : ι ^ 2 = -1)
    (scalar : problem.Constraint → K)
    (C : (c : problem.Constraint) →
      BilinForm (ZMod 2) (Fin (problem.arity c) → ZMod 2))
    (Q : (c : problem.Constraint) → BooleanModFourQuadratic (C c))
    (hlocal : ∀ c (assignment : problem.Variable → Fin 2),
      problem.signature c (problem.localAssignment assignment c) =
        scalar c * fourthPhase ι
          (Q c (fun port =>
            if assignment (problem.variableAt c port) = 1 then 1 else 0))) :
    problem.partitionFunction =
      (∏ c : problem.Constraint, scalar c) *
        ∑ assignment : problem.Variable → Fin 2,
          fourthPhase ι
            (problem.globalAffinePhase C Q
              (fun v => if assignment v = 1 then 1 else 0)) := by
  simp only [WeightedInstance.partitionFunction,
    problem.assignmentWeight_affinePhase ι hι scalar C Q hlocal]
  rw [Finset.mul_sum]

end SymPlGH.Problem.CSP
