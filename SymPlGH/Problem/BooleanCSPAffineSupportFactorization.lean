module

public import SymPlGH.Problem.BooleanCSPAffinePhaseFactorization

/-!
# Quadratic phase restricted to affine support

An affine-support signature is zero outside its support and has a
fixed scalar times a fourth-root quadratic phase inside it. The
partition function is the corresponding quadratic exponential sum
over supported assignments. This statement does not prescribe an
algorithm for finding or enumerating that support.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Core
open LinearMap (BilinForm)
open scoped Classical BigOperators

variable {K : Type*} [CommRing K]

/-- The weight of one assignment factors through its complete local
support condition. A failed local equation makes that weight zero. -/
theorem WeightedInstance.assignmentWeight_affineSupportPhase
    (problem : WeightedInstance K 2)
    (ι : K) (hι : ι ^ 2 = -1)
    (scalar : problem.Constraint → K)
    (C : (c : problem.Constraint) →
      BilinForm (ZMod 2) (Fin (problem.arity c) → ZMod 2))
    (Q : (c : problem.Constraint) → BooleanModFourQuadratic (C c))
    (support : (c : problem.Constraint) →
      (Fin (problem.arity c) → Fin 2) → Prop)
    (hlocal : ∀ c (assignment : problem.Variable → Fin 2),
      problem.signature c (problem.localAssignment assignment c) =
        if support c (problem.localAssignment assignment c) then
          scalar c * fourthPhase ι
            (Q c (fun port =>
              if assignment (problem.variableAt c port) = 1 then 1 else 0))
        else 0)
    (assignment : problem.Variable → Fin 2) :
    problem.assignmentWeight assignment =
      if ∀ c, support c (problem.localAssignment assignment c) then
        (∏ c : problem.Constraint, scalar c) *
          fourthPhase ι
            (problem.globalAffinePhase C Q
              (fun v => if assignment v = 1 then 1 else 0))
      else 0 := by
  classical
  by_cases hs : ∀ c, support c (problem.localAssignment assignment c)
  · rw [ite_eq_left hs]
    rw [WeightedInstance.assignmentWeight]
    have hweight (c : problem.Constraint) :
        problem.signature c (problem.localAssignment assignment c) =
          scalar c * fourthPhase ι
            (Q c (fun port =>
              if assignment (problem.variableAt c port) = 1 then 1 else 0)) := by
      rw [hlocal c assignment, ite_eq_left (hs c)]
    simp_rw [hweight]
    rw [Finset.prod_mul_distrib,
      WeightedInstance.globalAffinePhase_apply,
      fourthPhase_sum ι hι]
  · rw [ite_eq_right hs]
    obtain ⟨c, hc⟩ := not_forall.mp hs
    rw [WeightedInstance.assignmentWeight]
    apply Finset.prod_eq_zero (Finset.mem_univ c)
    first | rw [hlocal c assignment, ite_eq_right hc] | (dsimp only; rw [hlocal c assignment, ite_eq_right hc])

/-- The partition function is the quadratic phase sum restricted to
the assignments satisfying every local support condition. -/
theorem WeightedInstance.partitionFunction_affineSupportPhase
    (problem : WeightedInstance K 2)
    (ι : K) (hι : ι ^ 2 = -1)
    (scalar : problem.Constraint → K)
    (C : (c : problem.Constraint) →
      BilinForm (ZMod 2) (Fin (problem.arity c) → ZMod 2))
    (Q : (c : problem.Constraint) → BooleanModFourQuadratic (C c))
    (support : (c : problem.Constraint) →
      (Fin (problem.arity c) → Fin 2) → Prop)
    (hlocal : ∀ c (assignment : problem.Variable → Fin 2),
      problem.signature c (problem.localAssignment assignment c) =
        if support c (problem.localAssignment assignment c) then
          scalar c * fourthPhase ι
            (Q c (fun port =>
              if assignment (problem.variableAt c port) = 1 then 1 else 0))
        else 0) :
    problem.partitionFunction =
      (∏ c : problem.Constraint, scalar c) *
        ∑ assignment : problem.Variable → Fin 2,
          if ∀ c, support c (problem.localAssignment assignment c) then
            fourthPhase ι
              (problem.globalAffinePhase C Q
                (fun v => if assignment v = 1 then 1 else 0))
          else 0 := by
  classical
  rw [WeightedInstance.partitionFunction]
  simp_rw [problem.assignmentWeight_affineSupportPhase
    ι hι scalar C Q support hlocal]
  rw [Finset.mul_sum]
  congr 1
  ext assignment
  split_ifs <;> simp

end SymPlGH.Problem.CSP
