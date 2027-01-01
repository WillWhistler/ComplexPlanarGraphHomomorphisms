module

public import SymPlGH.Structure.Primary.FieldsPhase

/-!
# Sorted evaluation from the two cyclic evaluators

By Sections 10 and 11, at a sorted sheet with finite raw type the primary split exists and its
moments obey the moment laws (`phaseNecessity`), so polynomial-time evaluation follows from the even and odd cyclic
evaluators at roots (Theorems 14.1 and 15.1).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Sorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Assembly

/-- The field `Frontier.sortedEvaluation` from the even and odd cyclic
evaluators at roots, with the moment laws of Corollary 11.6 supplied by
`phaseNecessity`. -/
theorem sortedEvaluation_atRoots (even : EvenCyclicEvaluatorsAtRoots)
    (odd : OddCyclicEvaluatorsAtRoots) :
    ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
      (EdgeProblem.sorted F B).IsSheet → (EdgeProblem.sorted F B).FRT →
      SymPlGH.GHStatement.HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2 :=
  sortedEvaluation_of_phases_atRoots even odd phaseNecessity

end SymPlGH.Evaluation.Sorted
