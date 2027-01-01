module

public import SymPlGH.Problem.TwoSorted.TwoSortedPublicForwardAll
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedEvaluator
public import SymPlGH.Reduction.StructuredFiniteQueryEvaluator

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Evaluating bare two-sorted blocks through public planar GH

The all-host finite-query reduction answers its rooted queries with an
official exact symmetric-block GH evaluator. The resulting program uses
the public bitized two-sorted input and fixed-field value encodings.
-/

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

/-- An official symmetric-block GH algorithm yields one physical exact
evaluator of bare `T(B)` on every public plane two-sorted input. -/
def bareBlockEvaluatorProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (algorithm : HasPolynomialTimeAlgorithm
      P.symmetricBlockPresentation) :
    Program PlaneInput P.field.K
      publicInputBits
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation) :=
  (publicBlockForwardFiniteQuery P).evaluatorProgram
    (publicGHValueProgram P.symmetricBlockPresentation algorithm)

/-- The bare block evaluator computes the bare value of the input. -/
@[simp] theorem bareBlockEvaluatorProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (algorithm : HasPolynomialTimeAlgorithm
      P.symmetricBlockPresentation)
    (input : PlaneInput) :
    (bareBlockEvaluatorProgram P algorithm).run input =
      bareValue P input := by
  exact (publicBlockForwardFiniteQuery P).evaluatorProgram_correct
    (publicGHValueProgram P.symmetricBlockPresentation algorithm)
    (publicGHValueProgram_run P.symmetricBlockPresentation algorithm)
    input

/-- The resulting bare-block value function is polynomial-time on its
public bitized input and exact fixed-field output words. -/
theorem bareValue_polytime_of_publicBlockAlgorithm
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (algorithm : HasPolynomialTimeAlgorithm
      P.symmetricBlockPresentation) :
    SymPlGH.Complexity.PolytimeComputable
      publicInputBits
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)
      (bareValue P) := by
  have hfun :
      (bareBlockEvaluatorProgram P algorithm).run =
        bareValue P := by
    funext input
    exact bareBlockEvaluatorProgram_run P algorithm input
  exact hfun ▸ (bareBlockEvaluatorProgram P algorithm).polytime

end
end SymPlGH.TwoSorted
