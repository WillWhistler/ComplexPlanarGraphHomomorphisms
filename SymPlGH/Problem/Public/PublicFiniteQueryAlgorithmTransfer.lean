module

public import SymPlGH.Problem.EdgeScaleAlgorithm
public import SymPlGH.Reduction.StructuredFiniteQueryEvaluator

/-!
# Public GH algorithm transport through a costed finite query

A fixed-presentation public GH evaluator can answer every query of a
structured reduction. The framed-list scheduler and recovery program
provide an exact standard-TM2 evaluator for the source presentation,
with both public graph and rational-coordinate answer encodings.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- A costed public reduction transports the challenge polynomial-time
algorithm branch from its oracle target to its source. -/
theorem hasPolynomialTimeAlgorithm_of_publicFiniteQuery
    {sourceColours targetColours : ℕ}
    (source : Presentation sourceColours)
    (target : Presentation targetColours)
    (reduction : StructuredFiniteQuery
      publicInputBits.toFinEncoding publicInputBits.toFinEncoding
      (numberFieldEncoding source.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding target.field.planarHomBasis).toFinEncoding
      (value source) (value target))
    (algorithm : HasPolynomialTimeAlgorithm target) :
    HasPolynomialTimeAlgorithm source := by
  let F := numberFieldEncoding target.field.planarHomBasis
  let evaluator : Program PlaneGraphInput target.field.K
      publicInputBits.toFinEncoding F.toFinEncoding :=
    (fp_publicValue_of_algorithm target algorithm).toLocalProgram
      F.toFinEncoding (by intro _; rfl)
  have hevaluator (input : PlaneGraphInput) :
      evaluator.run input = value target input := rfl
  have hfp : FP publicInputBits
      (numberFieldEncoding source.field.planarHomBasis)
      (value source) := by
    have h := FP.ofLocalProgram (reduction.evaluatorProgram evaluator)
    exact h.congr (fun input =>
      reduction.evaluatorProgram_correct evaluator hevaluator input)
  exact hasPolynomialTimeAlgorithm_of_fp_publicValue source hfp

end SymPlGH.GHStatement
