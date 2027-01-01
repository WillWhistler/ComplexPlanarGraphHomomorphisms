module

public import SymPlGH.Problem.ParallelInterpolationFiniteQuery
public import SymPlGH.Problem.TruthTableAdaptiveEmbedding
public import SymPlGH.Problem.StructuredOracleOutputSize
public import SymPlGH.Problem.PrimePurification
public import SymPlGH.Problem.Planar.PlanarHomFieldPresentation
public import PlanarHom.ProductInterpolationReductions
public import SymPlGH.Problem.Planar.PlanarHomReverseFP
public import SymPlGH.Problem.Planar.PlanarHomFPFinal
public import PlanarHom.PromisedFPReductionClosure
public import SymPlGH.Problem.EdgeScaleAlgorithm
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived
public import SymPlGH.Reduction.StructuredFiniteQueryEvaluator

/-!
# Public adaptive hardness across binary interpolation

The physical finite-query reduction replaces each query of an
adaptive GH hardness witness. The guarded compiler charges every
answer word at the exact fixed-field basis, including queries chosen
after earlier answers.
-/

@[expose] public section

namespace SymPlGH.GHStatement

noncomputable section

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Reduction.Exact
open SymPlGH.Problem
open SymPlGH.Complexity.Structured

/-- A public GH evaluator answers the physical binary-interpolation
queries and recovers the derived interaction in polynomial time. -/
theorem binaryInterpolation_hasPolynomialTimeAlgorithm_of_original {q : ℕ}
    (P : Presentation q)
    (N : SymmetricInteraction P.field.K q)
    (hzero : ∀ i j, P.interaction.table i j = 0 →
      N.table i j = 0)
    (hproducts : PlanarHom.ProductCompatibility.HasProductMaps
      (fun pair : Fin q × Fin q =>
        P.interaction.table pair.1 pair.2)
      (fun pair : Fin q × Fin q =>
        N.table pair.1 pair.2))
    (algorithm : HasPolynomialTimeAlgorithm P) :
    HasPolynomialTimeAlgorithm { P with interaction := N } := by
  let F := numberFieldEncoding P.field.planarHomBasis
  let reduction := publicBinaryInterpolationFiniteQuery P N hzero hproducts
  let evaluator : Program PlaneGraphInput P.field.K
      publicInputBits.toFinEncoding F.toFinEncoding :=
    (fp_publicValue_of_algorithm P algorithm).toLocalProgram
      F.toFinEncoding (by intro _; rfl)
  have hevaluator (input : PlaneGraphInput) :
      evaluator.run input = value P input := rfl
  have hfp : FP publicInputBits F
      (value { P with interaction := N }) := by
    have h := FP.ofLocalProgram (reduction.evaluatorProgram evaluator)
    exact h.congr (fun input =>
      reduction.evaluatorProgram_correct evaluator hevaluator input)
  exact hasPolynomialTimeAlgorithm_of_fp_publicValue
    { P with interaction := N } hfp

/-- Binary interpolation transfers the GH challenge's adaptive
Turing-hardness branch under source-zero and equal-product data. -/
theorem binaryInterpolation_isTuringHard_of_target {q : ℕ}
    (P : Presentation q)
    (N : SymmetricInteraction P.field.K q)
    (hzero : ∀ i j, P.interaction.table i j = 0 →
      N.table i j = 0)
    (hproducts : PlanarHom.ProductCompatibility.HasProductMaps
      (fun pair : Fin q × Fin q =>
        P.interaction.table pair.1 pair.2)
      (fun pair : Fin q × Fin q =>
        N.table pair.1 pair.2))
    (hard : IsTuringHard { P with interaction := N }) :
    IsTuringHard P := by
  apply (isTuringHard_iff_structuredGHAdaptive P).mpr
  intro problem
  obtain ⟨outer⟩ :=
    (isTuringHard_iff_structuredGHAdaptive
      ({ P with interaction := N } : Presentation q)).mp hard problem
  exact ⟨outer.compOfOracleOutputSize
    (publicBinaryInterpolationFiniteQuery P N hzero hproducts)
    ([] : List Bool)
    (ghFieldValue_polynomialOutputSize P)⟩

end

end SymPlGH.GHStatement
