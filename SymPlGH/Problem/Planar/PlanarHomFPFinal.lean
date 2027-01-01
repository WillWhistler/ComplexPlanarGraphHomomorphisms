module

public import SymPlGH.Problem.Planar.PlanarHomInputWriter
public import SymPlGH.Problem.TensorValue
public import SymPlGH.Problem.Planar.PlanarHomMixedFPTransfer
public import PlanarHom.BooleanTensorFPClosure
public import PlanarHom.FixedFieldArithmeticMachines
public import PlanarHom.RankOneEvaluationMachine

/-!
# GH polynomial-time algorithms with physical codecs

The graph and exact-answer writers are standard polynomial-time TM2
machines. The mixed-language evaluator transport therefore has no codec
premises. Rank-one interactions give an unconditional challenge FP branch;
tensor product and nonvanishing cancellation retain their mathematical
factor-evaluator hypotheses.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.BooleanTensorFPClosure

/-- A polynomial-time algorithm for the mixed source gives one for planar GH. -/
theorem hasPolynomialTimeAlgorithm_of_planarHomMixed_source
    {q : ℕ} (P : Presentation q)
    (sourceAlgorithm :
      (evaluationProblem P.field.planarHomBasis
        (fun _ : Fin 1 => P.interaction.table)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ => 1)).InFP) :
    HasPolynomialTimeAlgorithm P :=
  hasPolynomialTimeAlgorithm_of_planarHomMixed P
    PlaneGraphInput.toPlanarHomMixedInput_polytime
    P.field.planar_hom_answer_writer sourceAlgorithm

/-- A rank-one interaction matrix gives a polynomial-time planar GH problem. -/
theorem rankOne_hasPolynomialTimeAlgorithm
    {q : ℕ} (P : Presentation q)
    (a : Fin q → P.field.K)
    (hM : ∀ i j, P.interaction.table i j = a i * a j) :
    HasPolynomialTimeAlgorithm P := by
  have hmatrix : P.interaction.table =
      (fun i j => a i * a j) := by
    funext i j
    exact hM i j
  have hsource :
      (evaluationProblem P.field.planarHomBasis
        (fun _ : Fin 1 => P.interaction.table)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ => 1)).InFP := by
    simpa only [hmatrix] using
      PlanarHom.RankOneEvaluationMachine.evaluation_inFP
        P.field.planarHomBasis a (fun _ => 1)
  exact hasPolynomialTimeAlgorithm_of_planarHomMixed_source P hsource

end SymPlGH.GHStatement
