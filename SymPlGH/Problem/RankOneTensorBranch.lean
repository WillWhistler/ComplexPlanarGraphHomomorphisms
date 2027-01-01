module

public import SymPlGH.Problem.RankOneTensorFactor
public import SymPlGH.Problem.InputScaledFiniteQuery
public import SymPlGH.Problem.Planar.PlanarHomFPFinal
public import SymPlGH.Problem.Planar.PlanarHomReverseFP
public import SymPlGH.Problem.TruthTableAdaptiveEmbedding
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived

/-!
# The complexity branch of a nonvanishing rank-one tensor factor

An explicit tensor presentation has the same hardness or polynomial-time
branch as its first factor when the rank-one factor has no zero local
power sum. The input graph is unchanged by each oracle query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- Compute the rank-one factor on the public graph in the fixed binary
field codec. -/
def rankOneFactorProgram {m n : ℕ}
    (P : Presentation m) (a : Fin n → P.field.K) :
    Program PlaneGraphInput P.field.K
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding := by
  let B := rankOneInteraction a
  let Q := secondFactorPresentation P B
  have halgorithm : HasPolynomialTimeAlgorithm Q :=
    rankOne_hasPolynomialTimeAlgorithm Q a (fun _ _ => rfl)
  exact (fp_publicValue_of_algorithm Q halgorithm).toLocalProgram
    (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
    (by intro _; rfl)

/-- Running `rankOneFactorProgram` on `input` returns `value (secondFactorPresentation P
    (rankOneInteraction a)) input`. -/
@[simp] theorem rankOneFactorProgram_run {m n : ℕ}
    (P : Presentation m) (a : Fin n → P.field.K)
    (input : PlaneGraphInput) :
    (rankOneFactorProgram P a).run input =
      value (secondFactorPresentation P (rankOneInteraction a)) input := rfl

end SymPlGH.GHStatement
