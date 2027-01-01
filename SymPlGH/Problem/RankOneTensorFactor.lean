module

public import SymPlGH.Problem.TensorValue
public import SymPlGH.Problem.Planar.PlanarHomFieldPresentation
public import PlanarHom.RankOneEvaluationMachine
/-!
# A rank-one tensor factor on plane multigraphs

The factor's value is the product of its local power sums, including
the degree-zero contribution of isolated vertices. Under the stated
nonvanishing hypothesis for positive degrees and at least one factor
colour, this scalar never vanishes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- The symmetric outer-product interaction of a fixed colour vector. -/
def rankOneInteraction {K : Type} [CommSemiring K]
    {n : ℕ} (a : Fin n → K) : SymmetricInteraction K n where
  table i j := a i * a j
  symmetric i j := mul_comm _ _

/-- The rank-one interaction is `a i * a j`. -/
@[simp] theorem rankOneInteraction_apply {K : Type} [CommSemiring K]
    {n : ℕ} (a : Fin n → K) (i j : Fin n) :
    (rankOneInteraction a).table i j = a i * a j := rfl

end SymPlGH.GHStatement
