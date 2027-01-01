module

public import SymPlGH.Problem.DiagonalGauge

/-!
# Uniform edge scaling of a GH interaction

Scaling the fixed interaction by `scalar` multiplies every graph value by
`scalar` once for each edge occurrence. For `scalar ≠ 0`, the proportional-row
classes and the induction measure are unchanged.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- The interaction with every entry multiplied by a scalar. -/
def SymmetricInteraction.edgeScale {K : Type} [CommSemiring K]
    {q : ℕ} (M : SymmetricInteraction K q) (scalar : K) :
    SymmetricInteraction K q where
  table i j := scalar * M.table i j
  symmetric i j := by rw [M.symmetric]

/-- The presentation with its interaction scaled. -/
def Presentation.edgeScale {q : ℕ} (P : Presentation q)
    (scalar : P.field.K) : Presentation q where
  field := P.field
  interaction := P.interaction.edgeScale scalar

/-- Scaling every edge weight by a scalar multiplies the value by that scalar to the number of
    edges. -/
theorem value_edgeScale {q : ℕ} (P : Presentation q)
    (scalar : P.field.K) (input : PlaneGraphInput) :
    value (P.edgeScale scalar) input =
      scalar ^ input.val.edges.length * value P input := by
  classical
  unfold value Presentation.edgeScale SymmetricInteraction.edgeScale
  dsimp only
  simp_rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.mul_sum]

end SymPlGH.GHStatement
