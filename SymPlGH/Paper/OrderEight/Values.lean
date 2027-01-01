module

public import SymPlGH.Paper.OrderEight.Assembly
public import SymPlGH.Paper.OrderEight.PlanarStrandsPlane

/-!
# The values of the matrix of order eight on plane multigraphs

For the symmetric Hadamard matrix `C(x, y) = i^(f(x) + f(y) + β(x, y))` on `𝔽₂³` and every plane
multigraph `G`, loops and parallel edges allowed, `Z_C(G) ∈ {0} ∪ {u 2^(k/2) : u⁸ = 1}`; the same
holds for `C ⊗ ε` and for the bipartite doubles of `C` and of `C ⊗ ε`. The proof combines the
phase formula and the third differences of the phase, valid on every multigraph, with the two
parities of plane multigraphs: four harmonic vectors cut an even number of edges in common, and
three vectors of the radical cut a number of edges divisible by four.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper SymPlGH.GHStatement

section Values

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E)

/-- **The value set of `C`** in `ℚ(i)`: on every plane multigraph,
`Z_C(G) ∈ {0} ∪ {u (1 + i)^k : u⁴ = 1}`. -/
theorem orderEight_value (hG : G.IsPlane) : IsGaussValue (partitionFunction G orderEight) :=
  orderEight_values_of_parities fourCutsEven threeCutsDivisible G hG

/-- **The value set of `C`**: on every plane multigraph, loops and parallel edges allowed,
`Z_C(G) ∈ {0} ∪ {u 2^(k/2) : u⁸ = 1}`. -/
theorem orderEight_value_complex (hG : G.IsPlane) :
    IsEighthRootValue (toComplex (partitionFunction G orderEight)) :=
  (orderEight_value G hG).complex

/-- The value set of `C ⊗ ε` in `ℚ(i)`. -/
theorem orderEightTwin_value (hG : G.IsPlane) :
    IsGaussValue (partitionFunction G orderEightTwin) :=
  orderEightTwin_values_of_parities fourCutsEven threeCutsDivisible G hG

/-- The value set of `C ⊗ ε`: `{0} ∪ {u 2^(k/2) : u⁸ = 1}`. -/
theorem orderEightTwin_value_complex (hG : G.IsPlane) :
    IsEighthRootValue (toComplex (partitionFunction G orderEightTwin)) :=
  (orderEightTwin_value G hG).complex

/-- The value set of the bipartite double of `C`: `{0} ∪ {u 2^(k/2) : u⁸ = 1}`. -/
theorem orderEightDouble_value_complex (hG : G.IsPlane) :
    IsEighthRootValue
      (toComplex (partitionFunction G (Matrix.of orderEightDouble.interaction.table))) :=
  (orderEightDouble_values_of_parities fourCutsEven threeCutsDivisible G hG).complex

/-- The value set of the bipartite double of `C ⊗ ε`: `{0} ∪ {u 2^(k/2) : u⁸ = 1}`. -/
theorem orderEightTwinDouble_value_complex (hG : G.IsPlane) :
    IsEighthRootValue
      (toComplex (partitionFunction G (Matrix.of orderEightTwinDouble.interaction.table))) :=
  (orderEightTwinDouble_values_of_parities fourCutsEven threeCutsDivisible G hG).complex

end Values

end SymPlGH.Paper.OrderEight
