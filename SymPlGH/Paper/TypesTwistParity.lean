module

public import SymPlGH.Paper.TypesTwist
public import SymPlGH.Paper.RealHadamard.Parity

/-!
# The twist of order sixteen on plane graphs, and its finite type

With the planar parity lemma (Lemma 15.2), the twist of order
sixteen and the character table of `𝔽₂⁴` take the same value on every plane
bipartite multigraph, and the twist, as a bipartite block, has finite type over
every field of characteristic zero.
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.Paper.RealHadamard SymPlGH.Paper.Example

/-- **The twist on plane graphs.** The twist of order sixteen and the character
table of `𝔽₂⁴` take the same value on every plane bipartite multigraph; this
value is `4^|V|` times the number of solutions of a homogeneous linear system
over `𝔽₂` (`partitionFunction_characterTable16`). -/
theorem partitionFunction_twist16_eq {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : MultiGraph V E) (hG : G.IsPlane) (hbip : Bipartite G) :
    partitionFunction G twist16 = partitionFunction G characterTable16 :=
  partitionFunction_twist16_eq_of_parity planarParity G hG hbip

/-- **The untwinned twist of order sixteen has finite type**, as a bipartite
block over any field of characteristic zero. -/
theorem finiteTypeBlock_twist16 {K : Type} [Field K] [CharZero K] :
    FiniteTypeBlock (twist16.map (Int.cast : ℤ → K)) :=
  finiteTypeBlock_twist16_of_parity planarParity

end SymPlGH.Paper
