module

public import SymPlGH.Problem.Planar.PlanarThreeColouringFusedAnchorNumberedGraph
public import SymPlGH.Problem.Planar.PlanarThreeColouringsSixFactorBridge
public import SymPlGH.Problem.Counting.CountingOneInThreeHardness

/-!
# The unrestricted numbered-graph counting anchor

The finite fused-anchor graph has six colour frames per satisfying
positive one-in-three assignment. The hardness theorems take one
computational input: an actual polynomial-time public-word writer for
that graph. A word-size bound alone is not a machine, so the
theorems below retain the writer as an explicit input.

The resulting #P-hardness is for unrestricted numbered graph inputs.
Planar maps require a separate costed, count-correct planarizer.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open SymPlGH.Statement

private noncomputable abbrev S :=
  PositiveOneInThreeHardness.targetEncoding
private abbrev N := natBitEncoding

/-- The complete numbered graph word is the public input to the
unrestricted graph-counting problem. -/
noncomputable def numberedThreeColouringBitEncoding :
    BitEncoding NumberedThreeColouringGraph :=
  bitizedEncoding NumberedThreeColouringGraph.encode
    NumberedThreeColouringGraph.encode_injective

end SymPlGH.Problem
