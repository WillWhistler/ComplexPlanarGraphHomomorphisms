module

public import SymPlGH.Problem.Planar.PlanarPottsTriangleAtEdgeColouring

/-!
# A planar exclusive crossing of two distinct colours

The five-vertex wheel in Barbanchon, Figure 11, has four boundary ports
`x,y,x',y'` in that cyclic order and a centre. Its outer edges form a
quadrilateral; every outer vertex is adjacent to the centre. For three
colours, a proper colouring has `x = x'`, `y = y'`, and `x ≠ y`.
Conversely, each ordered pair of distinct input colours extends uniquely.

This file gives the actual numbered plane map and exact local colouring
equivalence. It does not assert that the map can be placed in an arbitrary
face of a larger map without a supplied boundary interface.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open scoped Classical

/-- Darts on the four outer edges, then on the four spokes. Each edge is
paired as `(0,1), (2,3), …, (14,15)`. The rotation orbits are
`x={0,8,7}`, `y={1,2,10}`, `x'={3,4,12}`, `y'={5,6,14}`,
and `centre={9,11,13,15}`. -/
def exclusiveCrossoverCode : MapCode where
  dartCount := 16
  rotation := ![8, 2, 10, 4, 12, 6, 14, 0,
    7, 11, 1, 13, 3, 15, 5, 9]
  pairing := ![1, 0, 3, 2, 5, 4, 7, 6,
    9, 8, 11, 10, 13, 12, 15, 14]

set_option maxRecDepth 4096 in
/-- The finite rotation certificate has five vertices, eight edges, five
faces, and Euler characteristic two. -/
theorem exclusiveCrossoverCode_isPlane : exclusiveCrossoverCode.IsPlane := by
  decide

end SymPlGH.Problem
