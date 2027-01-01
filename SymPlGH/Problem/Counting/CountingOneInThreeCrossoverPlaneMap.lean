module

public import SymPlGH.Problem.Counting.CountingOneInThreeCrossoverFormula
public import SymPlGH.Source.Map.MapComponentReachability
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# A certified plane incidence map for the one-in-three crossover

The 36 clause occurrences of `oneInThreeCrossoverFormula` give 72
numbered darts. Edge `3c+k` joins clause `c` to its `k`-th variable
occurrence; its even dart points from the clause to the variable and its
odd dart points back. The explicit rotation follows a plane embedding
with the four boundary variable ports in cyclic order `x,y,x',y'`.

This certificate addresses the fixed local crossover. Replacing a
crossing in an arbitrary plane formula uses, in addition, a costed
splice operation and a global count-preserving substitution theorem.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

set_option maxRecDepth 4096

/-- Rotation and pairing tables for the 17-variable, 12-clause incidence
graph. Vertex rotations have 29 cycles; the face rotation has nine. -/
def oneInThreeCrossoverIncidenceCode : MapCode where
  dartCount := 72
  rotation := ![
    4, 61, 0, 15, 2, 11, 8, 19, 10, 17, 6, 5,
    14, 31, 16, 3, 12, 9, 22, 7, 18, 33, 20, 29,
    26, 37, 28, 35, 24, 23, 32, 49, 34, 21, 30, 27,
    40, 25, 36, 51, 38, 47, 44, 55, 46, 53, 42, 41,
    50, 67, 52, 39, 48, 45, 58, 43, 54, 69, 56, 65,
    62, 1, 64, 71, 60, 59, 68, 13, 70, 57, 66, 63]
  pairing := ![
    1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10,
    13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22,
    25, 24, 27, 26, 29, 28, 31, 30, 33, 32, 35, 34,
    37, 36, 39, 38, 41, 40, 43, 42, 45, 44, 47, 46,
    49, 48, 51, 50, 53, 52, 55, 54, 57, 56, 59, 58,
    61, 60, 63, 62, 65, 64, 67, 66, 69, 68, 71, 70]

end SymPlGH.Problem
