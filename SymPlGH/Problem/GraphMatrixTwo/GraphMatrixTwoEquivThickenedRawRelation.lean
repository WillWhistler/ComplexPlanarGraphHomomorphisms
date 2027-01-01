module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivThickenedRawCodeProgram
/-!
# Equality relation represented by the physical copied graph word

The costed writer emits exactly all ordered copied-variable pairs
with equal source-root labels. Its graph-component relation is
therefore equality of the physically repeated labels. The proof
works on every numeric source row, before specializing that row to a
validated source graph's component roots.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Problem.CSP

private noncomputable def rootRow (t : ℕ) (roots : List ℕ) : List ℕ :=
  (repeatedRootLabelsProgram t).run roots

end SymPlGH.Problem.GraphMatrix
