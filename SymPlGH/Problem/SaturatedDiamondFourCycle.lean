module

public import SymPlGH.Problem.OppositeDiamondClassProjector
public import SymPlGH.Core.Matrix.MatrixClassProjection
/-!
# The four-cycle compressed to the two dual codes

On each row class, a column ratio either stays constant or sums
to zero. Summing the alternating four-cycle over the two row
classes and two opposing column classes gives the two-code equality
with the exact size factors of the original fibres.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.Core
open scoped Classical Matrix BigOperators

variable {C B : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]

/-- The alternating four-cycle summed over the four attached code
fibres, in cyclic order row, column, row, column. -/
def classFourCycle (H : Matrix C C ℂ) (P Q : Setoid C) (a i b j : C) : ℂ :=
  ∑ x ∈ matrixAverageClass Q i, ∑ y ∈ matrixAverageClass Q j,
    ∑ u ∈ matrixAverageClass P a, ∑ v ∈ matrixAverageClass P b,
      diamondColumnPhase H x y u * star (diamondColumnPhase H x y v)

end SymPlGH.TwoSorted
