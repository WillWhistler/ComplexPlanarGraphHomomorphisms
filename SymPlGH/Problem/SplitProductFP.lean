module

public import SymPlGH.Problem.SplitPoweredHadamardReduction
public import SymPlGH.Problem.SplitPoweredGrid
public import SymPlGH.Reduction.StructuredFiniteQueryFP

/-!
# Exact evaluation of a split periodic block

The two factors read the same two-shore plane graph and the same
vertex degrees. A grid evaluator and one query to the Hadamard factor
therefore give the exact split value by fixed-field multiplication.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SplitPeriodicTables

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

variable {layers : ℕ} {L R : Type} [Fintype L] [Fintype R]
    (F : ExactFieldPresentation) (D : SplitPeriodicTables layers L R F.K)

/-- The grid factor with its original phase and degree residues. -/
def gridValue (input : PlaneInput) : F.K :=
  D.poweredWeightedGridValue 1 input.val (Classical.choose input.property)

end SymPlGH.TwoSorted.SplitPeriodicTables
