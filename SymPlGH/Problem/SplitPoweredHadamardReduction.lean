module

public import SymPlGH.Problem.SplitGridEvaluator
public import Mathlib.Data.Nat.ModEq
public import Mathlib.GroupTheory.OrderOfElement
public import SymPlGH.Problem.SplitPoweredTables
public import SymPlGH.Problem.TwoSorted.TwoSortedUniformThicken
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Costed Hadamard recovery at a neutral grid power

A fixed parallel thickening neutralizes the specified grid phase and
reads the grid's residue-zero rows. The remaining positive grid value
is computed on the original graph by the exact Ising evaluator. One
query and division recover the powered Hadamard value in the same
number-field basis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SplitPeriodicTables

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

variable {layers : ℕ} {L R : Type} [Fintype L] [Fintype R]
    (F : ExactFieldPresentation) (D : SplitPeriodicTables layers L R F.K)

/-- The original degree-weighted split block on the encoded plane graph. -/
def value (input : PlaneInput) : F.K :=
  D.poweredValue 1 input.val (Classical.choose input.property)

private abbrev AnswerBits (F : ExactFieldPresentation) :=
  (numberFieldEncoding F.planarHomBasis).toFinEncoding

end SymPlGH.TwoSorted.SplitPeriodicTables
