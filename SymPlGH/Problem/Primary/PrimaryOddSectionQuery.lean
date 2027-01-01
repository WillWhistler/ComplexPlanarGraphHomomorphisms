module

public import SymPlGH.Problem.ClassDiamondBareQuery
public import SymPlGH.Problem.HadamardBlowupRows
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryProjectionPower
public import SymPlGH.Problem.UniformNeutralQuotient
public import SymPlGH.Problem.TwoSorted.TwoSortedBareHardness
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinPhaseCompletion

/-!
# Public restriction to a power-coordinate fibre

A power retains a Hadamard factor and erases the other factor.
The powered return is placed at every opposite-shore corner. The rooted probes select one fibre through the original
public oracle, including on inputs with isolated vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement (PublicFiniteQuery)
open scoped Matrix

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (A : Fin m → Fin m → F.K) (C : Fin n → Fin n → F.K)
  (row column : Fin q ≃ Fin m × Fin n) (selectionPower : ℕ)

/-- The retained label of an original left colour. -/
def leftFactorLabel (i : Fin l) : Fin m := (row (D.leftClass i)).1

/-- The retained label of an original right colour. -/
def rightFactorLabel (j : Fin r) : Fin m := (column (D.rightClass j)).1

end SymPlGH.TwoSorted.TwinPhaseCompletionData
