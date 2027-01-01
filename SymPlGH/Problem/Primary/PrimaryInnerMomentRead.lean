module

public import SymPlGH.Problem.Primary.PrimaryInnerSectionQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedNormalization

/-!
# Reading parent moment words on a physical inner section

At the restricted shore, a degree residue keeps its original label
and its class moment. Only the choice of nonzero normalizing divisor
can change. The product of these ratios is independent of the odd
class coordinate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)

variable {F : ExactFieldPresentation} {l r q m n s : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (A : Fin m → Fin m → F.K) (C : Fin n → Fin n → F.K)
  (row column : Fin q ≃ Fin m × Fin n) (t oddPeriod : ℕ)
  (innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
  (sector : Fin n)
  (number : Fin s ≃ {j // (column (D.rightClass j)).2 = sector})

local notation "S" => D.rightInnerSectionData A C row column t oddPeriod innerRoots sector number
local notation "P" => D.normalizedCompletedPresentation
local notation "Q" => TwinPhaseCompletionData.normalizedCompletedPresentation (S)

end SymPlGH.TwoSorted.TwinPhaseCompletionData
