module

public import SymPlGH.Problem.Primary.PrimaryLeftSectionData
public import SymPlGH.Problem.Primary.PrimaryRightSectionData

/-!
# Original fibres of the two-primary coordinate

A positive Chinese remainder power erases the odd character and
retains the two-primary Hadamard factor. Its power classes select
the original colours at one two-primary coordinate, on either shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement
open scoped Matrix

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (A : Fin m → Fin m → F.K) (C : Fin n → Fin n → F.K)
  (row column : Fin q ≃ Fin m × Fin n)

variable {s : ℕ} (t oddPeriod : ℕ) (odd : Odd oddPeriod)
  (tensorRead : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
  (outerRoots : ∀ i j, A i j ^ oddPeriod = 1) (innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
  (hadamard : Matrix.IsHadamard (fun i j => F.complexEmbedding (C i j)))

/-- The actual right section is the same restriction on the other
shore. No additional permutation of the physical colours is made. -/
def rightInnerSectionData (sector : Fin n) (number : Fin s ≃ {j // (column (D.rightClass j)).2 = sector}) :
    TwinPhaseCompletionData F l s m m :=
  D.rightFactorSectionData C A (row.trans (Equiv.prodComm _ _)) (column.trans (Equiv.prodComm _ _))
    sector number oddPeriod (2 ^ t) (by positivity) innerRoots

end SymPlGH.TwoSorted.TwinPhaseCompletionData
