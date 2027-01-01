module

public import SymPlGH.Problem.Primary.PrimaryFourierDescent
public import SymPlGH.Problem.TwoSorted.TwoSortedPhysicalBoundary
public import SymPlGH.Problem.TwoSorted.TwoSortedSignedTensorComparison
public import SymPlGH.Problem.Spectator.SpectatorOpenRead

/-!
# Ordered boundaries at the original projected moment labels

Every interior vertex reads the child's anchor at its original
residue. The same plane input and exposed vertices, with empty
terminal words, are retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PrimaryFourierChild

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r q m p modulus copies n : ℕ}
    {D : TwinPhaseCompletionData F l r q q}
    {row column : Fin q ≃ Fin m × Fin p}
    (C : D.PrimaryFourierChild row column modulus copies) {word : Fin n → Bool}

local notation "S" => C.data
local notation "P" => C.data.completedPresentation

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PrimaryFourierChild
