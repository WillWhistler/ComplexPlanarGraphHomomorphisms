module

public import SymPlGH.Problem.NormalizedTwoPrimaryMarkLift
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOddPowerCharacters

/-!
# Actual odd phases at the normalized primary entrance
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement (IsTuringHard)
open SymPlGH.TwoSorted.DerivativeCube.Tied SymPlGH.Core SymPlGH.TwoSorted.TwoPrimaryMarkLift
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
  (row column : Fin q ≃ Fin m × Fin n)
  {G : Type} [CommGroup G] [Fintype G]

local notation "P" => D.normalizedCompletedPresentation
local notation "R" => D.normalizedCompletedPalette

end SymPlGH.TwoSorted.TwinPhaseCompletionData
