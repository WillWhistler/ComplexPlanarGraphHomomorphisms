module

public import SymPlGH.Problem.NormalizedOddWordCertificates
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryCharacterReverseQuery
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryCyclicEntrance

/-!
# Paid cyclic descent from the normalized primary split
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement (IsTuringHard ghFieldAnswerToPublic ghPublicAnswerReader
  ghFieldAnswerToPublic_run ghPublicAnswerReader_run)
open SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.Bridge SymPlGH.Reduction.Exact SymPlGH.TwoSorted.TwoPrimaryMarkLift
open scoped Matrix

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
  (row column : Fin q ≃ Fin m × Fin n)
  {G : Type} [CommGroup G] [Fintype G]

local notation "P" => D.normalizedCompletedPresentation
local notation "R" => D.normalizedCompletedPalette

private abbrev V (K : ExactFieldPresentation) := valueBitEncoding K.toValueCodecPresentation

end SymPlGH.TwoSorted.TwinPhaseCompletionData
