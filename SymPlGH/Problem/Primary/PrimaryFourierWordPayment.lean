module

public import SymPlGH.Core.PrimaryFourierOrbitMoments
public import SymPlGH.Problem.Primary.PrimaryProjectedWordQuery
public import SymPlGH.Problem.Flat.FlatCoreProductFiniteQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedWordLabelReduction

/-!
# Original word payments for the Fourier phase menu

An assigned nonzero degree uses repetitions of its original
normalized moment. The full old grade is preserved through the
degree orbit. Degree zero uses the empty word and every unused
nonzero degree uses a legal label with recovery factor zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement (ghPublicAnswerReader ghFieldAnswerToPublic)
open PlanarHom.Complexity
open SymPlGH SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r q a b m p : ℕ}
    (D : TwinPhaseCompletionData F l r q q) (S : TwinPhaseCompletionData F a b p p)

local notation "P" => D.normalizedCompletedPresentation
local notation "R" => D.normalizedCompletedPalette

/-- The normalized original column or row moment at a literal degree. -/
def normalizedMomentAt (side : Bool) (degree : ℕ) : Fin q → F.K :=
  if side then D.normalizedRightMoment (D.degreeResidue degree)
  else D.normalizedLeftMoment (D.degreeResidue degree)

variable {count modulus : ℕ} [NeZero S.period]
    (anchor : Fin count → Fin S.period) (source : Fin count → ℕ) (copies : ℕ)

local notation "orb" => primaryPhaseOrbitLabel anchor

end SymPlGH.TwoSorted.TwinPhaseCompletionData
