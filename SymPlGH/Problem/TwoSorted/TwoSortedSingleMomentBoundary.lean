module

public import SymPlGH.Problem.TwoSorted.TwoSortedMomentBoundaryFrames

/-!
# Full-period representatives of single-moment boundaries

Completing the interior degree law keeps every row of the open
component. A private vertex with one literal mark then carries the
canonical degree moment. The terminal-free components give a common
scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH
open scoped Classical

variable {field : ExactFieldPresentation} {l r c d n : ℕ}
    (D : TwinPhaseCompletionData field l r c d) {word : Fin n → Bool}

/-- The original phase order on both shores of the moment palette. -/
def fullMomentPalette : ResiduePalette D.completedPresentation where
  leftOrder := D.period
  rightOrder := D.period
  leftPositive := D.period_pos
  rightPositive := D.period_pos
  left_grade mark := mark.val
  right_grade mark := mark.val
  leftGrade_lt mark := by simpa using mark.isLt
  rightGrade_lt mark := by simpa using mark.isLt

/-- Loosening the phases of the full moment palette by the coupon exponent gives the completed
    palette. -/
theorem phaseLoosened_fullMomentPalette_eq :
    D.fullMomentPalette.phaseLoosened D.couponExponent = D.completedPalette := by
  simp only [fullMomentPalette,ResiduePalette.phaseLoosened,completedPalette,gradeOrder,
    Nat.gcd_comm D.period D.couponExponent]

end SymPlGH.TwoSorted.TwinPhaseCompletionData
