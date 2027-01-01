module

public import SymPlGH.Problem.Primary.PrimarySupportTagBlock
public import SymPlGH.Problem.Primary.PrimaryOpenLiteralRows

/-!
# Normalized original words for the support-tag block

A positive repetition of the original normalized moment reads its
indicator at grade zero. At each child degree the fixed word retains
the old normalized moment, appends the active indicator word, and pays
the old divisor and the tag size.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r q a b n m : ℕ}
    (D : TwinPhaseCompletionData F l r q q) (S : TwinPhaseCompletionData F a b n n)

local notation "P" => D.normalizedCompletedPresentation
local notation "R" => D.normalizedCompletedPalette

private def momentMark (side : Bool) (degree : ℕ) : ShoreMark P side :=
  match side with
  | false => Fin.cast D.normalizedCompleted_leftFields_length.symm (D.degreeResidue degree)
  | true => Fin.cast D.normalizedCompleted_rightFields_length.symm (D.degreeResidue degree)

private theorem momentMark_grade (side : Bool) (degree : ℕ) :
    ResiduePalette.shoreGrade R side (D.momentMark side degree) ≡ degree [MOD D.gradeOrder] := by
  have same := (Nat.mod_modEq degree D.period).of_dvd D.gradeOrder_dvd_period
  cases side
  · exact (Nat.mod_modEq ((D.degreeResidue degree).val) D.gradeOrder).trans same
  · exact (Nat.mod_modEq ((D.degreeResidue degree).val) D.gradeOrder).trans same

end SymPlGH.TwoSorted.TwinPhaseCompletionData
