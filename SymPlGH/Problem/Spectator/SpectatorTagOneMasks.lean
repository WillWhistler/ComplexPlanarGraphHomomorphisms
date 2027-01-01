module

public import SymPlGH.Problem.RouteSTagOneSpectator
public import SymPlGH.Problem.Selected.SelectedUnaryOppositeCharge
public import SymPlGH.Problem.Marked.MarkedParallelLeaf

/-!
# Actual neutral masks of the tag-one pair

A single legal marked edge places the response on the opposite
shore. Both masks use the same original palette as the mark.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.Spectator

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical Matrix BigOperators

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

/-- The original mark and its single-edge response retain their
exact unnormalized columns and separate live coordinates. -/
structure PlacedTagOneSupportPair where
  left : SelectedUnary R false
  right : SelectedUnary R true
  leftZero : ∃ x : Colour l r false, left.gadget.tensor (fun _ => x.val) = 0
  rightZero : ∃ y : Colour l r true, right.gadget.tensor (fun _ => y.val) = 0
  original :
    (∃ mark : Fin P.leftFields.length, R.left_grade mark = 1 ∧
      left.grade = 1 ∧ right.grade = -1 ∧
      (∀ x, left.gadget.tensor (fun _ => x.val) = P.leftFields.get mark (leftUnaryIndex x)) ∧
      (∀ y, right.gadget.tensor (fun _ => y.val) = (P.leftFields.get mark ᵥ* P.block) (rightUnaryIndex y))) ∨
    (∃ mark : Fin P.rightFields.length, R.right_grade mark = 1 ∧
      right.grade = 1 ∧ left.grade = -1 ∧
      (∀ y, right.gadget.tensor (fun _ => y.val) = P.rightFields.get mark (rightUnaryIndex y)) ∧
      (∀ x, left.gadget.tensor (fun _ => x.val) = (P.block *ᵥ P.rightFields.get mark) (leftUnaryIndex x)))

end SymPlGH.TwoSorted.Spectator
