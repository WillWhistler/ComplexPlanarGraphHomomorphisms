module

public import SymPlGH.Problem.TwoSorted.TwoSortedActualPendantBoundary

/-!
# Finite ordered rays in the framed and free palettes

The original product language allows any legal mark word at each
private vertex. Actual shift pendants transport its finite ordered
rays first to the framed product language and then through local
period completion. When both framed orders are one, every mark word
is legal at every degree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.ResidueBoundaryGadget

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {D : FramedProductData P R} {word : Fin n → Bool}

/-- The free palette uses the same interaction and base fields with
the trivial degree grade. -/
def freeResiduePalette (P : Presentation l r) : ResiduePalette P where
  leftOrder := 1
  rightOrder := 1
  leftPositive := Nat.one_pos
  rightPositive := Nat.one_pos
  left_grade := fun _ => 0
  right_grade := fun _ => 0
  leftGrade_lt := fun _ => Nat.one_pos
  rightGrade_lt := fun _ => Nat.one_pos

end SymPlGH.TwoSorted
