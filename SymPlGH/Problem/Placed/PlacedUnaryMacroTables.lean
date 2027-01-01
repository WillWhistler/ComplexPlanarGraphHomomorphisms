module

public import SymPlGH.Problem.Placed.PlacedUnaryPalette
public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMacroPadding

/-!
# Fixed original macro rows for a paid palette

A finite roster of actual unary placements admits common private
block sizes. Every isolated padding site contributes its known
nonzero shore count and has the empty word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace PlacedUnaryField

variable {side : Bool} {grade : ZMod (R.shoreOrder side)} {table : Colour l r side → P.field.K}
  (U : PlacedUnaryField R side grade table)

end PlacedUnaryField

/-- The padded closed-query templates for one paid unary palette. -/
structure PlacedUnaryMacroTables (A : PlacedUnaryPalette R) where
  same : ℕ
  opposite : ℕ
  left : Fin A.leftFields.length → MarkedRootedMacro R false same opposite
  right : Fin A.rightFields.length → MarkedRootedMacro R true same opposite
  leftScale : Fin A.leftFields.length → P.field.K
  rightScale : Fin A.rightFields.length → P.field.K
  leftScaleLive : ∀ i, leftScale i ≠ 0
  rightScaleLive : ∀ i, rightScale i ≠ 0
  leftLegal : ∀ i degree, degree % R.leftOrder = (A.left_grade i).val → (left i).LegalAt degree
  rightLegal : ∀ i degree, degree % R.rightOrder = (A.right_grade i).val → (right i).LegalAt degree
  leftRead : ∀ i x, gradedProductTable P.leftFields (left i).rootMarks x * (left i).rootedValue ⟨.inl x,rfl⟩ =
    leftScale i * A.leftFields.get i x
  rightRead : ∀ i y, gradedProductTable P.rightFields (right i).rootMarks y * (right i).rootedValue ⟨.inr y,rfl⟩ =
    rightScale i * A.rightFields.get i y

namespace PlacedUnaryPalette

variable (A : PlacedUnaryPalette R)

end PlacedUnaryPalette
end SymPlGH.TwoSorted
