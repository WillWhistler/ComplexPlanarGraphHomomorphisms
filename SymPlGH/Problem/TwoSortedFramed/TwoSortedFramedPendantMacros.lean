module

public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMacroPadding
public import SymPlGH.Problem.TwoSorted.TwoSortedPendantMenu

/-!
# Fixed marked macro tables for actual framed pendants

Choose common capacities for all copy counts in the two periodic
menus. A template consists of the actual repeated rooted gadget,
its root word, and isolated private padding. Its scalar is the
product of the shift scalar and the padding factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.MultiGraph
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {D : FramedProductData P R}

/-- The static rooted templates and scalar corrections for each
legal pair of source degree residue and framed mark. -/
structure FramedPendantMacroTables (D : FramedProductData P R) where
  same : ℕ
  opposite : ℕ
  left : Fin D.leftPeriod → Fin D.presentation.leftFields.length → MarkedRootedMacro R false same opposite
  right : Fin D.rightPeriod → Fin D.presentation.rightFields.length → MarkedRootedMacro R true same opposite
  leftScalar : Fin D.leftPeriod → Fin D.presentation.leftFields.length → P.field.K
  rightScalar : Fin D.rightPeriod → Fin D.presentation.rightFields.length → P.field.K
  leftScalarLive : ∀ residue label, leftScalar residue label ≠ 0
  rightScalarLive : ∀ residue label, rightScalar residue label ≠ 0
  leftLegal : ∀ degree label, D.residuePalette.left_grade label = degree % D.leftFramedOrder →
    (left ⟨degree % D.leftPeriod,Nat.mod_lt _ D.leftPeriodPositive⟩ label).LegalAt degree
  rightLegal : ∀ degree label, D.residuePalette.right_grade label = degree % D.rightFramedOrder →
    (right ⟨degree % D.rightPeriod,Nat.mod_lt _ D.rightPeriodPositive⟩ label).LegalAt degree
  leftRead : ∀ degree label, D.residuePalette.left_grade label = degree % D.leftFramedOrder →
    ∀ x, let residue : Fin D.leftPeriod := ⟨degree % D.leftPeriod,Nat.mod_lt _ D.leftPeriodPositive⟩
      gradedProductTable P.leftFields (left residue label).rootMarks x *
        (left residue label).rootedValue ⟨.inl x,rfl⟩ =
      leftScalar residue label * Mul.mul (α := P.field.K)
        (D.presentation.leftFields.get label x) (D.leftGauge x ^ degree)
  rightRead : ∀ degree label, D.residuePalette.right_grade label = degree % D.rightFramedOrder →
    ∀ y, let residue : Fin D.rightPeriod := ⟨degree % D.rightPeriod,Nat.mod_lt _ D.rightPeriodPositive⟩
      gradedProductTable P.rightFields (right residue label).rootMarks y *
        (right residue label).rootedValue ⟨.inr y,rfl⟩ =
      rightScalar residue label * Mul.mul (α := P.field.K)
        (D.presentation.rightFields.get label y) (D.rightGauge y ^ degree)

end SymPlGH.TwoSorted
