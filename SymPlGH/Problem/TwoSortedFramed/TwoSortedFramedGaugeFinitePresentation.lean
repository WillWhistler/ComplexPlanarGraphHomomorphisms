module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugeFiniteTables

/-!
# Official presentation of finite framed table families

Every table in each finite residue family receives a separate official
field label. The grade on that label is its family residue. This
packages the finite algebraic output of the framing construction as a
two-sorted presentation and a `ResiduePalette` certificate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

/-- A diagonally gauged block with all tables in two finite graded
families enumerated as official field labels. -/
def framedFiniteFamilyPresentation {l r : ℕ} (P : Presentation l r)
    (leftGauge : Fin l → P.field.K)
    (rightGauge : Fin r → P.field.K)
    {leftOrder rightOrder : ℕ}
    (leftFamilies : Fin leftOrder → Finset (Fin l → P.field.K))
    (rightFamilies : Fin rightOrder → Finset (Fin r → P.field.K)) :
    Presentation l r :=
  framedGaugePresentation P leftGauge rightGauge
    (framedTableFieldList leftFamilies)
    (framedTableFieldList rightFamilies)

/-- The official labels remember the shore and residue of each table. -/
def framedFiniteFamilyResiduePalette {l r : ℕ}
    (P : Presentation l r)
    (leftGauge : Fin l → P.field.K)
    (rightGauge : Fin r → P.field.K)
    {leftOrder rightOrder : ℕ}
    (hleft : 0 < leftOrder) (hright : 0 < rightOrder)
    (leftFamilies : Fin leftOrder → Finset (Fin l → P.field.K))
    (rightFamilies : Fin rightOrder → Finset (Fin r → P.field.K)) :
    ResiduePalette (framedFiniteFamilyPresentation P leftGauge
      rightGauge leftFamilies rightFamilies) where
  leftOrder := leftOrder
  rightOrder := rightOrder
  leftPositive := hleft
  rightPositive := hright
  left_grade := fun mark => (framedTableFieldGrade leftFamilies mark).val
  right_grade := fun mark => (framedTableFieldGrade rightFamilies mark).val
  leftGrade_lt := fun mark => (framedTableFieldGrade leftFamilies mark).isLt
  rightGrade_lt := fun mark => (framedTableFieldGrade rightFamilies mark).isLt

end SymPlGH.TwoSorted
