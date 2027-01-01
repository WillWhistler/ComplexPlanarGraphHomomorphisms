module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductShiftWordTable
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugePeriodicWordSelector
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedAdaptiveHardness
public import SymPlGH.Reduction.StructuredFiniteQueryRecodeValues
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugeMarkWordWriter
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugeFieldWriter
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugeTranslation
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleSingleResidue
/-!
# Reverse fielded query from product-generated framing shifts

A framed product datum may be supplied with an actual original mark
word on each shore whose product table is the corresponding gauge
power at the framed grade. The periodic word-table theorem then gives
one exact, costed query from the framed one-table residue language to
the original free fielded palette, with FP and adaptive-hardness
transport. Each output word also has the original degree grade.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted
open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open SymPlGH
open SymPlGH.Reduction.Exact

/-- Actual product-word generators for the two framed-grade shifts. -/
structure FramedProductShiftWords {l r : ℕ}
    {P : Presentation l r} {R : ResiduePalette P}
    (D : FramedProductData P R) where
  leftWord : List (Fin P.leftFields.length)
  left_grade : gradedProductResidue P.leftFields R.leftOrder
    R.leftPositive
    (fun mark => ⟨R.left_grade mark, R.leftGrade_lt mark⟩) leftWord =
      ⟨D.leftFramedOrder % R.leftOrder,
        Nat.mod_lt _ R.leftPositive⟩
  leftTable : ∀ x,
    gradedProductTable P.leftFields leftWord x =
      D.leftGauge x ^ D.leftFramedOrder
  rightWord : List (Fin P.rightFields.length)
  right_grade : gradedProductResidue P.rightFields R.rightOrder
    R.rightPositive
    (fun mark => ⟨R.right_grade mark, R.rightGrade_lt mark⟩) rightWord =
      ⟨D.rightFramedOrder % R.rightOrder,
        Nat.mod_lt _ R.rightPositive⟩
  rightTable : ∀ y,
    gradedProductTable P.rightFields rightWord y =
      D.rightGauge y ^ D.rightFramedOrder

set_option backward.isDefEq.respectTransparency false in
/-- All left framed fields have periodic actual-word realizations
with the original grade and exact gauge-corrected table. -/
theorem FramedProductShiftWords.exists_leftTable
    {l r : ℕ} (P : Presentation l r) (R : ResiduePalette P)
    (D : FramedProductData P R) (S : FramedProductShiftWords D) :
    ∃ table : Fin D.leftPeriod → Fin D.presentation.leftFields.length →
        List (Fin P.leftFields.length),
      ∀ degree mark,
        D.residuePalette.left_grade mark = degree % D.leftFramedOrder →
        gradedProductResidue P.leftFields R.leftOrder R.leftPositive
          (fun m => ⟨R.left_grade m, R.leftGrade_lt m⟩)
          (table ⟨degree % D.leftPeriod,
            Nat.mod_lt _ D.leftPeriodPositive⟩ mark) =
            ⟨degree % R.leftOrder, Nat.mod_lt _ R.leftPositive⟩ ∧
        ∀ x,
          gradedProductTable P.leftFields
            (table ⟨degree % D.leftPeriod,
              Nat.mod_lt _ D.leftPeriodPositive⟩ mark) x =
            (framedTableFieldList D.leftFamilies).get mark x *
              D.leftGauge x ^ degree := by
  simpa only [FramedProductData.presentation,
    FramedProductData.residuePalette, FramedProductData.leftFamilies,
    framedFiniteFamilyPresentation,
    framedFiniteFamilyResiduePalette, framedGaugePresentation] using
    (exists_framedProductShiftWordTable P.leftFields
      R.leftOrder R.leftPositive
      (fun mark => ⟨R.left_grade mark, R.leftGrade_lt mark⟩)
      D.leftRootOrder D.leftRootPositive D.leftRootOrZero
      D.leftGauge D.leftPeriod D.leftFramedOrder
      D.leftPeriodPositive
      (D.leftFramedDivides.trans D.leftOriginalPeriod)
      D.leftOriginalPeriod D.leftGaugeOrder
      S.leftWord S.left_grade S.leftTable)

set_option backward.isDefEq.respectTransparency false in
/-- All right framed fields have periodic actual-word realizations
with the original grade and exact gauge-corrected table. -/
theorem FramedProductShiftWords.exists_rightTable
    {l r : ℕ} (P : Presentation l r) (R : ResiduePalette P)
    (D : FramedProductData P R) (S : FramedProductShiftWords D) :
    ∃ table : Fin D.rightPeriod → Fin D.presentation.rightFields.length →
        List (Fin P.rightFields.length),
      ∀ degree mark,
        D.residuePalette.right_grade mark = degree % D.rightFramedOrder →
        gradedProductResidue P.rightFields R.rightOrder R.rightPositive
          (fun m => ⟨R.right_grade m, R.rightGrade_lt m⟩)
          (table ⟨degree % D.rightPeriod,
            Nat.mod_lt _ D.rightPeriodPositive⟩ mark) =
            ⟨degree % R.rightOrder, Nat.mod_lt _ R.rightPositive⟩ ∧
        ∀ y,
          gradedProductTable P.rightFields
            (table ⟨degree % D.rightPeriod,
              Nat.mod_lt _ D.rightPeriodPositive⟩ mark) y =
            (framedTableFieldList D.rightFamilies).get mark y *
              D.rightGauge y ^ degree := by
  simpa only [FramedProductData.presentation,
    FramedProductData.residuePalette, FramedProductData.rightFamilies,
    framedFiniteFamilyPresentation,
    framedFiniteFamilyResiduePalette, framedGaugePresentation] using
    (exists_framedProductShiftWordTable P.rightFields
      R.rightOrder R.rightPositive
      (fun mark => ⟨R.right_grade mark, R.rightGrade_lt mark⟩)
      D.rightRootOrder D.rightRootPositive D.rightRootOrZero
      D.rightGauge D.rightPeriod D.rightFramedOrder
      D.rightPeriodPositive
      (D.rightFramedDivides.trans D.rightOriginalPeriod)
      D.rightOriginalPeriod D.rightGaugeOrder
      S.rightWord S.right_grade S.rightTable)

end SymPlGH.TwoSorted
