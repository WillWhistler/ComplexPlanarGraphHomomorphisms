module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostTurnRead
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostIotaIncl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The chart of the two blocks through the passage is cut (Lemma 15.17)

Lemma 15.17 (the chart of the two blocks), Lemma 15.17 (the legs act at the matching cut).

The chart `cellPhi` of the two blocks through the passage is `c_S` times the chart `hostChartU` of the twisted vacuum
followed by the pad unitors (`cellPhi_eq_hostChartU`, from `cellPhi_eq_hostChartPad` and `cellHostIota_eq_incl`). So
it is actual (`cellPhi_actual_of_host`), it is fixed by the position of the cell on its target (`cellPhi_lact`,
`realize_cellPhi_lact`), and it reads at the points of the one-slot algebra only at the copied point pair
(`cellPhi_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.ExtCY_2
  SymPlGH.Evaluation.Odd.Record.Notation.CRY Notation.cSY Notation.ιP

/-- **The chart of the twisted vacuum is fixed by the position of the cell on `W Wᵛ`.** -/
theorem hostChartU_lact : (hostChartU Y).hom ≫ lact (PosEY) (Detectors.Alpha.aread (LObjY) (cellW Y ⊗ cellWv Y)) =
    (hostChartU Y).hom := by
  have hL : Y.jHostChartL.hom ≫ lact (PosEY) (Detectors.Alpha.aread (LObjY) (cellW Y ⊗ cellWv Y)) =
      Y.jHostChartL.hom :=
    (congrArg (· ≫ lact (PosEY) (Detectors.Alpha.aread (LObjY) (cellW Y ⊗ cellWv Y))) (jHostChartL_eq Y)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (jHostChartW_lact Y)).trans (jHostChartL_eq Y).symm))
  exact show ((ιP).hom ≫ Y.jHostChartL.hom) ≫ lact (PosEY) (Detectors.Alpha.aread (LObjY) (cellW Y ⊗ cellWv Y)) =
      (ιP).hom ≫ Y.jHostChartL.hom from (Category.assoc _ _ _).trans (congrArg ((ιP).hom ≫ ·) hL)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
