module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnReadCut
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedAction
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWCut
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartW
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The turned action of a state of the host on `Wᵛ` read at the pins (Lemma 15.17)

Lemma 15.17 (the turned action `κ = ρ c` of the host on `Sᵛ`), Lemma 15.17.

The chart `hostChartU` of the twisted vacuum is fixed by the position of the cell (`realize_hostChartU_lact`), so the
turned action `ρ⁻¹ (Wᵛ ◁ y) (cellLegR hostChartU)` of an actual state `y` of the host reads at every pin `t` as
`Q_t (Σ_a ŷ(t₀, a) X_a) Q_t`, the state read at the copied pair (`hostTurnRead_eq`), and it is confined on the left to
the block `Q_t` of the pin (`pin_mul_hostTurnRead`).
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
  SymPlGH.Evaluation.Odd.Record.Notation.CRY Notation.HostY

open scoped Notation.ιP

/-- **The chart of the twisted vacuum is fixed by the position of the cell.** -/
theorem realize_hostChartU_lact :
    (AlphY).realize (hostChartU Y).hom ≫ lact (PosEY) _ = (AlphY).realize (hostChartU Y).hom := by
  have hL : Y.jHostChartL.hom ≫ lact (PosEY) (Detectors.Alpha.aread (LObjY) (cellW Y ⊗ cellWv Y)) =
      Y.jHostChartL.hom :=
    (congrArg (· ≫ lact (PosEY) (Detectors.Alpha.aread (LObjY) (cellW Y ⊗ cellWv Y))) (jHostChartL_eq Y)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (jHostChartW_lact Y)).trans (jHostChartL_eq Y).symm))
  have h : (hostChartU Y).hom ≫ lact (PosEY) (Detectors.Alpha.aread (LObjY) (cellW Y ⊗ cellWv Y)) =
      (hostChartU Y).hom :=
    show ((ιP).hom ≫ Y.jHostChartL.hom) ≫ lact (PosEY) (Detectors.Alpha.aread (LObjY) (cellW Y ⊗ cellWv Y)) =
      (ιP).hom ≫ Y.jHostChartL.hom from (Category.assoc _ _ _).trans (congrArg ((ιP).hom ≫ ·) hL)
  exact ((AlphY).realize_comp_lact (hostChartU Y).hom (PosEY)).symm.trans (congrArg (AlphY).realize h)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
