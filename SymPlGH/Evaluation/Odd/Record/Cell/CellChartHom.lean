module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedActs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart of a vacuum block read in the bimodules, at the definition of the chart (Lemma 15.17)

Lemma 15.17.

* `RNatCell.cellChart_hom`: **the chart `cellChart b` of the block `b` reads in the bimodules as
  `κ_b • (F_b ≫ ι_pad)` followed by the unitors into `W Wᵛ`**, with the chart leg `F_b = (w_b ≫ ι) ≫ E ≫ χ` and
  `κ_b = √|S_{b'}|` for the other lift `b'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Decision.Spaces.Pair

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagCY Notation.EWY Notation.LObjY Notation.LiftsY_2 Notation.VacY Notation.VIY
  Notation.EvY Notation.padIncl

/-- **The reading of the chart of the block `b`** (Lemma 15.17): `cellChart b` reads in the bimodules as
`κ_b • (F_b ≫ ι_pad)` followed by the unitors, `F_b = (w_b ≫ ι) ≫ E ≫ χ`, `κ_b = √|S_{b'}|`. -/
theorem cellChart_hom (b : Bool) :
    (Y.cellChart b).hom.hom = Y.cellUnitScale (!b) •
      ((((Y.cellBlockRange b ≫ (VIY).hom) ≫ (EvY).hom ≫ Y.jHostChart) ≫ (padIncl)) ≫
        (cellPadUnitors Y).hom.hom) := by
  cases b
  · exact Y.cellChartWord_read_false (cellPadUnitors Y)
  · exact Y.cellChartWord_read_true (cellPadUnitors Y)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
