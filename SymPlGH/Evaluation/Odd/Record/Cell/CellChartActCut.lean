module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftPosCommutes
public import SymPlGH.Evaluation.Odd.Chains.ChartActSupport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The turned actions of the host through the block charts are the cut actions at the cell (Lemma 15.17)

Lemma 15.17 (the C-legs act through the middle pair by the right action on `Sᵛ` and the left
action on `S`), Lemma 15.17 (the operation at the middle position `e = cellPos` is the operation on the cut letter),
Lemmas 15.16 and 15.17 (the positions commute with the lifts).

At the cell, with the chart legs `F_b = (w_b ≫ ι) ≫ E ≫ χ` of the two blocks and the scales `κ_b`:

* `RNatCell.cellLiftRange_cellPos_commutes`: the position `e = z^L_{l₀} z^R_{r₀}` of the cell acts equally on both
  sides of the letter of each vacuum lift;
* `RNatCell.cellHostTurnedRight_cut_sandwich`: **the turned right action of the host on `W`** through the left actions
  `((κ_b • (F_b ≫ ι_pad)) ▷ W) ≫ ev-action` of the two blocks is the cut action between `cutι e` and its adjoint;
* `RNatCell.cellHostTurnedLeft_cut_sandwich`: **the turned left action of the host on `Wᵛ`** through the right actions
  `(Wᵛ ◁ (κ_b • (F_b ≫ ι_pad))) ≫ ev-action` is the cut action between the conjugate of `cutι e` and its adjoint.
-/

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
  Notation.EvY Notation.padIncl Notation.ShcY_ActcY Notation.RlY Notation.AY Notation.RvY Notation.CutY_eY
  Notation.URealY_2 Notation.WCY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
