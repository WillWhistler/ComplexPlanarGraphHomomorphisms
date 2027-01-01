module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJColumnLegs
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJWordCodeLegs

/-!
# The moved right leg of the chart of the host letters is its chart at the copied pair (Lemma 15.17)

Lemma 15.17 (the right leg acts on `Sᵛ` at the matching cut).

The chart of the host letters on their wire twin is pinched by the junction blocks (`jHostChartW_chart_block_diag`),
so its leg read at the copied pair with the pin moved back is the chart itself: `R̂_a = Y_a`
(`supportLeg_jHostChartW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The moved right leg of the chart of the host letters is its chart at the copied pair**: `R̂_a = Y_a`. -/
theorem supportLeg_jHostChartW (a) :
    supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) a = cellLegRChart Y Y.jHostChartW a :=
  jHostChartW_chart_block_diag Y a

end RNatCell

end SymPlGH.Evaluation.Odd.Record
