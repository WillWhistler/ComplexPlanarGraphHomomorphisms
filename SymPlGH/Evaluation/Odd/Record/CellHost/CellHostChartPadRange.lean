module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostChartFinal
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The final projection of the chart of the host letters into `W Wᵛ` is the pad projection (Lemma 15.17)

Lemma 15.17 (`P P^* = 1_F`), Section 15 (`C = e W Wᵛ e`).

* `RNatCell.jHostChartPad_adj_comp`: **the chart of the host letters followed by the inclusion of the pad has final
  projection the range projection of the pad**, `(χ_H j)^* (χ_H j) = j^* j`, the two-sided cut of `W Wᵛ` by the
  position (`cutPairIncl_range`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.WY Notation.padIncl_2

/-- **The final projection of the chart of the host letters into `W Wᵛ` is the range projection of the pad.** -/
theorem jHostChartPad_adj_comp :
    BimCat.adj (Y.jHostChart ≫ (padIncl)) ≫ (Y.jHostChart ≫ (padIncl)) = BimCat.adj (padIncl) ≫ (padIncl) := by
  rw [BimCat.adj_comp_bim']
  calc (BimCat.adj (padIncl) ≫ BimCat.adj Y.jHostChart) ≫ Y.jHostChart ≫ (padIncl)
      = BimCat.adj (padIncl) ≫ (BimCat.adj Y.jHostChart ≫ Y.jHostChart) ≫ (padIncl) := by
        simp only [Category.assoc]
    _ = BimCat.adj (padIncl) ≫ (padIncl) := by rw [jHostChart_adj_comp Y, Category.id_comp]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
