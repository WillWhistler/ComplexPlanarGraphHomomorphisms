module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegLamNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartLamLegPremises

/-!
# The chart through `Λ` meets the conditions on the chart of an action by legs (Lemma 15.17)

See Lemma 15.17.

At the chart of the host letters through `Λ`, the strand of every vacuum lift is natural for its right leg
(`RNatCell.legsNatural_jHostChartLam`) and the chart is fixed by the position of the cell at its output
(`RNatCell.legsFixed_jHostChartLam`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The strands of the vacuum lifts are natural for the right leg of the chart of the host letters through `Λ`**
(Lemma 15.17). -/
theorem legsNatural_jHostChartLam : Y.LegsNatural Y.jHostChartLam := fun b => Y.strand_natural_legLam b

/-- **The chart of the host letters through `Λ` is fixed by the position of the cell at its output** (Lemma 15.17). -/
theorem legsFixed_jHostChartLam : Y.LegsFixed Y.jHostChartLam := Y.realize_jHostChartLam_lact

end RNatCell

end SymPlGH.Evaluation.Odd.Record
