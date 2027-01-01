module

public import SymPlGH.Hardness.Ordinary.DiamondGadget
public import SymPlGH.FiniteType.ReturnExport
public import SymPlGH.Structure.Rectangular.SortedUnaryTest

/-!
# Ordinary necessity from the graded chart

See Corollary 31.5. The neutral pump
of Corollary 26.8 (`ordinaryNeutralPump_of_unaryTest` with the unary test
`unaryTestOfNonhard`), the diamond completion of Lemma 34.1
(`diamondCompletion`) and the selection of Corollary 31.5 reduce the field
`Frontier.ordinaryNecessity` to `GradedChart` (Sections 37 and 38).
-/

@[expose] public section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.GHStatement

/-- `OrdinaryChartTraceUnits` from the graded chart. -/
theorem ordinaryChartTraceUnits_of_chart (chart : GradedChart) : OrdinaryChartTraceUnits :=
  ordinaryChartTraceUnits_of diamondCompletion chart

/-- **Ordinary necessity from the graded chart**: every nonhard ordinary
sheet has physical FRT. -/
theorem ordinaryNecessity_of_chart (chart : GradedChart) :
    ∀ {q : ℕ} (P : Presentation q), (EdgeProblem.ordinary P).IsSheet →
      ¬ IsTuringHard P → EdgeProblem.FRT (.ordinary P) :=
  ordinaryNecessity_of
    (ordinaryNeutralPump_of_unaryTest SymPlGH.Structure.Rectangular.unaryTestOfNonhard)
    (ordinaryChartTraceUnits_of_chart chart)

end SymPlGH.Hardness.Ordinary
