module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGHubMomentFiber
public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGUnpinnedHubMoments
public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGThreeMomentRecovery
public import Mathlib.Tactic

/-!
# Physical hub values are the three-axis moment samples

This identifies every graph query with the exact moment row used by
the paid coefficient inverse. The order is the third, second, then
first exponent; all three start at one.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Core

/-- The literal two-hub graph evaluates to a three-marker moment. -/
theorem BGHubClassChart.unpinnedHub_value_eq_moment
    {d : ℕ} (chart : BGHubClassChart d)
    (source : Code) (h t u : ℕ) :
    value chart.B (bgUnpinnedHubMomentCode source h t u) =
      ∑ config :
          (Fin source.val.variableCount → Fin d) × (Fin d × Fin d),
        edgeWeight chart.B (edgesOfCode source) config.1 *
          chart.hubMomentFirst config ^ h *
          chart.hubMomentSecond config ^ t *
          chart.hubMomentThird config ^ u := by
  rw [bgUnpinnedHubMomentCode_value]
  apply Finset.sum_congr rfl
  intro config _
  dsimp [BGHubClassChart.hubMomentFirst,
    BGHubClassChart.hubMomentSecond,
    BGHubClassChart.hubMomentThird]
  rw [Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_pow]
  ring

end SymPlGH.Problem.GraphMatrix
