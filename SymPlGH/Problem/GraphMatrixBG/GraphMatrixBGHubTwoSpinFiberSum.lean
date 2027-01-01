module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGHubRecoveryProgram
public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGHubReadoutChart
public import Mathlib.Tactic

/-!
# Sum of the recovered two-spin class-count fibres

The readout normalizes each third-axis coefficient separately.
Summing over every possible second-class count recovers the original
two-spin partition function, including empty and disconnected graphs.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators
open SymPlGH.Statement

/-- Summing the two-spin fibres over all `k` gives the partition value of the two-spin matrix with
    diagonal one and off-diagonal `chart.s`. -/
theorem BGHubClassChart.twoSpinFiber_sum
    {d : ℕ} (chart : BGHubClassChart d)
    (source : Code) :
    (∑ k ∈ Finset.range (source.val.variableCount + 1),
      chart.twoSpinFiber (edgesOfCode source) k) =
    value (fun a b : Fin 2 =>
      if a = b then (1 : ℚ) else chart.s) source := by
  classical
  let n := source.val.variableCount
  let M : Fin 2 → Fin 2 → ℚ :=
    fun a b => if a = b then 1 else chart.s
  have hvalue : value M source =
      ∑ spinWord : Fin n → Fin 2,
        edgeWeight M (edgesOfCode source) spinWord := by
    simpa only [ofEdges_edgesOfCode] using
      (value_ofEdges_eq_list M (edgesOfCode source))
  rw [hvalue]
  unfold BGHubClassChart.twoSpinFiber
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro spinWord _
  have hcount : chart.spinOneCount spinWord ≤ n := by
    unfold BGHubClassChart.spinOneCount
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (by simp [n])
  simp [hcount, M, n]

end SymPlGH.Problem.GraphMatrix
