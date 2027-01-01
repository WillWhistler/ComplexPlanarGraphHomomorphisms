module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGHubClassMultiplicity
public import Mathlib.Tactic

/-!
# The selected unpinned-hub coefficient

The first two hub moments select an ordered pair at the largest strict
entry and old colors in its two unit-row classes. The remaining
coefficient is the original two-spin k-fiber multiplied by the fixed
positive palette multiplicity W(k).
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- The pairs of hub colours selected by the chart. -/
def BGHubClassChart.hubPairSet {d : ℕ}
    (chart : BGHubClassChart d) : Finset (Fin d × Fin d) :=
  Finset.univ.filter fun pair => chart.B pair.1 pair.2 = chart.s

/-- The number of positions with spin one. -/
def BGHubClassChart.spinOneCount {d n : ℕ}
    (_chart : BGHubClassChart d) (spinWord : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun v : Fin n => spinWord v ≠ 0).card

/-- The two-spin fibre sum with `k` spins equal to one. -/
noncomputable def BGHubClassChart.twoSpinFiber {d n : ℕ}
    (chart : BGHubClassChart d)
    (edges : List (Fin n × Fin n)) (k : ℕ) : ℚ :=
  ∑ spinWord ∈ (Finset.univ.filter fun spinWord : Fin n → Fin 2 =>
      chart.spinOneCount spinWord = k),
    edgeWeight (fun a b : Fin 2 =>
      if a = b then (1 : ℚ) else chart.s)
      edges spinWord

/-- The algebraically selected coefficient before the final
multiplicity division. The next moment-fiber lemma connects this to
the paid graph query's three bases. -/
noncomputable def BGHubClassChart.selectedClassCoefficient {d n : ℕ}
    (chart : BGHubClassChart d)
    (edges : List (Fin n × Fin n)) (k : ℕ) : ℚ :=
  ∑ pair ∈ chart.hubPairSet,
    ∑ spinWord ∈ (Finset.univ.filter
      fun spinWord : Fin n → Fin 2 =>
        chart.spinOneCount spinWord = k),
      ∑ assignment ∈
        (Finset.univ.filter
          (chart.AssignmentFitsSpin pair.1 pair.2 spinWord)),
        edgeWeight chart.B edges assignment

/-- The selected coefficient is exactly W(k) times the kth
two-spin fiber, with actual hub colors and old palette multiplicities
fully accounted for. -/
theorem BGHubClassChart.selectedClassCoefficient_eq_multiplicity_mul_fiber
    {d n : ℕ} (chart : BGHubClassChart d)
    (edges : List (Fin n × Fin n)) (k : ℕ) :
    chart.selectedClassCoefficient edges k =
      chart.hubMultiplicity n k *
        chart.twoSpinFiber edges k := by
  classical
  let spinSet : Finset (Fin n → Fin 2) :=
    Finset.univ.filter fun spinWord =>
      chart.spinOneCount spinWord = k
  let pairSet := chart.hubPairSet
  unfold BGHubClassChart.selectedClassCoefficient
  rw [show chart.hubMultiplicity n k =
    ∑ pair ∈ pairSet,
      (chart.classCard pair.1 : ℚ) ^ (n - k) *
        (chart.classCard pair.2 : ℚ) ^ k from rfl]
  rw [show chart.twoSpinFiber edges k =
    ∑ spinWord ∈ spinSet,
      edgeWeight (fun a b : Fin 2 =>
        if a = b then (1 : ℚ) else chart.s)
        edges spinWord from rfl]
  calc
    _ = ∑ pair ∈ pairSet,
      ∑ spinWord ∈ spinSet,
        ((chart.classCard pair.1 : ℚ) ^ (n - k) *
          (chart.classCard pair.2 : ℚ) ^ k) *
        edgeWeight (fun a b : Fin 2 =>
          if a = b then (1 : ℚ) else chart.s)
          edges spinWord := by
        apply Finset.sum_congr rfl
        intro pair hpair
        have hpq : chart.B pair.1 pair.2 = chart.s :=
          (Finset.mem_filter.mp hpair).2
        apply Finset.sum_congr rfl
        intro spinWord hspin
        have hk : chart.spinOneCount spinWord = k :=
          (Finset.mem_filter.mp hspin).2
        rw [chart.sum_edgeWeight_fitsSpin
          pair.1 pair.2 hpq edges spinWord]
        simp only [BGHubClassChart.spinOneCount] at hk
        rw [hk]
    _ = ∑ pair ∈ pairSet,
        ((chart.classCard pair.1 : ℚ) ^ (n - k) *
          (chart.classCard pair.2 : ℚ) ^ k) *
        (∑ spinWord ∈ spinSet,
          edgeWeight (fun a b : Fin 2 =>
            if a = b then (1 : ℚ) else chart.s)
            edges spinWord) := by
      simp_rw [Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_mul]

end SymPlGH.Problem.GraphMatrix
