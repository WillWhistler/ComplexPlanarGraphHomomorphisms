module

public import SymPlGH.Problem.SplitPoweredTables

/-!
# Gauges on edge-dependent grid tables

Endpoint factors move into the existing vertex rows with one power
per incident edge. The route table remains indexed by each physical
edge occurrence. The normalized Ising kernels multiply coordinatewise.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped BigOperators

/-- Collect the endpoint gauges of each edge into the degree powers
on the two shores while retaining arbitrary edge and vertex fields. -/
theorem weightedEdgeTableValue_gauge
    {L R K : Type*} [Fintype L] [Fintype R] [CommSemiring K]
    (g : GraphCode) (valid : g.Valid)
    (route : Fin g.edges.length → L → R → K)
    (leftGauge : L → K) (rightGauge : R → K)
    (leftField : Fin g.leftVertices → L → K)
    (rightField : Fin g.rightVertices → R → K) :
    weightedEdgeTableValue g valid
      (fun e x y => (leftGauge x * rightGauge y) * route e x y)
      leftField rightField =
    weightedEdgeTableValue g valid route
      (fun v x => leftGauge x ^ g.leftDegree v * leftField v x)
      (fun v y => rightGauge y ^ g.rightDegree v * rightField v y) := by
  unfold weightedEdgeTableValue
  apply Finset.sum_congr rfl
  intro left _
  apply Finset.sum_congr rfl
  intro right _
  have leftPowers := g.prod_leftGauge_eq_edgeGauge valid
    (fun v : Fin g.leftVertices => v) (fun v => leftGauge (left v))
  have rightPowers := g.prod_rightGauge_eq_edgeGauge valid
    (fun v : Fin g.rightVertices => v) (fun v => rightGauge (right v))
  simp only [Finset.prod_mul_distrib]
  rw [leftPowers, rightPowers]
  ac_rfl

/-- Multiplying the off-diagonal parameters multiplies the entire
product kernel, since each diagonal factor stays one. -/
theorem IsingGrid.kernel_mul {K : Type*} [CommSemiring K] {layers : ℕ}
    (κ ρ : Fin layers → K) (x y : Fin layers → Fin 2) :
    IsingGrid.kernel (fun i => κ i * ρ i) x y =
      IsingGrid.kernel κ x y * IsingGrid.kernel ρ x y := by
  unfold IsingGrid.kernel
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases same : x i = y i <;> simp [same]

end SymPlGH.TwoSorted
