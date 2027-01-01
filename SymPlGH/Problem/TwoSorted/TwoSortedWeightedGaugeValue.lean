module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinLiftValue
public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGaugeValue

/-!
# Edge gauges with arbitrary vertex fields

The diagonal gauge factors on the edges collect at each vertex with
exponent equal to its degree. The theorem retains arbitrary left and
right fields and includes repeated edges and isolated vertices. It is
the semantic identity used when a framed bipartite presentation moves
gauges between its block and degree-indexed field tables.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

variable {K : Type*} [CommSemiring K]

private def GraphCode.localLeftEnd (g : GraphCode) (valid : g.Valid)
    (edge : Fin g.edges.length) : Fin g.leftVertices :=
  ⟨(g.edges.get edge).1, (valid edge).1⟩

private def GraphCode.localRightEnd (g : GraphCode) (valid : g.Valid)
    (edge : Fin g.edges.length) : Fin g.rightVertices :=
  ⟨(g.edges.get edge).2, (valid edge).2⟩

/-- A diagonal edge gauge can be absorbed into arbitrary local fields
by taking one factor per incident edge. -/
theorem GraphCode.weightedBaseValue_gauge
    {L R : Type*} [Fintype L] [Fintype R]
    (g : GraphCode) (valid : g.Valid)
    (kernel : L → R → K)
    (leftGauge : L → K) (rightGauge : R → K)
    (leftField : Fin g.leftVertices → L → K)
    (rightField : Fin g.rightVertices → R → K) :
    g.weightedBaseValue valid
      (fun x y => leftGauge x * kernel x y * rightGauge y)
      leftField rightField =
    g.weightedBaseValue valid kernel
      (fun v x => leftField v x * leftGauge x ^ g.leftDegree v)
      (fun v y => rightField v y * rightGauge y ^ g.rightDegree v) := by
  unfold GraphCode.weightedBaseValue
  apply Finset.sum_congr rfl
  intro la _
  apply Finset.sum_congr rfl
  intro ra _
  have hleft :
      (∏ v : Fin g.leftVertices,
        leftGauge (la v) ^ g.leftDegree v) =
      ∏ edge : Fin g.edges.length,
        leftGauge (la (g.localLeftEnd valid edge)) := by
    simpa [GraphCode.leftDegree, GraphCode.localLeftEnd, Fin.ext_iff] using
      (prod_weight_pow_fibreCount
        (fun edge : Fin g.edges.length => g.localLeftEnd valid edge)
        (fun v => leftGauge (la v)))
  have hright :
      (∏ v : Fin g.rightVertices,
        rightGauge (ra v) ^ g.rightDegree v) =
      ∏ edge : Fin g.edges.length,
        rightGauge (ra (g.localRightEnd valid edge)) := by
    simpa [GraphCode.rightDegree, GraphCode.localRightEnd, Fin.ext_iff] using
      (prod_weight_pow_fibreCount
        (fun edge : Fin g.edges.length => g.localRightEnd valid edge)
        (fun v => rightGauge (ra v)))
  change (∏ edge : Fin g.edges.length,
      leftGauge (la (g.localLeftEnd valid edge)) *
        kernel (la (g.localLeftEnd valid edge)) (ra (g.localRightEnd valid edge)) *
        rightGauge (ra (g.localRightEnd valid edge))) *
      (∏ v : Fin g.leftVertices, leftField v (la v)) *
      (∏ v : Fin g.rightVertices, rightField v (ra v)) =
    (∏ edge : Fin g.edges.length,
      kernel (la (g.localLeftEnd valid edge)) (ra (g.localRightEnd valid edge))) *
      (∏ v : Fin g.leftVertices,
        leftField v (la v) * leftGauge (la v) ^ g.leftDegree v) *
      (∏ v : Fin g.rightVertices,
        rightField v (ra v) * rightGauge (ra v) ^ g.rightDegree v)
  simp only [Finset.prod_mul_distrib]
  rw [hleft, hright]
  ring

end SymPlGH.TwoSorted
