module

public import SymPlGH.Problem.TwoSorted.TwoSortedWeightedGaugeValue
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinLiftFieldedValue
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleSingleResidue

/-!
# Framed field translation across a diagonal block gauge

The input graph and unary occurrences stay fixed while supplied label
maps translate field tables. If each translated vertex weight equals
the framed weight times the appropriate gauge to its graph degree, the
two official partition values agree. On the one-table residue language,
pointwise table equations suffice. These are exact semantic
identities; producing the degree-dependent label maps and charging
their machine cost are separate obligations for a physical route.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

/-- A diagonally gauged block with an independently supplied finite
palette of left and right fields. -/
def framedGaugePresentation {l r : ℕ} (P : Presentation l r)
    (leftGauge : Fin l → P.field.K) (rightGauge : Fin r → P.field.K)
    (leftFields : List (Fin l → P.field.K))
    (rightFields : List (Fin r → P.field.K)) : Presentation l r :=
  { P with
    block := fun x y => leftGauge x * P.block x y * rightGauge y
    leftFields := leftFields
    rightFields := rightFields }

end SymPlGH.TwoSorted
