module

public import SymPlGH.Problem.Spectator.SpectatorOpenProduct
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge

/-!
# Same-graph evaluation of the spectator product

The spectator spin restrictions are ordinary zero-one vertex weights.
The ordered pins are included in the local weights on both factors,
so the weighted product graph separates without changing its graph
or port positions.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.Spectator SymPlGH
open scoped Classical BigOperators

noncomputable section

namespace CyclicBoundaryGadget

variable {l r n period : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}
  (G : CyclicBoundaryGadget R period word)

/-- The uniform occurrence-table sum is the weighted block value. -/
theorem weightedBaseValue_uniformEdges {L R K : Type*}
    [Fintype L] [Fintype R] [CommSemiring K] (g : GraphCode) (valid : g.Valid)
    (kernel : L → R → K) (left : Fin g.leftVertices → L → K) (right : Fin g.rightVertices → R → K) :
    g.weightedBaseValue valid kernel left right =
      weightedEdgeTableValue g valid (fun _ => kernel) left right := rfl

end CyclicBoundaryGadget
end
end SymPlGH.TwoSorted
