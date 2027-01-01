module

public import SymPlGH.Problem.AlternatingCycleReach
public import PlanarHom.TypedGadgetAppendColoredReduction

/-!
# Prescribed-domain signatures of an alternating cycle

For an opposite-shore interaction, a nonzero term of the
unrestricted contraction already has the prescribed shores.
The domain indicators therefore give exactly the same signature.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ShoreTyped

open PlanarHom PlanarHom.TwoTerminal PlanarHom.PrescribedDomains
open PlanarHom.TypedGadgetAppend
open scoped Classical BigOperators

/-- Numbering the private vertices and edge occurrences preserves
their shore assignments. -/
def reindexInternal {I J E D : Type} {G : TwoTerminal I E} {a b : Bool}
    (g : ShoreTyped G a b) (v : I ≃ J) (e : E ≃ D) :
    ShoreTyped (G.reindexInternal v e) a b where
  side := g.side ∘ (Equiv.sumCongr (Equiv.refl Bool) v).symm
  left_side := g.left_side
  right_side := g.right_side
  edge_alternating := by
    intro k
    simpa [TwoTerminal.reindexInternal, MultiGraph.reindex] using g.edge_alternating (e.symm k)

end SymPlGH.TwoSorted.ShoreTyped
