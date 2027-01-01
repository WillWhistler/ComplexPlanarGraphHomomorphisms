module

public import SymPlGH.Algorithm.Pfaffian.FinitePlanarComponentCycleCutDuality

/-!
# Bicycle space of a finite labelled multigraph

Over `ZMod 2`, the bicycle space is the intersection of the cycle and cut
spaces. The mod-two graph Laplacian is incidence after cut. Its kernel maps
onto the bicycle space by the cut map. These identities include loops,
parallel edges, isolated vertices, and the empty graph.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical

noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- The mod-two Laplacian, retaining each labelled edge occurrence. -/
def graphLaplacian (source target : E → V) :
    (V → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
  (edgeParityMap source target).comp (endpointCutMap source target)

/-- The graph Laplacian over `ZMod 2` is the edge parity map composed with the endpoint cut map. -/
@[simp] theorem graphLaplacian_apply
    (source target : E → V) (bits : V → ZMod 2) :
    graphLaplacian source target bits =
      edgeParityMap source target
        (endpointCutMap source target bits) := rfl

end
end SymPlGH.Algorithm.Pfaffian
