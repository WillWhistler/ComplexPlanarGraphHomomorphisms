module

public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceNumbering
public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceReplication

/-!
# Number a bundle on a bipartite occurrence graph

The copy index refines the edge numbering and leaves the
vertex numbering unchanged.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.ShoreOccurrenceGraph

open PlanarHom.MultiGraph
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] (G : ShoreOccurrenceGraph V E)

/-- The replicated occurrence graph is isomorphic to the graph of the code with replicated edge
    occurrences. -/
def bundleNumbering (count : E → ℕ) :
    IncidenceEquiv (G.graph.replicateOccurrences count)
      (toPlanarHomGraph ((G.code.replicateEdgeOccurrences (count ∘ G.edgeNumber.symm)).toGraph
        (G.code.replicateEdgeOccurrences_valid G.code_valid (count ∘ G.edgeNumber.symm)))) := by
  let numbered := count ∘ G.edgeNumber.symm
  let step : IncidenceEquiv (G.graph.replicateOccurrences count)
      ((toPlanarHomGraph (G.code.toGraph G.code_valid)).replicateOccurrences numbered) :=
    { vertex := G.vertexNumber
      edge := Equiv.sigmaCongr G.edgeNumber (fun e => finCongr (by
        change count e = count (G.edgeNumber.symm (G.edgeNumber e))
        rw [Equiv.symm_apply_apply]))
      src_eq := fun e => G.numbering.src_eq e.1
      dst_eq := fun e => G.numbering.dst_eq e.1 }
  exact step.trans (G.code.replicatedIncidenceEquiv G.code_valid numbered)

/-- The bundle numbering keeps vertex numbers. -/
@[simp] theorem bundleNumbering_vertex (count : E → ℕ) (v : V) :
    (G.bundleNumbering count).vertex v = G.vertexNumber v := rfl

end SymPlGH.TwoSorted.ShoreOccurrenceGraph
