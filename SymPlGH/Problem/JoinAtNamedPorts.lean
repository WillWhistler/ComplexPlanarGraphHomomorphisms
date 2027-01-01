module

public import SymPlGH.Problem.JoinAtCommonCuts
public import SymPlGH.Problem.Ordered.OrderedGraphDrawing

/-!
# Weld two drawings on their actual named common ports

Only the vertices in both port embeddings are identified. Every
original edge keeps its occurrence, direction and parametrization.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open Set PlanarHom PlanarHom.MultiGraph

variable {Port V W E F : Type} (port : Port ↪ V) (other : Port ↪ W)

abbrev markFirst (p : Port ↪ V) :=
  (orderedPortVertexEquiv p).symm.trans (Equiv.sumComm _ _)

/-- Reindex one graph to its original private vertices and named
common ports. -/
def graphAtNamedPorts (G : MultiGraph V E) (p : Port ↪ V) :=
  G.reindex (markFirst p) (Equiv.refl E)

/-- Name a vertex in the reindexed original piece. -/
abbrev vertexAtNamedPorts := markFirst port

/-- The vertex at named ports sends the port named `i` to the new vertex `i`. -/
@[simp] theorem vertexAtNamedPorts_port (i : Port) : vertexAtNamedPorts port (port i) = .inr i := by
  apply (markFirst port).symm.injective
  rw [Equiv.symm_apply_apply]
  rfl

variable {G : MultiGraph V E} {H : MultiGraph W F}
  (D : PlaneDrawing G) (Q : PlaneDrawing H)

end SymPlGH
