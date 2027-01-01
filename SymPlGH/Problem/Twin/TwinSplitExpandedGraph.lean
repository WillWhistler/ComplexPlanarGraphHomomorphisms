module

public import SymPlGH.Problem.Twin.TwinSplitVertexPaths

/-!
# The labelled finite graph of a twin-splitting network

Each original edge end receives one physical moment package. The finite
edge type distinguishes original interaction edges, `N₀` package-path
edges, original-interaction package loops, and `1_tw` vertex-path
edges. This graph is built from an ordered incidence map and has no
plane-drawing assertion. Its labelled value is the path-incidence sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open Classical

/-- The vertices of the twin-split graph: for each end of each edge, a chain of positions. -/
abbrev TwinExpandedVertex {E : Type}
    (package : TwinMomentPackage) :=
  (E × Bool) × Fin (package.evenDegrees.length + 1)

/-- The edges of the twin-split graph: the original edges, the chain edges, and the loop gadget
    edges. -/
abbrev TwinExpandedEdge {V E : Type} {G : MultiGraph V E}
    (package : TwinMomentPackage) (o : IncidencePathOrdering G) :=
  E ⊕ (((E × Bool) × Fin package.evenDegrees.length) ⊕
    ((Σ _ : E × Bool,
      Σ position : Fin (package.evenDegrees.length + 1),
        Fin (package.loopCountAt position)) ⊕
    (Σ v : V, Fin (o.tailLength v))))

/-- The four physical edge families have their exact endpoint
occurrences, including distinct loops at one package position. -/
def twinExpandedGraph {V E : Type} {G : MultiGraph V E}
    (package : TwinMomentPackage) (o : IncidencePathOrdering G) :
    MultiGraph (TwinExpandedVertex (E := E) package)
      (TwinExpandedEdge package o) where
  src
    | .inl e => ((e, false), 0)
    | .inr (.inl (d, i)) => (d, i.castSucc)
    | .inr (.inr (.inl ⟨d, position, _⟩)) => (d, position)
    | .inr (.inr (.inr ⟨v, i⟩)) =>
        (o.darts ⟨v, i.castSucc⟩, 0)
  dst
    | .inl e => ((e, true), 0)
    | .inr (.inl (d, i)) => (d, i.succ)
    | .inr (.inr (.inl ⟨d, position, _⟩)) => (d, position)
    | .inr (.inr (.inr ⟨v, i⟩)) =>
        (o.darts ⟨v, i.succ⟩, 0)

/-- The standard labelled edge-product sum on a finite multigraph. -/
def labelledMultigraphValue {V E K C : Type}
    [Fintype V] [Fintype E] [Fintype C]
    [DecidableEq V] [CommSemiring K]
    (G : MultiGraph V E) (table : E → C → C → K) : K :=
  ∑ σ : V → C,
    ∏ edge : E, table edge (σ (G.src edge)) (σ (G.dst edge))

end SymPlGH.GHStatement
